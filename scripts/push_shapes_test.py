#!/usr/bin/env python3
"""push_shapes_test.py -- what .githooks/pre-push lets through, shape by shape, by REAL pushes.

Each case builds a scratch bare remote and a clone that carries this repository's .githooks/ and scripts/, makes the commits of
one shape of push, and pushes. The verdict is what ARRIVED at the remote, never the hook's words:

  a leak   must be refused by the hook, by its per-commit arm, with the commit absent from the remote. Then the CONTROL: the same
           push with --no-verify must land that commit, or the refusal says nothing about the hook;
  a clean  push must pass, with the hook's receipt.

WHY IT EXISTS. The hooks read diffs. With jyh/saltbench's of 2026-12-21 (one net diff) 34 of the leaks below landed: a leak in a
root commit's file, a line added and then removed, and every line that `git diff` does not print as an added line. The other
repositories' hooks (one diff per commit) let the last kind through, and a host name added and then removed.
prove_pre_push.sh drives the hook's ranges, tags and stale clones; this file drives what a commit can CARRY.

  alone_*  no push: a gate by itself over one commit, as CI runs it over the whole history, where no hook stands beside it.

ONE FILE FOR EVERY REPOSITORY THAT HAS THE THREE GATES, as .githooks/gate_scan.py is.

THE FORBIDDEN SHAPES ARE READ OUT OF THE GATES, never typed, and are never printed: a CI log on a public repository is public.

usage: python scripts/push_shapes_test.py [--tree DIR] [CASE ...]     DIR: another checkout whose hook and gates are driven
exit 0 when every case reads as stated, 1 when one does not, 2 when the test itself could not run.
"""
import concurrent.futures
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import time
import types

ENV = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
ENV.update(GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1", PYTHONDONTWRITEBYTECODE="1")
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SLOW = 30       # seconds that one push may take
CLEAN = "nothing wrong with this line"
# marks that a reader of `git log` has put between two messages, here or in a sibling; a message can hold any of them
# (one at a time: two marks in one message can undo each other)
MARKS = ("@@PATHCOMMIT@@", "@@JASCOMMIT@@", "@@GATESCAN@@", "\x1e", "\x1f")
BASE = {"paths": "private_paths_history_baseline.tsv", "infra": "infra_names_history_baseline.tsv", "tree": "infra_names_baseline.tsv",
        "path message": "private_paths_message_baseline.tsv", "name message": "infra_names_message_baseline.tsv",
        "subject": "subject_debt_baseline.tsv"}


def gate(tree, name):
    path = os.path.join(tree, "scripts", name)
    mod = types.ModuleType("_gate")
    mod.__file__ = path
    with open(path, encoding="utf-8") as fh:
        exec(compile(fh.read(), path, "exec"), mod.__dict__)
    return mod


class Words:
    """One forbidden string a gate, each proven to be a finding of that gate, or its cases would prove nothing."""

    def __init__(self, tree):
        paths, trailers, infra = (gate(tree, n) for n in ("check_private_paths.py", "check_commit_trailers.py", "check_infra_names.py"))
        self.path = paths._EMPLOYER[0] + "/notes/x.md"
        self.key = trailers._SESSION_KEY
        host = trailers._HOST.replace(chr(92), "")
        self.url, self.chat = f"https://{host}/code/session_0123456789abcdef", f"https://{host}/chat/0123456789abcdef"
        self.name = infra.FORBIDDEN[1]
        # a pointer to a row of a private work list: asked of new text only, and only where the paths gate has the shape
        self.pointer = f"see {paths._LIST}gate row 9" if hasattr(paths, "NEW_ONLY") else None
        assert self.pointer is None or (len(paths.scan([("f", self.pointer)], paths.NEW_ONLY)) == 1 and not paths.scan([("f", self.pointer)]))
        self.what = paths.scan([("f", "at " + self.path)])[0][1]
        for g, line in ((paths, "at " + self.path), (paths, self.path), (trailers, self.url), (trailers, self.chat),
                        (trailers, self.key + ": 0"), (trailers, self.key.lower() + ": 0"), (trailers, self.key + " : 0"),
                        (infra, f"the box {self.name} ran it")):
            assert len(g.scan([("f", line)])) == 1, "a fixture is not exactly one finding of its gate"
        assert not any(g.scan([("f", "\n".join((CLEAN, *MARKS)))]) for g in (paths, trailers, infra))
        subject = gate(tree, "check_pr_descriptions.py")
        self.lane = next(w for w in subject.lane_words() if subject.subject_scan([("f", f"for {w} only", "body")]))
        self.title = f"docs: for {self.lane} only"
        self.subject_key = lambda sha: subject.subject_key(sha, self.title)
        self.listed = hasattr(infra, "load_message_baseline")       # a list of published messages in which a name is accepted
        self.infra, self.line_sha, self.keyed = infra, paths.line_sha, hasattr(paths, "history_key")
        self.path_key = (lambda sha: paths.history_key(sha, "leak.txt", "at " + self.path)) if self.keyed else (lambda sha: (sha[:12], self.what))
        self.secret = sorted(filter(None, (self.path, self.key, host, self.name, self.key.lower(), self.lane, self.pointer)), key=len, reverse=True)

    def withheld(self, text):
        for w in self.secret:
            text = text.replace(w, "<withheld>")
        return text


class Repo:
    """A clone W with the hook and the gates of `tree`, and its bare remote O, which holds one clean commit A on main."""

    def __init__(self, tree, top, words):
        self.O, self.W, self.w = os.path.join(top, "o.git"), os.path.join(top, "w"), words
        git("init", "-q", "--bare", self.O)
        git("init", "-q", self.W)
        self.g("symbolic-ref", "HEAD", "refs/heads/main")
        for k, v in (("user.email", "test@example.invalid"), ("user.name", "test"), ("commit.gpgsign", "false"), ("gc.auto", "0"),
                     ("maintenance.auto", "false"), ("core.autocrlf", "false"), ("core.hooksPath", ".githooks")):
            self.g("config", k, v)
        self.g("remote", "add", "origin", self.O)
        shutil.copytree(os.path.join(tree, ".githooks"), os.path.join(self.W, ".githooks"))
        os.makedirs(os.path.join(self.W, "scripts"))
        for f in os.listdir(os.path.join(tree, "scripts")):
            if f.startswith("check_") or f.endswith(".tsv") or f in ("lane_identity.py", "infra_names.py"):
                shutil.copy2(os.path.join(tree, "scripts", f), os.path.join(self.W, "scripts", f))
        with open(os.path.join(self.W, ".git", "info", "exclude"), "a", encoding="utf-8", newline="") as fh:
            fh.write(".githooks\nscripts\n")
        self.A = self.add("seed.txt", "seed")
        self.publish("main")

    def g(self, *a, inp=None):
        return git("-C", self.W, *a, inp=inp)

    def commit(self, msg="docs: a clean subject"):
        self.g("commit", "-q", "--no-verify", "-F", "-", inp=msg + "\n")
        return self.g("rev-parse", "HEAD")

    def add(self, path, text=CLEAN, msg="docs: a clean subject"):
        full = os.path.join(self.W, path)
        os.makedirs(os.path.dirname(full), exist_ok=True)
        with open(full, "wb") as fh:
            fh.write(text if isinstance(text, bytes) else (text + "\n").encode())
        self.g("add", "--", path)
        return self.commit(msg)

    def drop(self, path):
        self.g("rm", "-q", "--", path)
        return self.commit("docs: remove the note")

    def branch(self, name, at="HEAD"):
        self.g("checkout", "-q", "-b", name, at)

    def main(self):
        self.g("checkout", "-q", "main")

    def orphan(self):
        self.g("checkout", "-q", "--orphan", "x")
        self.g("rm", "-rqf", ".")

    def publish(self, ref):
        self.g("push", "-q", "--no-verify", "origin", ref)

    def raw(self, text):        # text, or the bytes of a commit
        """A commit object with this text, checked out."""
        sha = self.g("hash-object", "-t", "commit", "-w", "--literally", "--stdin", inp=text + (b"\n" if isinstance(text, bytes) else "\n"))
        self.g("reset", "-q", "--hard", sha)
        return sha

    def accept(self, which, *fields):
        with open(os.path.join(self.W, "scripts", BASE[which]), "a", encoding="utf-8", newline="") as fh:
            fh.write("\t".join(fields) + "\n")

    def push(self, *a):
        r = subprocess.run(["git", "-C", self.W, "push", *a], env=ENV, capture_output=True, text=True, encoding="utf-8", errors="replace")
        return r.returncode, r.stdout + r.stderr

    def landed(self, sha):
        return sha in git("-C", self.O, "rev-list", "--all").split()


def git(*a, inp=None):
    r = subprocess.run(["git", *a], env=ENV, input=inp.encode() if isinstance(inp, str) else inp, capture_output=True)
    if r.returncode:
        raise RuntimeError(f"fixture: git {' '.join(a[2:4])} exited {r.returncode}")
    return r.stdout.decode("utf-8", "replace").strip()


# ---- THE CASES. Each takes a Repo and returns the commit that must not land (None: the push is clean), and the push's arguments
#      where they are not `origin HEAD:main`. Its name is what is printed.
TO_X = ("origin", "x")


# a root commit of the push's own: no two-dot range holds it
def root_path_new_branch(r): r.orphan(); return r.add("leak.txt", "at " + r.w.path), TO_X
def root_path_over_a_branch(r): r.branch("f"); r.add("f.txt"); r.publish("f"); r.orphan(); return r.add("leak.txt", "at " + r.w.path), ("-f", "origin", "x:f")
def root_path_over_main(r): r.orphan(); return r.add("leak.txt", "at " + r.w.path), ("-f", "origin", "x:main")
def root_path_removed_later(r): r.orphan(); r.add("k.txt"); s = r.add("leak.txt", "at " + r.w.path); r.drop("leak.txt"); return s, TO_X
def root_url(r): r.orphan(); return r.add("leak.txt", "see " + r.w.url), TO_X
def root_name_removed_later(r): r.orphan(); r.add("k.txt"); s = r.add("leak.txt", f"the box {r.w.name} ran it"); r.drop("leak.txt"); return s, TO_X


def root_merged_in(r):
    r.orphan(); s = r.add("leak.txt", "at " + r.w.path); r.main()
    r.g("merge", "-q", "--allow-unrelated-histories", "-m", "merge x", "x"); r.drop("leak.txt"); return s


def root_hidden_by_a_graft(r):
    """A local graft puts the leak under origin's main: a hook that follows it takes the leaking commit for public, and reads from there."""
    r.orphan(); s = r.add("leak.txt", "at " + r.w.path); r.drop("leak.txt"); r.g("replace", "--graft", r.A, s); return s, TO_X


# added by one commit and removed by a later one: in neither endpoint of the net diff
def removed_path(r): s = r.add("leak.txt", "at " + r.w.path); r.drop("leak.txt"); return s
def removed_url(r): s = r.add("leak.txt", "see " + r.w.url); r.drop("leak.txt"); return s
def removed_name(r): s = r.add("leak.txt", f"the box {r.w.name} ran it"); r.drop("leak.txt"); return s
def removed_file_name(r): f = f"notes-{r.w.name}.txt"; s = r.add(f); r.drop(f); return s


def removed_on_a_merged_side(r):
    r.branch("s"); s = r.add("leak.txt", "at " + r.w.path); r.drop("leak.txt"); r.add("s.txt"); r.main(); r.add("m.txt")
    r.g("merge", "-q", "--no-edit", "s"); return s


def removed_after_an_evil_merge(r):
    r.branch("s"); r.add("s.txt"); r.main(); r.add("m.txt"); r.g("merge", "-q", "--no-commit", "--no-ff", "s")
    s = r.add("evil.txt", "at " + r.w.path, "merge s"); r.drop("evil.txt"); return s


def removed_after_an_evil_octopus(r):
    for b in "ab":
        r.branch(b, r.A); r.add(b + ".txt")
    r.main(); r.add("m.txt"); r.add("e.txt", "at " + r.w.path); t = r.g("rev-parse", "HEAD^{tree}"); r.g("reset", "-q", "--hard", "HEAD~1")
    s = r.g("commit-tree", t, "-p", "HEAD", "-p", "a", "-p", "b", "-m", "octopus"); r.g("reset", "-q", "--hard", s); r.drop("e.txt"); return s


# in the tip, as the plainest push has it
def tip_path(r): return r.add("leak.txt", "at " + r.w.path)
def tip_key_behind_a_byte_order_mark(r): return r.add("leak.txt", f"\ufeff{r.w.key}: 0123")
def tip_url(r): return r.add("leak.txt", "see " + r.w.url)
def tip_name(r): return r.add("leak.txt", f"the box {r.w.name} ran it")
def tip_file_name(r): return r.add(f"notes-{r.w.name}.txt")
def tip_path_is_the_file_name(r): return r.add(r.w.path)
def tip_path_in_an_old_file(r): r.add("a.txt", "one\ntwo"); r.publish("main"); return r.add("a.txt", f"one\nat {r.w.path}\ntwo")
def tip_path_in_a_symlink(r): os.symlink("../" + r.w.path, os.path.join(r.W, "ln")); r.g("add", "ln"); return r.commit()


# the session trailer's shapes in a message
def message_key(r): return r.add("a.txt", msg=f"docs: x\n\n{r.w.key}: 0123")
def message_key_in_lower_case(r): return r.add("a.txt", msg=f"docs: x\n\n{r.w.key.lower()}: 0123")
def message_key_with_a_space(r): return r.add("a.txt", msg=f"docs: x\n\n{r.w.key} : 0123")
def message_session_url(r): return r.add("a.txt", msg="docs: x\n\nsee " + r.w.url)
def message_chat_url(r): return r.add("a.txt", msg="docs: x\n\nsee " + r.w.chat)
def message_path(r): return r.add("a.txt", msg="docs: x\n\nat " + r.w.path)
def message_name(r): return r.add("a.txt", msg=f"docs: x\n\nthe box {r.w.name} ran it")
def message_url_behind_a_mark(r): return r.add("a.txt", msg=f"docs: x\n\n{MARKS[2]}\nsee {r.w.url}")
def message_path_behind_a_mark(r): return r.add("a.txt", msg=f"docs: x\n\n{MARKS[0]}\nat {r.w.path}")


def message_key_in_mid_line(r): return r.add("a.txt", msg=f"docs: x\n\nmade in {r.w.key}: session_0123456789abcdef")
def message_url_without_its_scheme(r): return r.add("a.txt", msg="docs: x\n\nsee " + r.w.url.split("//")[1])
def message_key_behind_a_byte_order_mark(r): return r.add("a.txt", msg=f"docs: x\n\n\ufeff{r.w.key}: 0123")


def message_path_behind_a_nul(r):
    r.add("a.txt"); return r.raw(r.g("cat-file", "commit", "HEAD") + f"\n\0\nat {r.w.path}")


# what `git diff` does not print as an added line
def unprinted_plus_plus_path(r): return r.add("leak.txt", "++ at " + r.w.path)
def unprinted_plus_plus_name(r): return r.add("leak.txt", f"++ the box {r.w.name} ran it")
def unprinted_nul_path(r): return r.add("leak.txt", f"\0\nat {r.w.path}")
def unprinted_nul_name(r): return r.add("leak.txt", f"\0\nthe box {r.w.name} ran it")
# a table of strings: the end of one word, a NUL, the next word. Without the NUL the two are one word, and a shape that wants the start of a word finds none
def unprinted_path_behind_a_letter_and_a_nul(r): return r.add("leak.txt", f"abc\0{r.w.path}")
def unprinted_url_without_its_scheme_behind_a_letter_and_a_nul(r): return r.add("leak.txt", "abc\0" + r.w.url.split("//")[1])
def unprinted_name_behind_a_letter_and_a_nul(r): return r.add("leak.txt", f"abc\0{r.w.name}")
def unprinted_utf16_path(r): return r.add("leak.txt", f"at {r.w.path}\n".encode("utf-16"))
def unprinted_utf16_key_on_line_one(r): return r.add("leak.txt", f"{r.w.key}: 0123\n".encode("utf-16"))
def unprinted_no_diff_attribute(r): r.add(".gitattributes", "*.txt -diff"); return r.add("leak.txt", "at " + r.w.path)
def unprinted_external_diff(r): r.g("config", "diff.external", "true"); return r.add("leak.txt", "at " + r.w.path)


def unprinted_text_converter(r):
    r.g("config", "diff.q.textconv", "true"); r.add(".gitattributes", "*.txt diff=q"); return r.add("leak.txt", "at " + r.w.path)


def unprinted_replaced_object(r):
    s = r.add("leak.txt", "at " + r.w.path); r.branch("k", r.A); k = r.add("leak.txt"); r.main(); r.g("replace", s, k); return s


def tagged_merge(r, tagger, line):
    """A merge of an annotated tag: the tag object, its tagger and message included, stands in a header of the commit."""
    r.g("config", "user.name", r.w.name); r.branch("s"); r.add("s.txt"); r.g("config", "user.name", tagger)
    r.g("tag", "-a", "v", "-m", line); r.g("config", "user.name", r.w.name); r.main(); r.add("m.txt")
    head, _, body = r.g("cat-file", "commit", r.g("commit-tree", "HEAD^{tree}", "-p", "HEAD", "-p", "s", "-m", "merge v")).partition("\n\n")
    return r.raw(head + "\nmergetag " + r.g("cat-file", "tag", "v").replace("\n", "\n ") + "\n\n" + body)


def header_url_in_a_merged_tag(r): return tagged_merge(r, r.w.name, "see " + r.w.url)
def header_other_tagger(r): return tagged_merge(r, "other " + r.w.name, "release")


# accepted for ONE commit by a history baseline, once origin has that commit: the hook does not read such a commit again, so the scan is asked by itself, as CI asks it
def gone(r, which, text=None, f="leak.txt"):
    """The leak, and a commit that takes it out; a subject stays, so there the second commit is one more."""
    s = r.add(f, text or {"infra": box(r), "paths": "at " + r.w.path, "subject": CLEAN}[which], r.w.title if which == "subject" else "docs: a clean subject"); r.drop(f); return s


def row_of(r, which, s, *row): r.accept(which, *(row or {"paths": r.w.path_key, "infra": lambda s: (s[:12], "leak.txt", "1"), "subject": r.w.subject_key}[which](s)))


def asked(r, which, *more):
    """The exit of the gate that reads this list, over the whole branch, by itself: the scan, and for a subject the subject gate."""
    if which != "subject":
        return scan_alone(r, r.A + "..HEAD", *more)[0]
    return subprocess.run([sys.executable, "scripts/check_pr_descriptions.py", "--range", r.A + "..HEAD", *more], cwd=r.W, env=ENV, capture_output=True).returncode


def in_history(r, which, *wants, on="main", another=False, **leak):
    """A leak that a later commit takes out, on origin's branch `on`: the exit of the scan without the row, then with it."""
    r.branch("f"); s = gone(r, which, **leak); another and gone(r, which); r.publish("HEAD:" + on); got = [asked(r, which)]
    row_of(r, which, s, *([s[:12], r.w.infra.path_digest(leak["f"]), r.w.infra.PATH_KIND] if "f" in leak else [])); got.append(asked(r, which))
    return Alone([] if got == list(wants) else [f"exit {got}, not {list(wants)}"])


def alone_accepted_path(r): return in_history(r, "paths", 1, 0)
def alone_accepted_name(r): return in_history(r, "infra", 1, 0)
def alone_accepted_file_name(r): return in_history(r, "infra", 1, 0, text=CLEAN, f=f"notes-{r.w.name}.txt")
def alone_accepted_path_then_another(r): return in_history(r, "paths", 1, 1, another=True)
def alone_accepted_name_then_another(r): return in_history(r, "infra", 1, 1, another=True)
def alone_accepted_path_that_its_own_branch_has(r): return in_history(r, "paths", 1, 1, on="f")
def alone_accepted_name_that_its_own_branch_has(r): return in_history(r, "infra", 1, 1, on="f")
def alone_accepted_file_name_that_its_own_branch_has(r): return in_history(r, "infra", 1, 1, on="f", text=CLEAN, f=f"notes-{r.w.name}.txt")
def accepted_path_of_its_own_push(r): s = gone(r, "paths"); row_of(r, "paths", s); return s
def accepted_name_of_its_own_push(r): s = gone(r, "infra"); row_of(r, "infra", s); return s


# the list of accepted SUBJECTS, which the hook's third arm reads (row 468)
SUBJECT_RED = "the subject gate RED"
def alone_accepted_subject(r): return in_history(r, "subject", 1, 0)
def alone_accepted_subject_then_another(r): return in_history(r, "subject", 1, 1, another=True)
def alone_accepted_subject_that_its_own_branch_has(r): return in_history(r, "subject", 1, 1, on="f")
def accepted_subject_of_its_own_push(r): s = gone(r, "subject"); row_of(r, "subject", s); return s, ("origin", "HEAD:main"), SUBJECT_RED
def accepted_subject_in_a_row_that_the_push_brings(r): s = gone(r, "subject"); row_of(r, "subject", s); r.g("add", "-f", "scripts/" + BASE["subject"]); r.commit(); return s, ("origin", "HEAD:main"), SUBJECT_RED


def alone_accepted_subject_with_the_word_in_its_body(r):
    """The row accepts the subject of a public commit, and never its body."""
    s = r.add("a.txt", msg=f"{r.w.title}\n\nand for {r.w.lane} again"); r.publish("HEAD:main"); row_of(r, "subject", s); rc = asked(r, "subject")
    return Alone([] if rc == 1 else [f"exit {rc}, not 1"])


def alone_accepted_subject_by_the_named_default_branch(r):
    """CI names the default branch: main has the commit here, and no other name makes it public."""
    s = gone(r, "subject"); r.publish("HEAD:main"); r.g("push", "-q", "--no-verify", "origin", r.A + ":refs/heads/master"); row_of(r, "subject", s)
    return Alone(f"--default {n}: exit {rc}, not {want}" for n, want in (("main", 0), ("master", 1), ("gone", 1)) if (rc := asked(r, "subject", "--default", n)) != want)


def alone_tips_that_are_no_commits(r):
    """The caller's file of tips goes to git as arguments: a line that is an option is a scan that could not look."""
    r.add("a.txt"); f = os.path.join(r.W, "tips"); wrong = []
    for text, want in (("^" + r.A, (0, 0)), ("", (0, 0)), ("^" + r.A + "\n--all", (2, 1)), ("--all", (2, 1))):
        with open(f, "w", encoding="utf-8", newline="") as fh:
            fh.write(text + "\n")
        got = tuple(asked(r, which, "--public", f) for which in ("paths", "subject")); wrong += [] if got == want else [f"exits {got}, not {want}, for {text[-5:]!r}"]
    return Alone(wrong)


# origin has the listed commit on another branch, so the push reads it again. While origin can be asked, the row accepts it; when origin
# is out of reach and the push goes elsewhere, this clone's copy of origin's refs says so alone, and no row accepts anything (row 464)
def another_branch_has(r, which): s = gone(r, which); r.publish("HEAD:elsewhere"); row_of(r, which, s); return s
def clean_accepted_path_that_another_branch_has(r): another_branch_has(r, "paths")
def clean_accepted_name_that_another_branch_has(r): another_branch_has(r, "infra")
def clean_accepted_subject_that_another_branch_has(r): another_branch_has(r, "subject")


def out_of_reach(r):
    """From here on r.O is another remote, and origin's address leads nowhere."""
    second = os.path.join(os.path.dirname(r.O), "second.git"); git("init", "-q", "--bare", second)
    r.g("remote", "add", "second", second); r.g("remote", "set-url", "origin", os.path.join(os.path.dirname(r.O), "nowhere.git")); r.O = second


def accepted_path_while_origin_is_out_of_reach(r): s = another_branch_has(r, "paths"); out_of_reach(r); return s, ("second", "HEAD:main")
def accepted_name_while_origin_is_out_of_reach(r): s = another_branch_has(r, "infra"); out_of_reach(r); return s, ("second", "HEAD:main")
def accepted_subject_while_origin_is_out_of_reach(r): s = another_branch_has(r, "subject"); out_of_reach(r); return s, ("second", "HEAD:main"), SUBJECT_RED
def clean_push_while_origin_is_out_of_reach(r): r.add("a.txt"); out_of_reach(r); return None, ("second", "HEAD:main")


# two refs in one push: each is read, whichever comes first, and the clean one does not go out alone
def two_refs(r, *order): r.branch("ok"); r.add("ok.txt"); r.main(); s = r.add("leak.txt", "at " + r.w.path); return s, ("origin", *order)
def tip_path_before_a_clean_ref(r): return two_refs(r, "main", "ok")
def tip_path_behind_a_clean_ref(r): return two_refs(r, "ok", "main")
def clean_two_refs(r): r.branch("ok"); r.add("ok.txt"); r.main(); r.add("m.txt"); return None, ("origin", "main", "ok")


# accepted in the TREE: a line of one file, byte for byte, or a file's name; taken out and put back it is no new occurrence
def put_back(r, path, text, *row, to=None):
    r.accept("tree", *row, "residue"); r.add(path, text); r.publish("main"); r.drop(path); r.publish("main"); return r.add(to or path, text)


def clean_pinned_line_put_back(r):
    """A line that a ruling keeps, one of the paths gate's pins: this scratch repository is given one, for its own name and file."""
    line, full = "at " + r.w.path, os.path.join(r.W, "scripts", "check_private_paths.py")
    r.add("leak.txt", line); r.publish("main"); r.g("fetch", "-q", "origin")
    with open(full, encoding="utf-8") as fh:
        text = fh.read()
    assert text.count("\nEXEMPT = [") == 1
    with open(full, "w", encoding="utf-8", newline="") as fh:
        pin = {"repo": "o", "ref": "main", "file": "leak.txt", "sha": r.w.line_sha(line)}
        fh.write(text.replace("\nEXEMPT = [", f"\nEXEMPT = [\n    {pin},"))
    r.drop("leak.txt"); r.add("leak.txt", line)


def box(r): return f"the box {r.w.name} ran it"
def clean_accepted_name_put_back(r): put_back(r, "leak.txt", box(r), "leak.txt", r.w.infra.line_sha(box(r)))
def clean_accepted_file_name_put_back(r): f = f"notes-{r.w.name}.txt"; put_back(r, f, CLEAN, r.w.infra.path_digest(f), r.w.infra.PATH_KIND)
def accepted_name_in_another_file(r): return put_back(r, "leak.txt", box(r), "leak.txt", r.w.infra.line_sha(box(r)), to="other.txt")


# a pointer to a row of a private work list, in NEW text; and the same line where it was public before
def pointer_in_a_new_line(r): r.add("a.txt", "one"); r.publish("main"); return r.add("a.txt", f"one\n{r.w.pointer}")
def pointer_removed_later(r): s = r.add("leak.txt", r.w.pointer); r.drop("leak.txt"); return s
def pointer_in_a_message(r): return r.add("a.txt", msg="docs: x\n\n" + r.w.pointer)
def pointer_in_an_edited_line(r): r.add("a.txt", r.w.pointer); r.publish("main"); return r.add("a.txt", r.w.pointer + " and more")


def pointer_that_a_branch_under_master_has(r):
    """A branch whose name begins like a default branch's is one more branch: a line that it holds is new to the one that is pushed."""
    r.branch("master/f"); r.add("a.txt", r.w.pointer); r.publish("master/f"); r.main(); r.branch("g"); return r.add("b.txt", r.w.pointer), ("origin", "g")


def pointer_beside_a_merge(r):
    """The default branch is taken in, and the merge itself invents a line."""
    r.branch("f"); r.add("f.txt"); r.publish("f"); r.main(); r.add("m.txt"); r.publish("main"); r.g("checkout", "-q", "f")
    r.g("merge", "-q", "--no-edit", "--no-commit", "main"); return r.add("f.txt", r.w.pointer), ("origin", "f")


def clean_pointer_that_moves(r):
    """One commit takes the line out of one file and writes it, indented, into another that stood before."""
    r.add("a.txt", f"one\n{r.w.pointer}\ntwo"); r.add("b.txt", "b"); r.publish("main")
    with open(os.path.join(r.W, "a.txt"), "w", encoding="utf-8", newline="") as fh:
        fh.write("one\ntwo\n")
    r.g("add", "a.txt"); r.add("b.txt", f"b\n    {r.w.pointer}")


def clean_pointer_beside_an_edit(r): r.add("a.txt", f"{r.w.pointer}\none"); r.publish("main"); r.add("a.txt", f"{r.w.pointer}\ntwo")


def clean_pointer_merged_in(r):
    r.branch("f"); r.add("f.txt"); r.publish("f"); r.main(); r.add("m.txt", r.w.pointer, "docs: x\n\n" + r.w.pointer); r.publish("main")
    r.g("checkout", "-q", "f"); r.g("merge", "-q", "--no-edit", "main"); return None, ("origin", "f")


def clean_pointer_that_the_mainline_has(r):
    """A branch writes a line that the default branch got meanwhile: no commit of the branch has it, and it is public."""
    r.branch("f"); r.add("f.txt"); r.publish("f"); r.main(); r.add("m.txt", r.w.pointer); r.publish("main"); r.g("checkout", "-q", "f")
    r.add("n.txt", r.w.pointer); return None, ("origin", "f")


def clean_pointer_that_moves_on_a_branch(r):
    """An old branch holds the line and the default branch does not."""
    r.branch("f"); r.add("a.txt", f"one\n{r.w.pointer}"); r.publish("f"); r.add("b.txt", f"{r.w.pointer}\ntwo"); return None, ("origin", "f")


def alone_pointer_over_the_mainline(r):
    """CI's range, from a branch's old tip to a merge that takes the default branch in, holds the default branch's own commits: they are
    not charged. The default branch's own push is."""
    r.branch("f"); old = r.add("f.txt"); r.main(); r.add("m.txt", "at " + r.w.pointer, "docs: x\n\n" + r.w.pointer); r.publish("main"); own = scan_alone(r, r.A + "..HEAD")[0]
    r.drop("m.txt"); r.publish("main"); r.g("checkout", "-q", "f"); r.g("merge", "-q", "--no-edit", "main"); taken = scan_alone(r, old + "..HEAD")[0]
    return Alone(([] if own == 1 else [f"the default branch's own push: exit {own}, not 1"]) + ([] if taken == 0 else [f"the default branch taken in: exit {taken}, not 0"]))


def clean_pointer_out_and_back(r):
    """One push takes the line out and puts it back. The branch's published tip holds it, and the default branch does not."""
    r.branch("f"); r.add("a.txt", f"one\n{r.w.pointer}"); r.publish("f"); r.add("a.txt", "one"); r.add("a.txt", f"one\n{r.w.pointer}\ntwo")
    return None, ("origin", "f")


def both_arms(r, rng, *more, want=0):
    """What each of the two arms says to a range, as CI asks them: to one that holds nothing new, 0."""
    p = subprocess.run([sys.executable, "scripts/check_private_paths.py", "--range", rng, *more], cwd=r.W, env=ENV, capture_output=True)
    return Alone(f"{arm}{' '.join(('', *more))}: exit {rc}, not {want}" for arm, rc in (("gate_scan", scan_alone(r, rng, *more)[0]), ("--range", p.returncode)) if rc != want)


def alone_pointer_by_the_name_of_the_default_branch(r):
    """A branch with the other usual name has the line, and the push brings one commit more: the line is public only where that branch is the
    default one. The caller names it."""
    r.add("a.txt", r.w.pointer); r.publish("HEAD:master"); r.add("b.txt")
    return Alone(w for n, want in (("main", 1), ("master", 0), ("gone", 1)) for w in both_arms(r, r.A + "..HEAD", "--default", n, want=want))


def alone_pointer_out_and_back_on_the_mainline(r):
    """The same, read by CI after the default branch received it: then no reference but the range's own start holds the line."""
    old = r.add("a.txt", f"one\n{r.w.pointer}"); r.publish("main"); r.add("a.txt", "one"); r.add("a.txt", f"one\n{r.w.pointer}\ntwo"); r.publish("main")
    return both_arms(r, old + "..HEAD")


def alone_pointer_that_the_forge_merges(r):
    """The default branch got the line meanwhile and a branch writes it too. The forge merges, and CI reads the default branch's own push."""
    r.branch("f"); r.add("f.txt"); r.main(); old = r.add("m.txt", r.w.pointer); r.publish("main"); r.g("checkout", "-q", "f"); r.add("n.txt", r.w.pointer)
    r.main(); r.g("merge", "-q", "--no-ff", "-m", "docs: a merge", "f"); r.publish("main")
    return both_arms(r, old + "..HEAD")


def alone_pointer_that_an_older_branch_copies(r):
    """The default branch has dropped the line. A branch from before copies it, and the forge merges: it was public where that branch began."""
    r.add("a.txt", f"one\n{r.w.pointer}"); r.publish("main"); r.branch("f"); r.add("b.txt", r.w.pointer); r.main(); old = r.add("a.txt", "one"); r.publish("main")
    r.g("merge", "-q", "--no-ff", "-m", "docs: a merge", "f"); r.publish("main"); return both_arms(r, old + "..HEAD")


def alone_pointer_that_the_mainline_dropped_later(r):
    """A branch takes the default branch in with the line, and the default branch drops it: only the parents of the branch's next commit hold it."""
    r.branch("f"); r.add("f.txt"); r.publish("f"); old = r.g("rev-parse", "f"); r.main(); r.add("m.txt", r.w.pointer); r.publish("main"); r.g("checkout", "-q", "f")
    r.g("merge", "-q", "--no-edit", "main"); r.main(); r.add("m.txt", "row 9"); r.publish("main"); r.g("checkout", "-q", "f"); r.add("g.txt", r.w.pointer)
    got = scan_alone(r, old + "..f")[0]; return Alone([] if got == 0 else [f"exit {got}, not 0"])


def alone_pointer_in_a_tag(r):
    """A new tag's message is new text: through the hook, beside a tag that says the bare row."""
    wrong = []
    for name, want, line in (("v1", 0, "see row 9"), ("v2", 1, r.w.pointer)):
        r.g("tag", "-a", name, "-F", "-", inp=f"a release\n\n{line}\n"); rc, out = r.push("origin", name); there = name in git("-C", r.O, "tag").split()
        if (rc != 0) != bool(want) or there == bool(want) or (want and ("pre-push REFUSED" not in out or r.w.pointer in out)):
            wrong.append(f"the tag that {'names the list' if want else 'says the bare row'}: exit {rc}, landed {there}")
    return Alone(wrong)


# accepted by a committed list of MESSAGES, which names a published commit: the scan by itself, for CI reads a range that holds old commits. The message of that
# commit passes, and nothing else does: no other commit, no file and no header of this one, no finding of another gate; and no commit that origin does not have
def listed(r, which, s, *row, want, public=True):
    if public:
        r.publish("HEAD:main")
    r.accept(which + " message", s, *row); got = scan_alone(r, r.A + "..HEAD")[0]; return Alone([] if got == want else [f"exit {got}, not {want}"])


def linked(r, which, s, *row):
    """The list is a link: to a file it is that file, and to nothing it is a list that is not there, which accepts nothing."""
    f = os.path.join(r.W, "scripts", BASE[which + " message"]); os.path.exists(f) and os.replace(f, f + ".real")
    os.symlink(f + ".real", f); wrong = listed(r, which, s, *row, want=0); os.remove(f + ".real"); got = scan_alone(r, r.A + "..HEAD")[0]
    return Alone(wrong + ([] if got == 1 else [f"exit {got}, not 1, for a link to nothing"]))


def alone_listed_path(r): return listed(r, "path", message_path(r), r.w.what, want=0)
def alone_listed_path_then_another(r): s = message_path(r); r.add("b.txt", msg="docs: x\n\nat " + r.w.path); return listed(r, "path", s, r.w.what, want=1)
def alone_listed_path_in_its_file_too(r): return listed(r, "path", r.add("leak.txt", "at " + r.w.path, "docs: x\n\nat " + r.w.path), r.w.what, want=1)
def alone_listed_path_in_its_header_too(r): s = tagged_merge(r, r.w.name, "at " + r.w.path); return listed(r, "path", r.raw(r.g("cat-file", "commit", s) + "\n\nat " + r.w.path), r.w.what, want=1)
def alone_listed_path_in_a_header_alone(r): return listed(r, "path", tagged_merge(r, r.w.name, "at " + r.w.path), r.w.what, want=1)
def alone_listed_path_beside_a_url(r): return listed(r, "path", r.add("a.txt", msg=f"docs: x\n\nat {r.w.path}\nsee {r.w.url}"), r.w.what, want=1)
def alone_listed_path_beside_a_name(r): return listed(r, "path", r.add("a.txt", msg=f"docs: x\n\nat {r.w.path}\n{box(r)}"), r.w.what, want=1)
def alone_listed_name(r): return listed(r, "name", message_name(r), "BODY", want=0)
def alone_listed_name_in_the_subject(r): return listed(r, "name", r.add("a.txt", msg="docs: " + box(r)), "SUBJECT", want=0)
def alone_listed_name_in_the_other_part(r): return listed(r, "name", message_name(r), "SUBJECT", want=1)
def alone_listed_name_in_both_parts(r): return listed(r, "name", r.add("a.txt", msg=f"docs: {box(r)}\n\n{box(r)}"), "SUBJECT", want=1)
def alone_listed_name_then_another(r): s = message_name(r); r.add("b.txt", msg="docs: x\n\n" + box(r)); return listed(r, "name", s, "BODY", want=1)
def alone_listed_name_beside_a_path(r): return listed(r, "name", r.add("a.txt", msg=f"docs: x\n\n{box(r)}\nat {r.w.path}"), "BODY", want=1)
def alone_listed_name_in_a_header(r): return listed(r, "name", tagged_merge(r, r.w.name, box(r)), "BODY", want=1)
def alone_listed_name_in_a_bad_row(r): return listed(r, "name", message_name(r)[:12], "BODY", want=2)
def alone_listed_path_by_a_short_id(r): return listed(r, "path", message_path(r)[:12], r.w.what, want=1)
def alone_listed_path_in_a_row_of_the_id_alone(r): return listed(r, "path", message_path(r), want=0)
def alone_listed_name_in_a_row_of_the_id_alone(r): return listed(r, "name", message_name(r), want=2)
def alone_listed_path_twice(r): s = message_path(r); r.accept("path message", s, r.w.what); return listed(r, "path", s, r.w.what, want=0)
def alone_listed_name_twice(r): s = message_name(r); r.accept("name message", s, "BODY"); return listed(r, "name", s, "BODY", want=0)
def alone_listed_path_in_a_list_that_is_a_link(r): return linked(r, "path", message_path(r), r.w.what)
def alone_listed_name_in_a_list_that_is_a_link(r): return linked(r, "name", message_name(r), "BODY")
def alone_listed_name_on_the_second_line(r): return listed(r, "name", r.add("a.txt", msg="docs: x\n" + box(r)), "SUBJECT", want=1)
def alone_listed_name_behind_a_carriage_return(r): return listed(r, "name", r.add("a.txt", msg=f"docs: x\r{box(r)}\n\nmore"), "SUBJECT", want=0)
def alone_listed_name_behind_a_carriage_return_as_body(r): return listed(r, "name", r.add("a.txt", msg=f"docs: x\r{box(r)}\n\nmore"), "BODY", want=1)


def alone_listed_path_in_a_header_behind_an_empty_line(r):
    """A header line that holds only a NUL, or only a byte order mark, is no end of the headers."""
    wrong = []
    for mark in ("\0", "\ufeff"):
        r.g("reset", "-q", "--hard", r.A); r.add("a.txt"); head, _, body = r.g("cat-file", "commit", "HEAD").partition("\n\n")
        s = r.raw(f"{head}\n{mark}\nnote at {r.w.path}\n\n{body}"); r.g("push", "-q", "-f", "--no-verify", "origin", "HEAD:main"); r.accept("path message", s, r.w.what)
        got = scan_alone(r, r.A + "..HEAD")[0]; wrong += [] if got == 1 else [f"exit {got}, not 1, behind {mark!r}"]
    return Alone(wrong)


def alone_name_in_a_message_by_its_line(r):
    """The finding names the line of the message, whichever part it stands in."""
    wrong = []
    for msg, n in ((f"docs: {box(r)}", 1), (f"docs: x\n\n{box(r)}", 3)):
        r.add("a.txt", f"for line {n}", msg); out = scan_alone(r, "HEAD~1..HEAD")[1]; wrong += [] if f"at line {n}\n" in out else [f"line {n} is not named"]
    return Alone(wrong)


# a row that the push itself brings, or that nobody has committed: the commit it names is not public yet, so the row accepts nothing
def alone_listed_path_not_public(r): return listed(r, "path", message_path(r), r.w.what, want=1, public=False)
def alone_listed_name_not_public(r): return listed(r, "name", message_name(r), "BODY", want=1, public=False)
# what CI sees after the push: origin has the commit, on the branch that brought it and nowhere else. The caller says nothing, so the default branch is asked
def on_its_branch(r, which, find, *row, on="f", want=1): r.branch("f"); s = find(r); r.publish("HEAD:" + on); return listed(r, which, s, *row, want=want, public=False)
def alone_listed_path_that_its_own_branch_has(r): return on_its_branch(r, "path", message_path, r.w.what)
def alone_listed_name_that_its_own_branch_has(r): return on_its_branch(r, "name", message_name, "BODY")
def alone_listed_path_that_a_branch_named_like_it_has(r): return on_its_branch(r, "path", message_path, r.w.what, on="old/main")
def alone_listed_path_that_a_branch_under_master_has(r): return on_its_branch(r, "path", message_path, r.w.what, on="master/f")
def alone_listed_path_that_a_master_has(r): return on_its_branch(r, "path", message_path, r.w.what, on="master", want=0)


def alone_listed_path_by_the_name_of_the_default_branch(r):
    """The caller names the default branch, as the workflow does: no other branch is a witness, a branch with the other usual name included."""
    s = message_path(r); r.publish("HEAD:master"); r.accept("path message", s, r.w.what)
    got = [(n, want, scan_alone(r, r.A + "..HEAD", "--default", n)[0]) for n, want in (("main", 1), ("master", 0), ("gone", 1), ("", 1))]
    return Alone(f"the default branch is {n!r}: exit {rc}, not {want}" for n, want, rc in got if rc != want)


def message_listed_path_of_its_own_push(r): s = message_path(r); r.accept("path message", s, r.w.what); return s
def message_listed_name_of_its_own_push(r): s = message_name(r); r.accept("name message", s, "BODY"); return s


def message_listed_path_after_a_purge(r):
    """Origin has taken the commit back, and this clone's copy of origin's branch still names it: the row does not bring it back."""
    r.branch("f"); s = message_path(r); r.publish("f"); git("-C", r.O, "update-ref", "-d", "refs/heads/f"); r.accept("path message", s, r.w.what); return s, ("origin", "f:g")


def alone_public_by_the_callers_word(r):
    """The hook has asked origin what it has now, and says so in a file: its word stands above this clone's copy of origin's refs, in both directions."""
    s = message_path(r); r.accept("path message", s, r.w.what); f = os.path.join(r.W, ".git", "public"); wrong = []
    for tip, want in ((s, 0), (r.A, 1), (None, 1)):
        if tip == r.A:
            r.publish("HEAD:main")
        with open(f, "w", encoding="utf-8", newline="") as fh:
            fh.write(f"^{tip}\n" if tip else "")
        got = scan_alone(r, r.A + "..HEAD", "--public", f)[0]; wrong += [] if got == want else [f"exit {got}, not {want}, where origin has {'the commit' if tip == s else 'its parent' if tip else 'nothing'}"]
    return Alone(wrong + ([] if scan_alone(r, r.A + "..HEAD", "--public", f + ".gone")[0] == 2 else ["a file that is not there is not exit 2"]))


# a list that can not be read is no empty list, and no finding
def unread(r, which, s, *row, how):
    r.publish("HEAD:main"); r.accept(which + " message", s, *row); f = os.path.join(r.W, "scripts", BASE[which + " message"])
    if how == "folder":
        os.remove(f); os.mkdir(f)
    else:
        with open(f, "ab") as fh:
            fh.write(b"# \xff\n")
    got, out = scan_alone(r, r.A + "..HEAD"); return Alone(([] if got == 2 else [f"exit {got}, not 2"]) + (["a Traceback"] if "Traceback" in out else []))


def alone_listed_path_in_a_list_that_is_a_folder(r): return unread(r, "path", message_path(r), r.w.what, how="folder")
def alone_listed_path_in_a_list_with_a_bad_byte(r): return unread(r, "path", message_path(r), r.w.what, how="byte")
def alone_listed_name_in_a_list_that_is_a_folder(r): return unread(r, "name", message_name(r), "BODY", how="folder")
def alone_listed_name_in_a_list_with_a_bad_byte(r): return unread(r, "name", message_name(r), "BODY", how="byte")


# clean pushes: what the arm must NOT refuse
def clean_push(r): r.add("a.txt")
def clean_root(r): r.orphan(); r.add("ok.txt"); return None, TO_X
def clean_added_then_removed(r): r.add("a.txt"); r.drop("a.txt")
def clean_plus_plus(r): r.add("a.txt", "++ " + CLEAN)
def clean_binary(r): r.add("a.bin", bytes(range(256)) * 40)
def clean_name_in_unicode(r): r.add("caf\u00e9 \u2192 x.txt")
def clean_mode_change(r): r.add("x.sh"); r.g("update-index", "--chmod=+x", "x.sh"); r.commit()
def clean_removal_of_residue(r): r.add("res.txt", "at " + r.w.path); r.publish("main"); r.drop("res.txt")
def clean_move_of_residue(r):
    r.add("res.txt", f"one\nat {r.w.path}\n{box(r)}\ntwo"); r.publish("main"); r.g("mv", "res.txt", "moved.txt"); r.commit("docs: move the note")


def removed_beside_a_move(r):
    r.add("a.txt", "one\ntwo"); r.publish("main"); r.g("mv", "a.txt", "b.txt")
    s = r.add("b.txt", f"one\nat {r.w.path}\ntwo"); r.drop("b.txt"); return s


def clean_edit_beside_residue(r): r.add("res.txt", f"at {r.w.path}\none"); r.publish("main"); r.add("res.txt", f"at {r.w.path}\ntwo")
def clean_merged_tag_of_the_author(r): tagged_merge(r, r.w.name, "release")
def clean_rewind(r): r.add("a.txt"); r.publish("main"); r.g("reset", "-q", "--hard", r.A); return None, ("-f", "origin", "main")
def gitlink(r): r.g("update-index", "--add", "--cacheinfo", "160000," + "1" * 40 + ",sub"); r.commit()
def clean_submodule(r): gitlink(r)
def clean_submodule_becomes_a_file(r): gitlink(r); r.g("rm", "-q", "--cached", "sub"); r.add("sub")
def clean_message_that_names_the_key(r): r.add("a.txt", msg=f"docs: x\n\nno `{r.w.key}:` line and no {r.w.key}: trailer, in any form")
def clean_message_in_latin_1(r): r.add("a.txt"); r.raw(r.g("cat-file", "commit", "HEAD").encode() + b"\n\ncaf\xe9")


def clean_signature_with_four_letters(r):
    r.add("a.txt"); head, _, body = r.g("cat-file", "commit", "HEAD").partition("\n\n")
    r.raw(f"{head}\ngpgsig -----BEGIN PGP SIGNATURE-----\n \n iQ{r.w.name}/x\n -----END PGP SIGNATURE-----\n\n{body}")


def clean_long_line(r):
    """One line of 64,000 characters without a space: the paths gate began a path again at each of them, 24 s an arm."""
    r.add("a.txt", "a.b-" * 16000)


def clean_empty_commit(r): r.g("commit", "-q", "--no-verify", "--allow-empty", "-m", "docs: empty")


def clean_merge_over_residue(r):
    r.branch("f"); r.add("f.txt"); r.publish("f"); r.main(); r.add("res.txt", "at " + r.w.path); r.publish("main")
    r.g("checkout", "-q", "f"); r.g("merge", "-q", "--no-edit", "main"); return None, ("origin", "f")


def removed_file_that_was_a_submodule(r):
    gitlink(r); r.g("rm", "-q", "--cached", "sub"); s = r.add("sub", "at " + r.w.path); r.drop("sub"); return s


# the scan cannot look: a CLEAN push is refused, and the words say which
def blind(r, say, name, text):
    full = os.path.join(r.W, name)
    with open(full, encoding="utf-8") as fh:
        old = fh.read()
    with open(full, "w", encoding="utf-8", newline="") as fh:
        fh.write(text(old))
    return r.add("a.txt"), ("origin", "HEAD:main"), say


CANNOT = "could NOT RUN"
def blind_scanner_exits_2(r): return blind(r, CANNOT, ".githooks/gate_scan.py", lambda s: "import sys\nsys.exit(2)\n")
def blind_scanner_does_not_parse(r): return blind(r, "", ".githooks/gate_scan.py", lambda s: "def (\n")
def blind_paths_gate_lacks_a_function(r): return blind(r, CANNOT, "scripts/check_private_paths.py", lambda s: s.replace("def load_history_baseline" if r.w.keyed else "def load_hist_baseline", "def other") + "\n")
def blind_infra_gate_lacks_a_function(r): return blind(r, CANNOT, "scripts/check_infra_names.py", lambda s: s.replace("def _hist_path_accepted", "def other") + "\n")


def blind_scanner_is_missing(r):
    r.add("k.txt"); r.publish("main"); f = os.path.join(r.W, ".githooks", "gate_scan.py")
    if os.path.exists(f):
        os.remove(f)
    return r.add("a.txt"), ("origin", "HEAD:main"), "is not in this working tree"


# a gate alone: a clean message passes with every mark in it, and a leak behind each mark is a finding, as it is without one
def alone(gate, leak):
    def case(r):
        wrong = []
        for what, want, before in [("a clean message", 0, "\n".join(MARKS)), ("a leak", 1, "")] + [(f"a leak behind {m!a}", 1, m) for m in MARKS]:
            r.add("a.txt", what, f"docs: x\n\n{before}\n{leak(r.w) if want else CLEAN}")
            p = subprocess.run([sys.executable, "scripts/" + gate, "--range", "HEAD~1..HEAD"], cwd=r.W, env=ENV, capture_output=True)
            if p.returncode != want:
                wrong.append(f"{what}: exit {p.returncode}, not {want}")
        return Alone(wrong)
    return case


class Alone(list):
    """What is wrong with a case that pushes nothing."""


alone_paths_gate = alone("check_private_paths.py", lambda w: "at " + w.path)
alone_trailer_gate = alone("check_commit_trailers.py", lambda w: "see " + w.url)
alone_infra_gate = alone("check_infra_names.py", lambda w: f"the box {w.name} ran it")
alone_subject_gate = alone("check_pr_descriptions.py", lambda w: f"for {w.lane} only")


def alone_commit_msg_scan(r):
    """What the commit-msg hook asks: a message that is not UTF-8 is read, and a key behind a byte order mark is found."""
    wrong = []
    for want, text in ((0, b"docs: caf\xe9\n"), (1, f"docs: x\n\n\ufeff{r.w.key}: 0123\n".encode())):
        with open(os.path.join(r.W, "msg"), "wb") as fh:
            fh.write(text)
        p = subprocess.run([sys.executable, ".githooks/gate_scan.py", "message", "--trailers-gate", "scripts/check_commit_trailers.py", "msg"],
                           cwd=r.W, env=ENV, capture_output=True)
        if p.returncode != want:
            wrong.append(f"exit {p.returncode}, not {want}")
    return Alone(wrong)


def alone_tag_scan(r):
    """A tag's own message, with a key on a line behind a byte order mark and without one. prove_pre_push.sh drives the hook's tags."""
    wrong = []
    for want, line in ((0, CLEAN), (1, "\ufeff" + r.w.key + ": 0123")):
        r.g("tag", "-f", "-a", "v", "-F", "-", inp="a release\n\n" + line + "\n")
        p = subprocess.run([sys.executable, ".githooks/gate_scan.py", "tag", "--trailers-gate", "scripts/check_commit_trailers.py",
                            "--paths-gate", "scripts/check_private_paths.py", "--subject-gate", "scripts/check_pr_descriptions.py",
                            "--infra-gate", "scripts/check_infra_names.py", r.g("rev-parse", "v")], cwd=r.W, env=ENV, capture_output=True)
        if p.returncode != want:
            wrong.append(f"exit {p.returncode}, not {want}")
    return Alone(wrong)


def removed_name_in_an_evil_merge(r):
    """A merge brings a new file of its own, and its NAME is the finding."""
    r.branch("s"); r.add("s.txt"); r.main(); r.add("m.txt"); r.g("merge", "-q", "--no-commit", "--no-ff", "s")
    f = f"notes-{r.w.name}.txt"; s = r.add(f, msg="merge s"); r.drop(f); return s


def clean_merge_of_two_edits_of_one_file(r):
    """The default branch holds an accepted line; a branch edits the same file and merges it in: the line comes from the second parent."""
    body = "\n".join("line %d" % i for i in range(9))
    r.add("a.txt", body); r.publish("main"); r.g("fetch", "-q", "origin"); r.branch("f"); r.add("a.txt", body + "\nmine")
    r.main(); r.add("a.txt", f"at {r.w.path}\n" + body); r.publish("main"); r.g("fetch", "-q", "origin")
    r.g("checkout", "-q", "f"); r.g("merge", "-q", "-m", "merge main", "main"); return None, ("origin", "f")


def scan_alone(r, rng, *more):
    p = subprocess.run([sys.executable, ".githooks/gate_scan.py", "push", "--trailers-gate", "scripts/check_commit_trailers.py", "--paths-gate",
                        "scripts/check_private_paths.py", "--infra-gate", "scripts/check_infra_names.py", *more, rng], cwd=r.W, env=ENV, capture_output=True)
    return p.returncode, (p.stdout + p.stderr).decode("utf-8", "replace")


def alone_tree_without_a_word(r):
    """This program, asked for another checkout and not told which: a refusal, and no traceback."""
    p = subprocess.run([sys.executable, os.path.abspath(__file__), "--tree"], capture_output=True)
    return Alone([] if p.returncode == 2 and b"Traceback" not in p.stderr else [f"exit {p.returncode}, not 2, or a traceback"])


def alone_scan_of_nothing(r):
    """An empty range, and a blob that is not there: could not look, never clean."""
    wrong = [] if scan_alone(r, "HEAD..HEAD")[0] == 2 else ["an empty range is not exit 2"]
    r.add("a.txt"); b = r.g("rev-parse", "HEAD:a.txt"); os.remove(os.path.join(r.W, ".git", "objects", b[:2], b[2:]))
    return Alone(wrong + ([] if scan_alone(r, "HEAD~1..HEAD")[0] == 2 else ["a missing blob is not exit 2"]))


def alone_scan_withholds_the_text(r):
    """Its words reach a public CI log: a finding in a message, in a line and in a file's name, and none of the three is printed."""
    r.add(f"notes-{r.w.name}.txt", "at " + r.w.path, f"docs: x\n\nat {r.w.path}\nthe box {r.w.name} ran it"); rc, out = scan_alone(r, "HEAD~1..HEAD")
    return Alone(([] if rc == 1 else [f"exit {rc}, not 1"]) + [f"a {k} is printed" for k, w in (("path", r.w.path), ("name", r.w.name)) if w in out])


def alone_names_of_the_caller(r):
    """git gives a hook GIT_DIR and GIT_INDEX_FILE, and a hook may start this file: a repository that stands under both keeps every byte."""
    v = os.path.join(os.path.dirname(r.W), "victim")
    shutil.copytree(r.W, v)

    def held():
        return {f: f.read_bytes() for f in pathlib.Path(v).rglob("*") if f.is_file()}

    before = held()
    p = subprocess.run([sys.executable, os.path.abspath(__file__), "--tree", r.W, "clean_push", "tip_path"], capture_output=True,
                       env=dict(ENV, GIT_DIR=os.path.join(v, ".git"), GIT_INDEX_FILE=os.path.join(v, ".git", "index")))
    return Alone(([] if p.returncode == 0 else [f"exit {p.returncode}, not 0, under a caller's GIT_DIR"])
                 + ([] if before == held() else ["the caller's repository was written to"]))


def message_chat_url_without_its_scheme(r): return r.add("a.txt", msg="docs: x\n\nsee " + r.w.chat.split("//")[1])
def message_windows_path_that_ends_at_a_root(r): return r.add("a.txt", msg="docs: x\n\nin ..\\" + r.w.path.split("/")[0])


def alone_every_message_is_read(r):
    """Each gate over two commits, with the leak in the message of the OLDER one: a reader that stops at the first message says clean."""
    wrong = []
    for script, leak in (("check_private_paths.py", "at " + r.w.path), ("check_commit_trailers.py", "see " + r.w.url),
                         ("check_infra_names.py", f"the box {r.w.name} ran it"), ("check_pr_descriptions.py", f"for {r.w.lane} only")):
        r.add("a.txt", script, "docs: x\n\n" + leak); r.add("a.txt", script + ", again")
        p = subprocess.run([sys.executable, "scripts/" + script, "--range", "HEAD~2..HEAD"], cwd=r.W, env=ENV, capture_output=True)
        if p.returncode != 1:
            wrong.append(f"{script}: exit {p.returncode}, not 1")
    return Alone(wrong)


CASES = {k: v for k, v in list(globals().items())
         if k.split("_")[0] in ("root", "removed", "tip", "message", "unprinted", "header", "accepted", "pointer", "clean", "blind", "alone") and "_" in k
         and isinstance(v, types.FunctionType)}


def run(tree, words, name):
    """[] when the case reads as stated, else what is wrong with it, in words that carry no fixture."""
    top = tempfile.mkdtemp(prefix="push-shapes-")
    try:
        r = Repo(tree, top, words)
        got = CASES[name](r)
        if isinstance(got, Alone):
            return list(got)
        leak, args, *say = got if isinstance(got, tuple) else (got, ("origin", "HEAD:main"))
        start = time.monotonic()
        rc, out = r.push(*args)
        wrong, took = [], time.monotonic() - start
        if took > SLOW:
            wrong.append(f"the push took {took:.0f} s")
        if "Traceback" in out:
            wrong.append("a Traceback")
        if leak is None:
            if rc or "pre-push OK" not in out:
                wrong.append("a clean push was refused" if rc else "no receipt")
        else:
            if r.landed(leak):
                wrong.append("IT LANDED")
            elif rc == 0 or "pre-push REFUSED" not in out:
                wrong.append("not refused by the hook")
            elif (say[0] if say else "carries a forbidden shape (named above)") not in out:
                wrong.append("refused, and not for its own reason")
            crc, _ = r.push("--no-verify", *args)
            if crc or not r.landed(leak):
                wrong.append("CONTROL: the same push with --no-verify does not land it")
        if wrong:
            wrong += ["  | " + words.withheld(l)[:200] for l in out.splitlines() if "REFUSED" in l or "Error" in l][:6]
        return wrong
    except Exception as e:  # a fixture that did not build tests nothing: a failure, by its kind
        return [f"the case could not be built: {type(e).__name__}: {words.withheld(str(e))[:200]}"]
    finally:
        shutil.rmtree(top, ignore_errors=True)


def main(argv):
    tree = HERE
    if argv == ["--tree"]:
        print("push_shapes_test: --tree wants the folder of another checkout behind it", file=sys.stderr)
        return 2
    if argv[:1] == ["--tree"]:
        tree, argv = os.path.abspath(argv[1]), argv[2:]
    unknown = [a for a in argv if a not in CASES]
    if unknown:
        print(f"push_shapes_test: no case named {unknown}", file=sys.stderr)
        return 2
    try:
        words = Words(tree)
    except (AssertionError, AttributeError, OSError) as e:
        print(f"push_shapes_test: the fixtures could not be read out of the gates: {type(e).__name__}: {e}", file=sys.stderr)
        return 2
    names = argv or [n for n in CASES if (words.pointer or "pointer" not in n) and (words.listed or "listed_name" not in n)]
    if not words.pointer:
        print("NOT RUN: the pointer cases (this repository's paths gate has no shape of new text)")
    if not words.listed:
        print("NOT RUN: the cases of a listed name (this repository's infra gate has no list of accepted messages)")
    with concurrent.futures.ThreadPoolExecutor(max_workers=min(8, os.cpu_count() or 2)) as pool:
        results = list(pool.map(lambda n: run(tree, words, n), names))
    bad = 0
    for name, wrong in zip(names, results):
        bad += bool(wrong)
        print(("FAIL " if wrong else "ok   ") + name + ("" if not wrong else ": " + "\n".join(wrong)))
    clean, solo = (sum(n.startswith(p) for n in names) for p in ("clean", "alone"))
    print(f"push_shapes_test: {len(names) - bad} of {len(names)} as stated ({len(names) - clean - solo} pushes that must be refused, "
          f"{clean} clean, {solo} scans alone)")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
