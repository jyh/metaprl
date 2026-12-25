#!/usr/bin/env python3
"""gate_scan.py -- the hooks ask the GATES' questions, with the gates' own patterns.

Nothing here spells a forbidden shape. The patterns and the matching functions are LOADED FROM THE GATE SCRIPTS the
caller names, and a gate that cannot be loaded is a refusal (exit 2), never a pass.

    message   what .githooks/commit-msg asks of one message, before the commit exists
    push      what .githooks/pre-push asks of the commits a push sends, ONE COMMIT AT A TIME
    tag       what it asks of a pushed tag object, which no commit holds

WHY `push` READS OBJECTS AND NOT A DIFF (scripts/push_shapes_test.py drives it, by real pushes)
---------------------------------------------------------------------------------------------
The `--range A..B` arms scan the added lines of one NET diff. Three things are then never read, and all are pushed:
  - a commit of the push's own ROOT: no two-dot range holds it, so its files were not read at all;
  - a line that one commit adds and a later one removes: it is in neither endpoint;
  - whatever `git diff` does not PRINT as an added line: a line that itself begins with `++` (printed as `+++`, the
    mark of a file header), a file that git calls binary (one NUL byte will do) or that .gitattributes marks `-diff`
    or gives a text converter, and every line there is under a configured external diff.
So `push` walks the commits, asks `git diff-tree` which BLOBS each one brings, and reads the blobs. What a commit
introduces: for each path, the lines of its blob that no parent has at that path. For a merge that is the content no
parent carries, so a merge that only brings a branch in is charged for nothing, and one that invents a line is charged.
The commit object is read too (its message and every header but the two identities), and the NAME of each file that
no parent has. Each row goes to all three gates: session trailers, private paths, infrastructure names.

The message is read from the object as well: `git log` with a mark of our own between two messages ends one early where the
mark stands in its text, and git itself prints a message only as far as its first NUL.

ACCEPTED: a line or a file name with an infrastructure name that the baseline of the tree holds for that file, as the gate's --range does,
and a line that one of the paths gate's pins keeps; these two name no commit. And what a list names for one very commit, if ORIGIN HAS THAT
COMMIT: a finding of the gates' history baselines, and a finding in a MESSAGE, where the gate has a list of published messages. Every list
is read from the working tree, so a push could bring, or merely hold, the row that accepts what it publishes itself. What origin has
is what the caller's --public says (the hook asks origin). With no such word it is what the default branch has, by this clone's copy of it:
in CI the pushed branch is a ref of origin already, so "origin has it" is true of every commit that a branch brings. --default names that
branch (the workflow knows it); with no name it is origin/main or origin/master, and a branch pushed under the other one is its own witness.
NOT SEEN: text inside a compressed file (a PDF, an archive); the author and committer identities; a commit's signature; a second
copy of a line inside a file that already had it; a line that a commit takes out with one file and brings in with a new one.

The findings name the commit, the file and the line, and withhold the text: this output reaches a public CI log.

USAGE (the hooks are the callers; the repo root is the working directory)
    gate_scan.py message --trailers-gate T MSGFILE
    gate_scan.py push --trailers-gate T --paths-gate P --infra-gate I [--public FILE] [--default NAME] RANGE
                                                                      FILE: `^<sha>` a line, each tip that origin has now
    gate_scan.py tag --trailers-gate T --paths-gate P --subject-gate S [--infra-gate I] TAGSHA
exit 0 clean, 1 finding (named on stderr), 2 could not look (refuse).

ONE FILE FOR EVERY REPOSITORY THAT HAS THE THREE GATES: a change here is a change in each of them, and their copies are equal
byte for byte. `load_gate`, `message` and `tag` began in jyh/saltworks, `push` in jyh/saltbench.
This file is 100644 on purpose: the hooks invoke it as "$PY" gate_scan.py after choosing an interpreter by execution.
"""
import argparse
import itertools
import os
import re
import subprocess
import sys
import types


def load_gate(path: str, needs: tuple):
    """Exec a gate's source as a module. Its main() sits behind __main__, so
    nothing runs. Returns None when the file is unreadable or lacks a name the
    caller needs -- the caller refuses, it never falls back to a local copy."""
    try:
        with open(path, encoding="utf-8") as fh:
            src = fh.read()
    except OSError:
        return None
    mod = types.ModuleType("_gate_" + str(abs(hash(path))))
    mod.__file__ = path
    try:
        exec(compile(src, path, "exec"), mod.__dict__)
    except Exception as e:  # a gate that cannot load is a gate that cannot look
        print(f"gate_scan: {path} failed to load: {type(e).__name__}: {e}", file=sys.stderr)
        return None
    missing = [n for n in needs if not hasattr(mod, n)]
    if missing:
        print(f"gate_scan: {path} lacks {', '.join(missing)}", file=sys.stderr)
        return None
    return mod


# A local `git replace` shows another object than the one that is pushed: every object here is read as it is.
ENV = dict(os.environ, GIT_NO_REPLACE_OBJECTS="1")


def git(*args: str) -> str:
    return subprocess.run(["git", *args], capture_output=True, text=True,
                          encoding="utf-8", errors="replace", check=True, env=ENV).stdout


def show(rows, verb: str) -> None:
    for ident, what, line in rows:
        print(f"    {ident}  {verb} {what}", file=sys.stderr)
        # The trailer gate returns a LINE NUMBER in place of the text (desk PX);
        # the paths gate returns the line, and this output is local.
        if isinstance(line, int):
            print(f"        at line {line}", file=sys.stderr)
        elif line:
            print(f"        {line[:110]}", file=sys.stderr)


def message_mode(trailers, msgfile: str) -> int:
    try:
        with open(msgfile, "rb") as fh:
            body = text_of(fh.read())
    except OSError as e:
        print(f"gate_scan: cannot read the message file: {e}", file=sys.stderr)
        return 2
    found = trailers.scan([("message", body)])
    if found:
        show(found, "carries")
        return 1
    return 0


class Objects:
    """One `git cat-file --batch`: the bytes of an object, by its name."""

    def __init__(self):
        self.p = subprocess.Popen(["git", "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, env=ENV)

    def read(self, sha: str) -> bytes:
        self.p.stdin.write(sha.encode() + b"\n")
        self.p.stdin.flush()
        head = self.p.stdout.readline().split()
        if len(head) != 3:
            raise LookupError(f"object {sha[:10]} could not be read")
        data = self.p.stdout.read(int(head[2]) + 1)
        if len(data) != int(head[2]) + 1:
            raise LookupError(f"object {sha[:10]} was cut short")
        return data[:-1]


def text_of(data: bytes) -> str:
    """The text of an object, whatever git calls it. The NULs go first: they are what makes a file `binary`, and what stands
    between the letters of UTF-16. A byte order mark goes too: behind it a pattern that wants the start of a line finds none."""
    data = data.replace(b"\0", b"")
    if data.startswith((b"\xff\xfe", b"\xfe\xff")):
        data = data[2:]
    return data.decode("utf-8", "replace").replace("\ufeff", "")


def lines_of(data: bytes) -> list:
    return text_of(data).splitlines()


def lines_as_they_are(data: bytes):
    """(number, line) for each line that holds a NUL, with it: a word right behind a letter and a NUL is one word with that letter once the NUL
    is gone, and a shape that wants the start of a word does not find it (gemini, 2026-12-25)."""
    if b"\0" in data:
        yield from ((i, l) for i, l in enumerate(data.decode("utf-8", "replace").splitlines(), 1) if "\0" in l)


def changes(sha: str, parents: list) -> list:
    """(path, mode, blob, [the parents' (mode, blob)]) for every path this commit brings or changes against ALL its parents.
    The plumbing command: no attribute, diff driver, prefix or colour of the clone's configuration reaches it."""
    how = ["-c"] if len(parents) > 1 else ["--root"]
    out = subprocess.run(["git", "diff-tree", "-r", "-z", "--no-commit-id", "--no-renames", *how, sha],
                         capture_output=True, check=True, env=ENV).stdout
    toks, rows, n = out.split(b"\0"), [], max(1, len(parents))
    for meta, path in zip(toks[0::2], toks[1::2]):
        f = meta.decode().lstrip(":").split()
        if len(f) != 2 * n + 3:
            raise LookupError(f"diff-tree on {sha[:10]} printed a row this scan does not know")
        rows.append((path.decode("utf-8", "replace"), f[n], f[2 * n + 1], list(zip(f, f[n + 1:2 * n + 1]))))
    return rows


def introduced(objs, sha: str, parents: list):
    """(path, line number, line) for each line that no parent has at that path, and (path, 0, path) for a new name. A line with a NUL
    in it comes without its NULs, and at the end of its file once more as it is, its number below zero.
    A new file is read against the files that the same commit takes away: a file that is moved brings no line."""
    rows, gone = changes(sha, parents), None

    def both(blob):
        data = objs.read(blob)
        yield from lines_of(data)
        yield from (l for _, l in lines_as_they_are(data))
    for path, mode, blob, olds in rows:
        if not blob.strip("0"):
            continue                       # deleted: leaving is the repair
        olds = [(m, o) for m, o in olds if o.strip("0")]
        new = not olds
        if new:
            yield path, 0, path
        olds = [o for m, o in olds if m != "160000"]
        if mode == "160000" or blob in olds:
            continue                       # a submodule's commit is not in this repository; or only the mode changed
        if new and gone is None:
            gone = set()
            for o in {o for _, _, b, was in rows if not b.strip("0") for m, o in was if o.strip("0") and m != "160000"}:
                gone.update(both(o))
        had = set(gone) if new else set()
        for o in olds:
            had.update(both(o))
        data = objs.read(blob)
        for i, line in itertools.chain(enumerate(lines_of(data), 1), ((-i, l) for i, l in lines_as_they_are(data))):     # one list at a time
            if line not in had:
                yield path, i, line


def commit_text(objs, sha: str) -> tuple:
    """(the headers, the message) of the commit object, without its two identities, which every public commit carries, and without its
    signature, in which any four letters can stand. A header can hold text too (a merged tag's own message stands in one); the merged
    tag's tagger is left out when it is one of the two. The two are parted in the BYTES: `text_of` takes a NUL and a byte order mark
    away, and a header line that holds nothing else would then end the headers."""
    head, _, body = objs.read(sha).partition(b"\n\n")
    lines = text_of(head).split("\n")
    own = {_identity(l) for l in lines if l.startswith(("author ", "committer "))}
    kept, out = [], False
    for l in lines:
        if not l.startswith(" "):       # a line that begins with a space goes on with the header above it
            out = l.startswith(("author ", "committer ", "gpgsig"))
        if not out and not (l.startswith(" tagger ") and _identity(l.strip()) in own):
            kept.append(l)
    return "\n".join(kept), text_of(body)


def accepted_paths(paths, public):
    """(commit, path, line, shape) -> is it in the private-paths gate's own history baseline, and the commit public? Asked in the
    gate's own form: (commit, file, digest of the line) where the gate has `history_key`, (commit, shape) in jyh/saltbench. Or is
    it a line that a ruling keeps in this repository, one of the gate's pins?"""
    pins = paths.active_exemptions()
    if hasattr(paths, "history_key"):
        base = paths.load_history_baseline() or set()

        def listed(sha, path, line, what):
            return paths.history_key(sha, path, line) in base
    else:
        base = paths.load_hist_baseline()

        def listed(sha, path, line, what):
            return (sha[:12], what) in base
    return lambda sha, path, line, what: (listed(sha, path, line, what) and public(sha)) or not paths.partition([(path, what, line)], pins)[0]


def accepted_names(infra, public):
    """(commit, path, line; None for the file's name) -> does the infrastructure-name gate accept it? By either of its lists: the
    residue of that very commit, which has to be public, or the residue of the TREE, which is a line of one file, byte for byte, or a file's name. A line
    of that list taken out and put back is no new occurrence, and the gate's own --range says the same."""
    hist, tree = infra.load_hist_baseline(), infra.load_tree_baseline() or set()

    def ask(sha, path, line):
        if line is None:
            return (infra._hist_path_accepted(hist, sha[:12], path) and public(sha)) or infra._path_row_accepts(tree, path) is not None
        return (infra._hist_line_accepted(hist, sha[:12], path) and public(sha)) or infra._line_row_accepts(tree, path, infra.line_sha(line)) is not None
    return ask


def at_origin(tips, name=None):
    """commit -> did origin have it before this push? `tips` is a file of the caller's, `^<sha>` a line. None: does the default branch have
    it, by this clone's copy of that ref? No other branch is asked, for the pushed one may be among them; no such ref: no commit is public.
    `name` is the default branch's, where the caller knows it."""
    default = ["refs/remotes/origin/" + n for n in (("main", "master") if name is None else (name,))]     # git takes each as a folder too: a branch master/x is no default branch
    have = [f for f in git("for-each-ref", "--format=%(refname)", *default).split() if f in default] if tips is None else []
    if tips is not None:
        with open(tips, encoding="utf-8") as fh:
            have = [l.strip().removeprefix("^") for l in fh if l.strip()]
        if not all(re.fullmatch(r"[0-9a-f]{40,64}", h) for h in have):
            raise ValueError("a line of the --public file is not ^<commit>")      # `--all` would make every commit public
    return lambda sha: not git("rev-list", "--max-count=1", sha, "--not", *have, "--").strip()


def accepted_messages(paths, infra, public):
    """(commit, its message) -> the findings of the two gates in that message that no list of published messages keeps, as (shape,
    line). The paths gate names a commit, the infrastructure-name gate a commit and a part of its message: SUBJECT is the first line,
    up to the line feed as that gate has it, BODY what follows. A gate without such a list accepts none, a list that can not be read
    is a refusal, and a row for a commit that origin does not have accepts nothing."""
    said = getattr(paths, "load_msg_baseline", set)() or set()
    try:
        named = getattr(infra, "load_message_baseline", set)()
    except getattr(infra, "MessageBaselineError", ()) as e:
        raise LookupError(f"the list of accepted messages of the infra gate: {e}") from e

    def left(sha, message):
        out = [] if sha in said and public(sha) else [(what, "") for _, what, _ in paths.scan([(sha, message)])]
        subject, _, body = message.partition("\n")
        for part, text, above in (("SUBJECT", subject, 0), ("BODY", body, 1)):
            if not ((sha, part) in named and public(sha)):
                out += [("an infrastructure name", n + above) for _, n, _ in infra.scan([(sha, text)])]
        return out
    return left


def push_mode(trailers, paths, infra, rev_range: str, tips=None, name=None) -> int:
    commits = [l.split() for l in git("rev-list", "--parents", rev_range, "--").splitlines() if l.strip()]
    # FAIL CLOSED, the gates' own rule: nothing scanned is not nothing wrong.
    if not commits:
        print(f"gate_scan: ZERO commits in '{rev_range}' -- refusing to call that clean.", file=sys.stderr)
        return 2
    objs = Objects()
    had = at_origin(tips, name)
    accepted, accepted_name, in_message = accepted_paths(paths, had), accepted_names(infra, had), accepted_messages(paths, infra, had)
    msg_bad, line_bad = [], []
    # Shapes that are asked of NEW text only, where the paths gate has any (a gate without them is said so below): a line that a
    # parent or the default branch holds already is old, and a commit that the default branch has is not this push's.
    fresh = getattr(paths, "NEW_ONLY", [])
    public, landed = paths.mainline(rev_range, name) if fresh else ([], set())
    nlines = nnames = nbase = 0

    def place(short, path):
        named = [(path, path)]
        return f"{short} " + ("a file whose NAME is a finding" if infra.scan(named) or paths.scan(named) or trailers.scan(named) else path)
    for sha, *parents in commits:
        short = sha[:10]
        head, message = commit_text(objs, sha)       # no list accepts a header
        text = [(short, head + "\n\n" + message)]
        msg_bad += [(short, what, ln) for _, what, ln in trailers.scan(text)]
        msg_bad += [(short, what, "") for _, what, _ in paths.scan([(short, head)])]
        msg_bad += [(short, "an infrastructure name", ln) for _, ln, _ in infra.scan([(short, head)])]
        msg_bad += [(short, *found) for found in in_message(sha, message)]
        ask, hits, told = fresh if sha not in landed else [], [], set()
        msg_bad += [(short, what, "") for _, what, _ in paths.scan(text, ask)] if ask else []
        for path, i, line in introduced(objs, sha, parents):
            nlines, nnames, i = nlines + (i > 0), nnames + (i == 0), abs(i)
            row = [(path, line)]
            whats = [w for _, w, _ in trailers.scan(row)]
            for _, w, hit in paths.scan(row):
                if i and accepted(sha, path, hit, w):
                    nbase += 1
                else:
                    whats.append(w)
            if infra.scan(row):
                if accepted_name(sha, path, line if i else None):
                    nbase += 1
                else:
                    whats.append("an infrastructure name")
            if whats:
                line_bad += [(place(short, path), w if i else w + ", in the file's NAME", i or "") for w in whats if (path, i, w) not in told]
            if ask and i:
                hits += [h for h in paths.scan([((path, i), line)], ask) if (path, i, h[1]) not in told]
                whats += [h[1] for h in hits if h[0] == (path, i)]
            told.update((path, i, w) for w in whats)
        line_bad += [(place(short, path), w, i) for (path, i), w, _ in paths.only_new(hits, parents + public)] if hits else []
    if msg_bad:
        print(f"REFUSED: {len(msg_bad)} finding(s) in the commit message(s): a commit carries a shape a gate forbids.",
              file=sys.stderr)
        show(msg_bad, "carries")
    if line_bad:
        print(f"REFUSED: {len(line_bad)} line(s) or name(s) INTRODUCED by a commit in this push match a gate's"
              " forbidden shape.\n  Per commit, so a line that a later commit removes still counts:"
              " its blob is pushed either way.", file=sys.stderr)
        show(line_bad, "introduces")
    if msg_bad or line_bad:
        return 1
    print(f"gate_scan OK: {len(commits)} commit(s) one at a time -- each commit object, {nlines} introduced line(s) and "
          f"{nnames} new file name(s) vs {len(trailers.FORBIDDEN)} trailer shape(s), {len(paths.FORBIDDEN)} path shape(s), "
          f"{len(fresh) or 'NO'} shape(s) of new text and the infra-name list" + (f"; {nbase} accepted by a committed baseline" if nbase else "") + ".")
    return 0


def _identity(header_line: str) -> str:
    """`tagger Name <e@x> 1700000000 -0700` -> `Name <e@x>` (the date is not identity)."""
    rest = header_line.split(None, 1)[1] if " " in header_line else ""
    return re.sub(r"(?<!\s)\s+\d+\s+[+-]\d{4}\s*$", "", rest).strip()


def tag_mode(trailers, paths, subject, infra, tag_sha: str) -> int:
    """EVERY pushed tag object is read, whether or not origin has its commit: the
    hook's range arms read commits, and the object carries a name, a message and a
    tagger line of its own that no commit holds. Walk the chain (a tag may point at a tag), scan each object's raw
    text with the trailer, private-paths and infra-names patterns and its message
    with the subject gate, and name every object scanned. Anything that is not an
    annotated tag, or a chain that does not end at a commit, is 'could not look'.

    THE TAGGER HEADER IS MEASURED BY WHAT IT ADDS. A tagger identity byte-equal to
    the author or committer of the tagged commit adds nothing: that commit is
    already public. It is the identity of every public commit in the repository,
    and the infra-name list matches it, so scanning it refused EVERY tag the owner
    makes (found at the first real push, 2026-10-15 18:13). Such a header is left
    out of the scan and the receipt says so; any OTHER header and the message are
    scanned as before, and a tagger that the commit does not carry is scanned."""
    seen, obj = [], tag_sha
    for _ in range(8):
        try:
            typ = git("cat-file", "-t", obj).strip()
        except subprocess.CalledProcessError as e:
            print(f"gate_scan: cannot read object {obj[:10]}: {e.stderr.strip()}", file=sys.stderr)
            return 2
        if typ == "commit":
            break
        if typ != "tag":
            print(f"gate_scan: {obj[:10]} is a {typ}, not an annotated tag chain ending at a commit -- refusing.",
                  file=sys.stderr)
            return 2
        raw = text_of(git("cat-file", "tag", obj).encode())
        if not raw.strip():
            print(f"gate_scan: tag object {obj[:10]} read EMPTY -- refusing to call that clean.", file=sys.stderr)
            return 2
        seen.append((obj, raw))
        nxt = [l.split(None, 1)[1].strip() for l in raw.partition("\n\n")[0].splitlines() if l.startswith("object ")]
        if len(nxt) != 1:
            print(f"gate_scan: tag object {obj[:10]} has no single 'object' header -- refusing.", file=sys.stderr)
            return 2
        obj = nxt[0]
    else:
        print("gate_scan: tag chain deeper than 8 -- refusing.", file=sys.stderr)
        return 2
    if not seen:
        print(f"gate_scan: {tag_sha[:10]} is a commit, not a tag object -- nothing for the tag arm to read.",
              file=sys.stderr)
        return 2
    try:
        commit_head = git("cat-file", "commit", obj).split("\n\n", 1)[0]
    except subprocess.CalledProcessError as e:
        print(f"gate_scan: cannot read the tagged commit {obj[:10]}: {e.stderr.strip()}", file=sys.stderr)
        return 2
    public_ids = {_identity(l) for l in commit_head.splitlines() if l.startswith(("author ", "committer "))}
    public_ids.discard("")
    skipped = 0

    bad = []
    for sha, raw in seen:
        short = "tag " + sha[:10]
        head, sep, body = raw.partition("\n\n")
        kept = []
        for l in head.splitlines():
            if l.startswith("tagger ") and _identity(l) in public_ids:
                skipped += 1
                continue
            kept.append(l)
        raw = "\n".join(kept) + sep + body
        bad += [(short, what, ln) for _, what, ln in trailers.scan([(short, raw)])]
        bad += [(short, what, ln) for _, what, ln in paths.scan([(short, raw)])]
        fresh = getattr(paths, "NEW_ONLY", [])      # a new tag's message is new text
        bad += [(short, what, "") for _, what, _ in paths.scan([(short, raw)], fresh)] if fresh else []
        if infra is not None:
            bad += [(short, "an infrastructure name", f"line {ln}") for _, ln, _ in infra.scan([(short, raw)])]
        # The object carries the tag's NAME as well, and it need not be the name of the ref it is pushed to.
        for name in (l[4:] for l in kept if l.startswith("tag ")):
            for where, what in subject.subject_scan([(short + " name", name, "subject")]):
                bad.append((where, what, ""))
        message = raw.split("\n\n", 1)[1] if "\n\n" in raw else ""
        for where, what in subject.subject_scan(subject.message_rows(message, short + " message")):
            bad.append((where, what, ""))
    if bad:
        print(f"REFUSED: {len(bad)} finding(s) in the tag object(s) this push adds:", file=sys.stderr)
        show(bad, "carries")
        return 1
    print(f"gate_scan OK: {len(seen)} tag object(s) -- raw text vs {len(trailers.FORBIDDEN)} trailer shape(s), "
          f"{len(paths.FORBIDDEN)} path shape(s), "
          + ("the infra-name list" if infra is not None else "NO infra-name gate in this repository")
          + "; name and message vs the subject gate"
          + (f"; {skipped} tagger header(s) equal to the tagged commit's author/committer NOT scanned (already public)"
             if skipped else "")
          + ".")
    return 0


def main(argv) -> int:
    ap = argparse.ArgumentParser(description="the hooks' view of the gates")
    sub = ap.add_subparsers(dest="mode", required=True)
    m = sub.add_parser("message")
    p = sub.add_parser("push")
    t = sub.add_parser("tag")
    for q in (m, p, t):
        q.add_argument("--trailers-gate", required=True)
    for q in (p, t):
        q.add_argument("--paths-gate", required=True)
        q.add_argument("--infra-gate", required=q is p, default=None)
    t.add_argument("--subject-gate", required=True)
    m.add_argument("msgfile")
    p.add_argument("--public", default=None)
    p.add_argument("--default", default=None)
    p.add_argument("range")
    t.add_argument("tagsha")
    args = ap.parse_args(argv)

    def gate(name: str, *needs):
        """The gate, or None after saying so: load_gate names what is missing, never a fallback."""
        path = getattr(args, name + "_gate")
        mod = load_gate(path, needs)
        if mod is None:
            print(f"gate_scan: the {name} gate could not be loaded from {path}.", file=sys.stderr)
        return mod

    trailers = gate("trailers", "FORBIDDEN", "scan")
    if trailers is None:
        return 2
    if args.mode == "message":
        return message_mode(trailers, args.msgfile)
    if args.mode == "push":
        paths = gate("paths", "FORBIDDEN", "scan")
        infra = gate("infra", "FORBIDDEN", "scan", "load_hist_baseline", "_hist_line_accepted", "_hist_path_accepted",
                     "load_tree_baseline", "_line_row_accepts", "_path_row_accepts", "line_sha")
        return 2 if paths is None or infra is None else push_mode(trailers, paths, infra, args.range, args.public, args.default)
    paths = gate("paths", "FORBIDDEN", "scan")
    subject = gate("subject", "subject_scan", "message_rows")
    infra = gate("infra", "FORBIDDEN", "scan") if args.infra_gate else None
    if paths is None or subject is None or (args.infra_gate and infra is None):
        return 2
    return tag_mode(trailers, paths, subject, infra, args.tagsha)


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except (subprocess.CalledProcessError, LookupError, AttributeError, OSError, ValueError) as e:
        # "Could not look" must not read as a finding (1) any more than as a pass (0). ValueError: a list with a byte that is not UTF-8.
        why = (e.stderr or "") if isinstance(e, subprocess.CalledProcessError) else str(e)
        why = why.decode("utf-8", "replace") if isinstance(why, bytes) else why
        print(f"gate_scan: could not look: {why.strip() or e}", file=sys.stderr)
        sys.exit(2)
