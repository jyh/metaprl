#!/bin/sh
# prove_pre_push.sh -- RED PROVEN BEFORE GREEN IS BELIEVED, for .githooks/pre-push.
#
# A guard that has only ever been seen to pass is indistinguishable from a guard
# that cannot fail. This prover drives BOTH arms of .githooks/pre-push against a
# real `git push` into a real (scratch, bare) remote:
#
#   GREEN arms  -- a clean push must SUCCEED **and print its receipt**. A silent
#                  success is not evidence: a hook that never ran passes too.
#   RED arms    -- a private-record path in a commit MESSAGE, the same path in a
#                  FILE the commit ADDS, each of the FIVE trailer shapes in a
#                  message, and a path and a URL each ADDED THEN REMOVED inside
#                  one push must each be REFUSED, and the remote ref must NOT
#                  have moved. The add-then-remove arms first show the net-diff
#                  gate alone passing, so they test the population they name.
#                  A lane name in a SUBJECT only, a family reference in a
#                  SUBJECT only, and a lane name in a BODY only are each REFUSED
#                  too (desk QA), each after a control shows the two older arms
#                  passing that range.
#   FAIL CLOSED -- with the scanner missing, a clean push is refused; so it is
#                  with the subject gate missing.
#   DELETE arm  -- deleting a ref pushes no objects and must be ALLOWED.
#   REWIND arm  -- a clean force-push that moves a ref BACKWARDS must be ALLOWED
#                  (desk ML #6: the range picker tests ancestry, not existence).
#   MUTATION    -- the same refused push must SUCCEED with `--no-verify`. Without
#     CONTROL      this arm, every red above is equally consistent with "the push
#                  would have failed anyway", and the prover would prove nothing.
#
# ⛔ THE FIXTURES ARE NOT RETYPED. The forbidden shapes are read OUT OF THE GATE
#    SCRIPTS THEMSELVES (check_private_paths._EMPLOYER and
#    check_commit_trailers._SESSION_KEY), assembled at run time. Two reasons, and
#    the second is not style: a retyped fixture drifts silently when the gate's
#    list changes, AND this prover is a TRACKED FILE that the gate's own tree
#    ratchet scans -- spelling a private path here would make the prover trip the
#    gate it exists to drive.
#
# ⛔ THE SANDBOX IS REACHED BY ABSOLUTE PATH AND `git -C`, NEVER BY `cd`. A
#    fixture that reaches its sandbox by changing directory can, on any early
#    failure, run its git commands against THE REPOSITORY UNDER TEST.
#
# usage:  sh .githooks/prove_pre_push.sh
set -u

HERE=$(cd "$(dirname "$0")" && pwd)
REPO=$(cd "$HERE/.." && pwd)
HOOK="$HERE/pre-push"
PATHS_GATE="$REPO/scripts/check_private_paths.py"
TRAILER_GATE="$REPO/scripts/check_commit_trailers.py"
SUBJECT_GATE="$REPO/scripts/check_pr_descriptions.py"
INFRA_GATE="$REPO/scripts/check_infra_names.py"
CERT_GATE="$REPO/scripts/check_cert_imports.py"
SUBJECT_BASELINE="$REPO/scripts/subject_debt_baseline.tsv"

fail=0
note() { printf '%s\n' "$*"; }
bad()  { printf 'FAIL %s\n' "$*"; fail=$((fail + 1)); }

[ -f "$HOOK" ]         || { note "FAIL: no $HOOK"; exit 2; }
[ -x "$HOOK" ]         || { note "FAIL: $HOOK is not executable -- it would be INERT on this platform"; exit 2; }
[ -f "$PATHS_GATE" ]   || { note "FAIL: no $PATHS_GATE"; exit 2; }
[ -f "$TRAILER_GATE" ] || { note "FAIL: no $TRAILER_GATE"; exit 2; }
[ -f "$SUBJECT_GATE" ] || { note "FAIL: no $SUBJECT_GATE"; exit 2; }
[ -f "$INFRA_GATE" ] || { note "FAIL: no $INFRA_GATE"; exit 2; }
[ -f "$SUBJECT_BASELINE" ] || { note "FAIL: no $SUBJECT_BASELINE"; exit 2; }

PY=
for c in python3 python py; do
  if "$c" -c "" >/dev/null 2>&1; then PY="$c"; break; fi
done
[ -n "$PY" ] || { note "FAIL: no working python interpreter"; exit 2; }

# ---- fixtures, read out of the gates ---------------------------------------
# Loading a gate as a module runs no main(): both guard it behind __main__.
read_const() {
  "$PY" - "$1" "$2" <<'PYEOF'
import sys, types
src_path, expr = sys.argv[1], sys.argv[2]
mod = types.ModuleType("_gate_under_proof")
mod.__file__ = src_path
with open(src_path, encoding="utf-8") as fh:
    exec(compile(fh.read(), src_path, "exec"), mod.__dict__)
print(eval(expr, mod.__dict__))
PYEOF
}

# ---- this proof's own output is scanned before it is printed -----------------
# A CI log on a public repository is public. From 2026-10-15 ARM 22's receipt PRINTED the listed name it
# had proved absent, in every run, and the run was green. So the proof runs as a child, and what it says
# reaches the log only through the gate's own list: a listed name is printed as <name N>, N its index in
# FORBIDDEN, and is a FAILURE of the proof. If the output cannot be scanned it is withheld, exit 2.
# LIMIT: the infrastructure names only; the prover names no other gate's word in a receipt by convention.
show_scanned() { # <file> -> the file with every listed name as <name N>; 0 none, 1 some, 3 could not scan
  "$PY" - "$INFRA_GATE" "$1" <<'PYEOF'
import re, sys, types
try:
    mod = types.ModuleType("_gate_under_proof")
    mod.__file__ = sys.argv[1]
    with open(sys.argv[1], encoding="utf-8") as fh:
        exec(compile(fh.read(), sys.argv[1], "exec"), mod.__dict__)
    names = list(mod.FORBIDDEN)
    with open(sys.argv[2], encoding="utf-8", errors="replace") as fh:
        text = fh.read()
    assert names and text
except Exception:
    sys.exit(3)
hits = 0
for i in sorted(range(len(names)), key=lambda k: -len(names[k])):
    text, n = re.subn(re.escape(names[i]), "<name %d>" % i, text, flags=re.I)
    hits += n
sys.stdout.buffer.write(text.encode("utf-8", "replace"))
sys.exit(1 if hits else 0)
PYEOF
}
if [ "${1:-}" != --scanned ]; then
  OWN=$(mktemp -d) || { note "FAIL: mktemp -d"; exit 2; }
  trap 'rm -rf -- "${OWN:?}"' EXIT
  # the scan can go red: a planted line carrying a listed name must come back by index, never in clear, and so must the same
  #   name UPPER-CASED on a second line and Title-cased on a third (the scan folds case: two spellings alone would pass a scan that
  #   matched just those two). The three spellings must be three, or the case lines prove nothing (a name with no letters).
  [ "$(read_const "$INFRA_GATE" 'len({FORBIDDEN[1], FORBIDDEN[1].upper(), FORBIDDEN[1].title()})')" = 3 ] || {
    note "FAIL: the planted name's three spellings are not three, so the case-folding lines would prove nothing"; exit 2; }
  read_const "$INFRA_GATE" '"planted: " + FORBIDDEN[1] + "\nPLANTED: " + FORBIDDEN[1].upper() + "\nPlanted: " + FORBIDDEN[1].title()' > "$OWN/plant"
  show_scanned "$OWN/plant" > "$OWN/plant.out"; prc=$?
  if [ "$prc" -ne 1 ] || [ "$(cat "$OWN/plant.out")" != "$(printf 'planted: <name 1>\nPLANTED: <name 1>\nPlanted: <name 1>')" ]; then
    note "FAIL: the scan of this proof's own output does not catch a planted name (exit $prc)"; exit 2
  fi
  # the child's stdout goes to the log as it is; its stderr goes through a pipe that prefixes each line with "2> ". The marker below
  #   must arrive WITH the prefix, so a marker written to stdout (its `>&2` dropped) does not pass as proof that stderr reaches the scan.
  #   The child's own exit is kept in a file, because a pipeline's status is its last stage's.
  { { sh "$0" --scanned 2>&1 1>&3 3>&-; echo "$?" > "$OWN/crc"; } | awk '{ print "2> " $0; fflush() }' 1>&3 3>&-; } 3> "$OWN/log"
  crc=$(cat "$OWN/crc")
  case "$crc" in ''|*[!0-9]*) note "FAIL: this proof's own exit could not be read, so its output is withheld"; exit 2 ;; esac
  show_scanned "$OWN/log" > "$OWN/log.out"; src=$?
  [ "$src" -eq 3 ] && { note "FAIL: this proof's own output could not be scanned, so it is withheld (the proof's exit was $crc)"; exit 2; }
  # the child's first line goes to STDERR, and it must be in what was scanned, tagged as stderr: stderr reaches the scan, never the
  #   log around it, and the line did not reach the scan by way of stdout
  if ! grep -qF "2> own output: the proof's stderr is captured and scanned" "$OWN/log"; then
    note "FAIL: this proof's stderr did not reach the scan of its own output (the proof's exit was $crc)"; exit 2
  fi
  cat "$OWN/log.out"
  if [ "$src" -ne 0 ]; then
    note "FAIL own-output: a listed infrastructure name reached this proof's own output (shown above as <name N>, its index in the gate's list)"
    [ "$crc" -ne 0 ] || crc=1
  else
    note "own output: scanned against the gate's list before printing, no listed name"
  fi
  exit "$crc"
fi
echo "own output: the proof's stderr is captured and scanned" >&2

PRIVATE_PATH=$(read_const "$PATHS_GATE" '_EMPLOYER[0] + "/notes/x.md"') || PRIVATE_PATH=
TRAILER_KEY=$(read_const "$TRAILER_GATE" '_SESSION_KEY') || TRAILER_KEY=
TRAILER_HOST=$(read_const "$TRAILER_GATE" '_HOST.replace(chr(92), "")') || TRAILER_HOST=
[ -n "$PRIVATE_PATH" ] || { note "FAIL: could not read the private-path fixture out of the gate"; exit 2; }
[ -n "$TRAILER_KEY" ]  || { note "FAIL: could not read the trailer key out of the gate"; exit 2; }
[ -n "$TRAILER_HOST" ] || { note "FAIL: could not read the trailer host out of the gate"; exit 2; }
SCAN="$HERE/gate_scan.py"
[ -f "$SCAN" ] || { note "FAIL: no $SCAN"; exit 2; }

# THE FIVE TRAILER SHAPES (census D #2). Each is assembled from the gate's own
# constants, and each must be FORBIDDEN BY THE GATE before an arm may use it: a
# shape the gate lets through would make its RED arm vacuous, not strict.
LOWER_KEY=$(printf '%s' "$TRAILER_KEY" | tr 'A-Z' 'a-z')
SHAPE_1="${TRAILER_KEY}: 0123456789abcdef"
SHAPE_2="see https://${TRAILER_HOST}/code/session_0123456789abcdef"
SHAPE_3="${LOWER_KEY}: 0123456789abcdef"
SHAPE_4="${TRAILER_KEY} : 0123456789abcdef"
SHAPE_5="https://${TRAILER_HOST}/chat/0123456789abcdef"
for i in 1 2 3 4 5; do
  eval "shape=\$SHAPE_$i"
  n=$(MSG="$shape" read_const "$TRAILER_GATE" 'len(scan([("m", __import__("os").environ["MSG"])]))') || n=
  [ "$n" = "1" ] || { note "FAIL: trailer shape $i is not exactly one gate finding (got '${n}') -- its arm would prove nothing"; exit 2; }
done

# THE SUBJECT GATE'S WORDS, read out of it: the longest lane word (a short one
# could hide inside an ordinary word of this prover's own output) and the first
# family word. Each must be exactly one finding in a subject, or its arm is
# vacuous. Neither word is ever spelled in this file.
LANE_WORD=$(read_const "$SUBJECT_GATE" 'sorted(lane_words(), key=len)[-1]') || LANE_WORD=
KIN_WORD=$(read_const "$SUBJECT_GATE" '_KIN[0]') || KIN_WORD=
[ -n "$LANE_WORD" ] || { note "FAIL: could not read a lane word out of the subject gate"; exit 2; }
[ -n "$KIN_WORD" ]  || { note "FAIL: could not read a family word out of the subject gate"; exit 2; }
for w in "$LANE_WORD" "$KIN_WORD"; do
  n=$(MSG="tidy the $w notes" read_const "$SUBJECT_GATE" 'len(subject_scan([("s", __import__("os").environ["MSG"], "subject")]))') || n=
  [ "$n" = "1" ] || { note "FAIL: a subject-gate fixture is not exactly one finding (got '${n}') -- its arm would prove nothing"; exit 2; }
done

# The fixture must actually be forbidden, or every RED arm below is vacuous.
gate_selftest() { # <gate file>: 0 when its self-test passes; else 1, and why
  # Started in $REPO: it reads `git ls-files`, so from any other directory it died there. What it said is printed, because a red whose
  #   reason is thrown away cannot be answered: its FAIL lines, or its last lines when it named none (a crash). A line the gate itself
  #   would refuse is withheld, and all of it is when the gate cannot be loaded to ask: a CI log on a public repository is public.
  _said=$(mktemp) || { note "FAIL: mktemp"; return 1; }
  if (cd "$REPO" && "$PY" "$1" --self-test) > "$_said" 2>&1; then rm -f -- "${_said:?}"; return 0; fi
  note "FAIL: the private-paths gate's own self-test does not pass; nothing here is readable. What it said:"
  "$PY" - "$PATHS_GATE" "$_said" <<'PYEOF'
import sys, types
with open(sys.argv[2], encoding="utf-8", errors="replace") as fh:
    said = [l for l in fh.read().splitlines() if l.strip()]
picked = [l for l in said if "FAIL" in l][:20] or said[-5:]
try:
    mod = types.ModuleType("_gate_under_proof")
    mod.__file__ = sys.argv[1]
    with open(sys.argv[1], encoding="utf-8") as fh:
        exec(compile(fh.read(), sys.argv[1], "exec"), mod.__dict__)
    refused = [bool(mod.scan([("x", l)])) for l in picked]
except BaseException as e:
    print("  | (withheld: the gate cannot be loaded to scan these lines: %s)" % type(e).__name__)
    sys.exit(0)
for l, r in zip(picked, refused):
    print("  | " + ("(a line withheld: it carries a shape this gate refuses)" if r else l[:400]))
if not picked:
    print("  | (it printed nothing)")
PYEOF
  rm -f -- "${_said:?}"
  return 1
}
gate_selftest "$PATHS_GATE" || exit 2

# ---- sandbox ----------------------------------------------------------------
SBX=$(mktemp -d) || { note "FAIL: mktemp -d"; exit 2; }
cleanup() {
  case "${SBX:-}" in
    /*/*) [ -d "$SBX" ] && rm -rf -- "$SBX" ;;
    *) note "refusing to remove '${SBX:-<empty>}'" ;;
  esac
}
trap cleanup EXIT

# ---- the prover's git environment --------------------------------------------
# git hands a hook GIT_* variables: every commit hook gets GIT_INDEX_FILE (an
# absolute path under `git commit -a` and in a linked worktree), and in a linked
# worktree GIT_DIR as well; any caller can export either. `git -C <sandbox>`
# does not override them: every init, config, commit and push below would act
# on THAT repository or index. So every GIT_* variable but the identity ones is
# dropped before the first git call, and the drop is proven on a victim: a
# scratch repository is planted in GIT_DIR and GIT_INDEX_FILE, the drop runs
# again, and the victim must be byte-identical at the verdict. The FIRST drop,
# which guards the victim's own build, is proven the same way: an OUTER
# repository, written by hand (no git call, so no guard of its own), is exported
# in GIT_DIR and GIT_INDEX_FILE before it and must be byte-identical at the
# verdict too (GIT_INDEX_FILE is exported only to shadow the caller's index).
# (This block is the same text in both provers.)
drop_git_env() {
  for _gv in $(env | sed -n 's/^\(GIT_[A-Za-z0-9_]*\)=.*/\1/p'); do
    case "$_gv" in
      GIT_AUTHOR_NAME|GIT_AUTHOR_EMAIL|GIT_AUTHOR_DATE) ;;
      GIT_COMMITTER_NAME|GIT_COMMITTER_EMAIL|GIT_COMMITTER_DATE) ;;
      *) unset "$_gv" ;;
    esac
  done
}
victim_sum() {
  (cd "$VICTIM" && find . -type f | LC_ALL=C sort | while IFS= read -r _vf; do
     printf '%s ' "$_vf"; cksum < "$_vf"; done) | cksum
}
OUTER="$SBX/outer"
mkdir -p "$OUTER/.git/objects" "$OUTER/.git/refs/heads" && printf 'ref: refs/heads/main\n' > "$OUTER/.git/HEAD" \
  || { note "FAIL: the OUTER repository could not be written, so the first drop is unproven"; exit 2; }
outer_sum() {
  (cd "$OUTER" && find . | LC_ALL=C sort | while IFS= read -r _of; do
     printf '%s ' "$_of"; if [ -f "$_of" ]; then cksum < "$_of"; else echo; fi; done) | cksum
}
OUTER_BEFORE=$(outer_sum)
GIT_DIR="$OUTER/.git"; GIT_INDEX_FILE="$OUTER/.git/index"
export GIT_DIR GIT_INDEX_FILE
drop_git_env
VICTIM="$SBX/victim"
# gc.auto / maintenance.auto OFF: a commit otherwise starts `git maintenance run --auto --detach`, whose
# objects/maintenance.lock can outlive the commit and be read by VICTIM_BEFORE (a false victim red, 2026-12-04).
git init -q "$VICTIM" \
  && git -C "$VICTIM" -c user.name=victim -c user.email=victim@example.invalid -c commit.gpgsign=false \
       -c gc.auto=0 -c maintenance.auto=false \
       commit -q --allow-empty -m "the victim's only commit" \
  || { note "FAIL: the victim repository could not be built, so the prover's git environment is unproven"; exit 2; }
VICTIM_BEFORE=$(victim_sum)
GIT_DIR="$VICTIM/.git"; GIT_INDEX_FILE="$VICTIM/.git/index"
export GIT_DIR GIT_INDEX_FILE
drop_git_env

REMOTE="$SBX/remote.git"
W="$SBX/work"
git init -q --bare "$REMOTE"
mkdir -p "$W/.githooks" "$W/scripts"
git init -q "$W"
git -C "$W" symbolic-ref HEAD refs/heads/main
git -C "$W" config user.email prover@example.invalid
git -C "$W" config user.name  "pre-push prover"
git -C "$W" config commit.gpgsign false
git -C "$W" config core.autocrlf false
git -C "$W" config advice.pushUpdateRejected false
git -C "$W" remote add origin "$REMOTE"

# ONLY pre-push is installed. Installing commit-msg too would make the RED arms
# unbuildable: that hook refuses the very trailer this prover must commit.
cp "$HOOK" "$W/.githooks/pre-push"
chmod +x "$W/.githooks/pre-push"
cp "$PATHS_GATE" "$W/scripts/check_private_paths.py"
cp "$TRAILER_GATE" "$W/scripts/check_commit_trailers.py"
cp "$SCAN" "$W/.githooks/gate_scan.py"
cp "$SUBJECT_GATE" "$W/scripts/check_pr_descriptions.py"
cp "$SUBJECT_BASELINE" "$W/scripts/subject_debt_baseline.tsv"
# ARM 4 of the hook (the infrastructure-name ratchet, council 2026-10-07 ruling 3) needs its gate in the
# fixture, or the hook refuses every push as "not in this working tree". No baseline is copied: in the
# fixture every added name is NEW, which is exactly the arm under test.
cp "$INFRA_GATE" "$W/scripts/check_infra_names.py"
# ARM 5 of the hook (the certificates' import rule) runs where its gate is present.
[ -f "$CERT_GATE" ] && cp "$CERT_GATE" "$W/scripts/check_cert_imports.py"
git -C "$W" config core.hooksPath .githooks

commit_file() { # <path> <content> <message>
  printf '%s\n' "$2" > "$W/$1"
  git -C "$W" add -- "$1"
  git -C "$W" commit -q --no-verify -F - <<EOF
$3
EOF
}

OUT="$SBX/out.txt"
run_push() { # <expected-exit> <label> <push args...>
  want=$1; label=$2; shift 2
  git -C "$W" push "$@" > "$OUT" 2>&1
  rc=$?
  if [ "$rc" -eq "$want" ]; then
    printf '  ok   %-22s exit=%s (expected %s)\n' "$label" "$rc" "$want"
    return 0
  fi
  printf '  FAIL %-22s exit=%s expected=%s\n' "$label" "$rc" "$want"
  sed 's/^/         | /' "$OUT"
  fail=$((fail + 1))
  return 1
}

expect_out() { # <label> <fixed string>
  if grep -qF -- "$2" "$OUT"; then
    printf '       +   %s: output carries "%s"\n' "$1" "$2"
  else
    bad "$1: output does NOT carry \"$2\""
    sed 's/^/         | /' "$OUT"
  fi
}

expect_no_out() { # <label> <fixed string> [<what to call it in the receipt: REQUIRED when the string is a listed name>]
  _what=${3:-"\"$2\""}
  if grep -qF -- "$2" "$OUT"; then
    bad "$1: output carries $_what"
    sed 's/^/         | /' "$OUT"
  else
    printf '       +   %s: output does not carry %s\n' "$1" "$_what"
  fi
}

gate_selftest_as() { # <stand-in gate> <expected rc> <label>: gate_selftest, called from / with its output kept
  ( cd / && gate_selftest "$1" ) > "$OUT" 2>&1; rc=$?
  if [ "$rc" -eq "$2" ]; then printf '  ok   %-22s rc=%s (expected %s)\n' "$3" "$rc" "$2"
  else bad "$3: rc=$rc expected=$2"; fi
}

remote_tip() { git -C "$REMOTE" rev-parse --verify --quiet "refs/heads/$1" 2>/dev/null; }

# A RED ARM THAT LEAKED MUST NOT DECIDE THE NEXT ONE. Measured on the unfixed hook
# (2026-09-13): trailer shape 3 landed, so every later push to main was a
# non-fast-forward, and git's OWN rejection (exit 1) scored as a hook refusal.
# Each red arm therefore puts the remote back where it found it.
# the clone fetches after it: a remote taken back under a clone that has not fetched is ARM MIg's case, and is refused (saltbench #560)
restore_remote() { git -C "$REMOTE" update-ref refs/heads/main "$BEFORE_TIP"; git -C "$W" fetch -q origin; }

note "prove_pre_push: every arm states its expected exit BEFORE it runs"
note "  sandbox: $SBX (never the repository under test)"
note ""

# ── ARM 1 ── first push of a new ref whose delta reaches the ROOT commit.
note "ARM 1  clean first push (new ref, root commit in the delta)   expect 0"
commit_file seed.txt "a role-worded line: the helm minuted it in its own brief" "seed: the clean base"
run_push 0 green-first-push origin main
expect_out green-first-push "pre-push OK"
expect_out green-first-push "MESSAGE ARM ONLY"
GOOD=$(git -C "$W" rev-parse HEAD)

# ── ARM 2 ── ordinary push onto an existing ref: a TWO-DOT range, so the gate's
# FILE arm runs. This is the positive control for ARM 5, which needs it.
note "ARM 2  clean push onto an existing ref (two-dot range)        expect 0"
commit_file clean2.txt "docs/QUEUE.md is a public path and stays" "clean: an added line the ruling permits"
run_push 0 green-two-dot origin main
expect_out green-two-dot "pre-push OK"
expect_out green-two-dot "delta against the remote tip"
expect_out green-two-dot "added lines scanned"
GOOD=$(git -C "$W" rev-parse HEAD)

# ── ARM 3 ── a NEW branch off an existing one: the merge-base arm.
note "ARM 3  clean push of a brand-new branch (merge-base arm)      expect 0"
git -C "$W" checkout -q -b feature
commit_file feat.txt "another seat's bank carries the superseded value" "feature: role-wording only"
run_push 0 green-new-branch origin feature
expect_out green-new-branch "merge-base with refs/remotes/origin/"
git -C "$W" checkout -q main

# ── ARM FR ── row 297 (saltbench #534's ARM 3b, kent's F4 on saltbench #533, the class): a TAG NAMED origin/main on a new branch's
#   FIRST commit. default_remote_branch's fallback loop named the bare "origin/main", so the tag outranked refs/remotes/origin/main, the
#   merge-base was that first commit, and the commit, carrying a private path, was never scanned (FR-loop: exit 0 at the old hook, the
#   branch landed). FR-symref, with origin/HEAD set, passed at the old hook too: `symbolic-ref --short` disambiguates against the tag
#   and hands back "remotes/origin/main", so that arm is a REGRESSION PIN for the symref path, not a member of the defect.
for mode in loop symref; do
  note "ARM FR-$mode  a tag named origin/main on a new branch's first commit  expect 1"
  [ "$mode" = symref ] && git -C "$W" symbolic-ref refs/remotes/origin/HEAD refs/remotes/origin/main
  git -C "$W" checkout -q -b "decoy-$mode"
  commit_file "leakfr-$mode.txt" "the record is at $PRIVATE_PATH" "decoy-$mode: the first commit"
  git -C "$W" tag origin/main
  commit_file "cleanfr-$mode.txt" "nothing wrong with this line" "decoy-$mode: a clean second commit"
  run_push 1 "red-decoy-$mode" origin "decoy-$mode"
  expect_out "red-decoy-$mode" "private-record path"
  if [ -z "$(remote_tip "decoy-$mode")" ]; then
    printf '       +   red-decoy-%s: the branch did NOT reach the remote\n' "$mode"
  else
    bad "red-decoy-$mode: THE BRANCH REACHED THE REMOTE"
  fi
  git -C "$W" tag -d origin/main >/dev/null
  git -C "$W" checkout -q main
  git -C "$W" branch -q -D "decoy-$mode"
  [ "$mode" = symref ] && git -C "$W" symbolic-ref --delete refs/remotes/origin/HEAD
done

# ── ARM 3b ── a clean force-push that REWINDS the ref (desk ML finding #6). The old
# remote tip still EXISTS in this clone, so an existence test picks the range
# `<old tip>..<new tip>`, which is EMPTY, and the gate refuses clean content.
# An ancestry test sees the old tip is not an ancestor and falls through.
note "ARM 3b clean force-push that REWINDS main                    expect 0"
commit_file rewind.txt "a line pushed and then rewound away" "clean: a commit the next push rewinds"
run_push 0 green-pre-rewind origin main
git -C "$W" reset -q --hard "$GOOD"
run_push 0 green-rewind -f origin main
expect_out green-rewind "pre-push OK"
if [ "$(remote_tip main)" = "$GOOD" ]; then
  printf '       +   green-rewind: the remote ref rewound to the earlier tip\n'
else
  bad "green-rewind: the remote ref is not at the earlier tip"
fi
# Whatever happened above, the arms below start from the remote at the earlier tip
# (a refused rewind leaves it AHEAD of this clone, and every later push would be
# git's own non-fast-forward rejection, read as the hook's).
git -C "$REMOTE" update-ref refs/heads/main "$GOOD"

# ── ARM 4 ── a private-record path in a COMMIT MESSAGE.
note "ARM 4  private path in a commit MESSAGE                       expect 1"
BEFORE_TIP=$(remote_tip main)
commit_file ok4.txt "nothing wrong with this line" "see $PRIVATE_PATH for the note"
BADSHA=$(git -C "$W" rev-parse HEAD)
run_push 1 red-message-path origin main
expect_out red-message-path "private-record path"
expect_out red-message-path "PUSH REFUSED by .githooks/pre-push"
if [ "$(remote_tip main)" = "$BEFORE_TIP" ]; then
  printf '       +   red-message-path: the remote ref did NOT move\n'
else
  bad "red-message-path: THE REMOTE REF MOVED -- the refusal did not stop the objects"
fi
git -C "$W" reset -q --hard "$GOOD"; restore_remote

# ── ARM 5 ── the same path in a FILE the commit ADDS (the arm a message-only
#             check is structurally blind to).
note "ARM 5  private path in an ADDED FILE LINE                     expect 1"
commit_file leak5.txt "the record is at $PRIVATE_PATH" "docs: a clean message over a dirty line"
run_push 1 red-file-path origin main
expect_out red-file-path "private-record path"
if [ "$(remote_tip main)" = "$BEFORE_TIP" ]; then
  printf '       +   red-file-path: the remote ref did NOT move\n'
else
  bad "red-file-path: THE REMOTE REF MOVED"
fi
git -C "$W" reset -q --hard "$GOOD"; restore_remote

# ── ARM 6 ── the FIVE trailer shapes in a commit message, one push each. v2 of
#             this hook caught shapes 1 and 2 and passed 3, 4 and 5 (census D #2).
#             Committed --no-verify because the commit-msg hook is deliberately
#             not installed in the sandbox.
for i in 1 2 3 4 5; do
  eval "shape=\$SHAPE_$i"
  note "ARM 6.$i trailer shape $i in a commit message                  expect 1"
  printf 'x%s\n' "$i" > "$W/t6.txt"
  git -C "$W" add -- t6.txt
  git -C "$W" commit -q --no-verify -F - <<EOF
docs: a commit whose message carries a forbidden shape

Co-Authored-By: somebody <nobody@example.invalid>
${shape}
EOF
  TRAILER_SHA=$(git -C "$W" rev-parse HEAD | cut -c1-10)
  run_push 1 "red-trailer-shape-$i" origin main
  expect_out "red-trailer-shape-$i" "finding(s) in the commit message(s)"
  expect_out "red-trailer-shape-$i" "$TRAILER_SHA"
  # A CRASHED scanner also exits 1, and the hook reads 1 as a finding: the
  # refusal above cannot tell them apart (desk PX, driven). The trailer gate
  # hands back a LINE NUMBER, never the text, and the scanner prints it.
  expect_no_out "red-trailer-shape-$i" "Traceback"
  expect_out "red-trailer-shape-$i" "at line "
  if [ "$(remote_tip main)" = "$BEFORE_TIP" ]; then
    printf '       +   red-trailer-shape-%s: the remote ref did NOT move\n' "$i"
  else
    bad "red-trailer-shape-$i: THE REMOTE REF MOVED"
  fi
  git -C "$W" reset -q --hard "$GOOD"; restore_remote
done

# ── ARM 7 ── deleting a ref sends no objects and must be allowed.
note "ARM 7  deleting a remote ref (local sha all zeros)            expect 0"
run_push 0 delete-allowed origin --delete feature
expect_out delete-allowed "is being DELETED"

# ── ARM 8 ── THE MUTATION CONTROL. Every RED above is only evidence if the same
#             push SUCCEEDS once the hook is out of the way.
note "ARM 8  mutation control: the refused push, with --no-verify   expect 0"
git -C "$W" checkout -q -b mutation-control "$BADSHA"
run_push 0 mutation-control origin --no-verify mutation-control
if [ -n "$(remote_tip mutation-control)" ]; then
  printf '       +   mutation-control: the SAME commit lands once the hook is bypassed\n'
  printf '           => every refusal above was the hook'"'"'s, not an accident of the fixture\n'
else
  bad "mutation-control: the bypassed push did not land -- the RED arms prove nothing"
fi
git -C "$W" checkout -q main

# ── ARM 9 ── ADD-THEN-REMOVE: a private path added by one commit and removed by
#             the next. The net diff is empty, so `--range` cannot see it; both
#             blobs are pushed. CONTROL FIRST: the --range gate alone must PASS on
#             this range, or the arm is not testing the population it names.
note "ARM 9  private path added, then removed, inside one push      expect 1"
commit_file leak9.txt "the record is at $PRIVATE_PATH" "docs: add a note"
ADDED_SHA=$(git -C "$W" rev-parse HEAD | cut -c1-10)
git -C "$W" rm -q -- leak9.txt
git -C "$W" commit -q --no-verify -m "docs: remove the note"
if ( cd "$W" && "$PY" scripts/check_private_paths.py --range "$GOOD..HEAD" ) >/dev/null 2>&1; then
  printf '       +   add-then-remove: CONTROL -- the --range gate alone passes this range\n'
else
  bad "add-then-remove: the --range gate alone already refuses this range, so the arm tests nothing new"
fi
run_push 1 red-add-then-remove origin main
expect_out red-add-then-remove "INTRODUCED by a commit"
expect_out red-add-then-remove "$ADDED_SHA leak9.txt"
if [ "$(remote_tip main)" = "$BEFORE_TIP" ]; then
  printf '       +   red-add-then-remove: the remote ref did NOT move\n'
else
  bad "red-add-then-remove: THE REMOTE REF MOVED"
fi
git -C "$W" reset -q --hard "$GOOD"; restore_remote

# ── ARM 10 ── the same population for a session URL in a FILE line. CI's trailer
#              gate scans the TIP's tracked files, which this range leaves clean.
note "ARM 10 session URL added to a file, then removed              expect 1"
commit_file leak10.txt "$SHAPE_2" "docs: add a link"
ADDED_SHA=$(git -C "$W" rev-parse HEAD | cut -c1-10)
git -C "$W" rm -q -- leak10.txt
git -C "$W" commit -q --no-verify -m "docs: remove the link"
if ( cd "$W" && "$PY" scripts/check_commit_trailers.py --range "$GOOD..HEAD" ) >/dev/null 2>&1; then
  printf '       +   add-then-remove-url: CONTROL -- the trailer gate alone passes this range\n'
else
  bad "add-then-remove-url: the trailer gate alone already refuses this range, so the arm tests nothing new"
fi
run_push 1 red-add-then-remove-url origin main
expect_out red-add-then-remove-url "$ADDED_SHA leak10.txt"
expect_no_out red-add-then-remove-url "Traceback"
expect_out red-add-then-remove-url "at line "
if [ "$(remote_tip main)" = "$BEFORE_TIP" ]; then
  printf '       +   red-add-then-remove-url: the remote ref did NOT move\n'
else
  bad "red-add-then-remove-url: THE REMOTE REF MOVED"
fi
git -C "$W" reset -q --hard "$GOOD"; restore_remote

# ── ARM 10b ── the infrastructure-name arm (ARM 4 of the hook): an added line carrying a host or
# account name is REFUSED and the refusal names the gate, never the name. The word is READ from the
# gate's own assembled list, so this prover spells nothing the tree ratchet would catch.
note "ARM 10b an added line with an infrastructure name (ARM 4)         expect 1"
INFRA_WORD=$(read_const "$INFRA_GATE" 'FORBIDDEN[1]') || INFRA_WORD=
[ -n "$INFRA_WORD" ] || { note "FAIL: could not read a forbidden word out of the infrastructure-name gate"; exit 2; }
PRE_INFRA=$(git -C "$W" rev-parse HEAD)
commit_file infra.txt "the box $INFRA_WORD ran it" "docs: a clean subject, a doc line"
run_push 1 red-infra-arm origin main
expect_out red-infra-arm "the infrastructure-name gate RED"
if grep -qF -- "$INFRA_WORD" "$OUT"; then bad "red-infra-arm: the refusal LEAKS the name"; fi
git -C "$W" reset -q --hard "$PRE_INFRA"; restore_remote

# ── ARM 11 ── FAIL CLOSED: with gate_scan.py absent the hook cannot read the
#              gates' patterns, and a CLEAN push must be refused, not waved on.
note "ARM 11 the scanner is missing: a clean push is refused        expect 1"
mv "$W/.githooks/gate_scan.py" "$SBX/gate_scan.py.hidden"
commit_file clean11.txt "nothing wrong with this line" "clean: nothing forbidden here"
run_push 1 fail-closed-no-scanner origin main
expect_out fail-closed-no-scanner "gate_scan.py is not in this working tree"
mv "$SBX/gate_scan.py.hidden" "$W/.githooks/gate_scan.py"
git -C "$W" reset -q --hard "$GOOD"; restore_remote

# ── ARMS 12-14 ── the subject gate (desk QA). Each commit touches only a clean
#                 file, and each CONTROL shows the two older arms passing the
#                 same range, so a refusal here is the new arm's and nobody
#                 else's. The word must never appear in the output.
older_arms_pass() { # <range>
  ( cd "$W" && "$PY" "$SCAN" push --trailers-gate scripts/check_commit_trailers.py \
      --paths-gate scripts/check_private_paths.py --infra-gate scripts/check_infra_names.py "$1" ) >/dev/null 2>&1 \
  && ( cd "$W" && "$PY" scripts/check_private_paths.py --range "$1" ) >/dev/null 2>&1
}
subject_arm() { # <arm-no> <label> <message>
  note "ARM $1 $2   expect 1"
  commit_file "s$1.txt" "nothing wrong with this line" "$3"
  SUBJ_SHA=$(git -C "$W" rev-parse HEAD | cut -c1-12)
  if older_arms_pass "$GOOD..HEAD"; then
    printf '       +   subject-arm-%s: CONTROL -- the per-commit scan and the paths gate pass this range\n' "$1"
  else
    bad "subject-arm-$1: an older arm already refuses this range, so the arm tests nothing new"
  fi
  run_push 1 "red-subject-arm-$1" origin main
  expect_out "red-subject-arm-$1" "the subject gate RED"
  expect_out "red-subject-arm-$1" "commit $SUBJ_SHA"
  expect_no_out "red-subject-arm-$1" "Traceback"
  # Never expect_no_out here: its receipt prints the needle, and this output is
  # a public CI log. Neither branch below prints the word or the output.
  if grep -qF -- "$LANE_WORD" "$OUT"; then
    bad "red-subject-arm-$1: the output ECHOES the lane word (output withheld)"
  else
    printf '       +   red-subject-arm-%s: output does not echo the lane word\n' "$1"
  fi
  if [ "$(remote_tip main)" = "$BEFORE_TIP" ]; then
    printf '       +   red-subject-arm-%s: the remote ref did NOT move\n' "$1"
  else
    bad "red-subject-arm-$1: THE REMOTE REF MOVED"
  fi
  git -C "$W" reset -q --hard "$GOOD"; restore_remote
}
subject_arm 12 "a lane name in a SUBJECT only      " "tidy the $LANE_WORD notes

a clean body"
expect_out red-subject-arm-12 "SUBJECT: an employer-lane or private project name"
subject_arm 13 "a family reference in a SUBJECT only" "ratified: the $KIN_WORD agreed

a clean body"
expect_out red-subject-arm-13 "SUBJECT: a family reference"
subject_arm 14 "a lane name in a BODY only         " "docs: a clean subject

see the $LANE_WORD notes"
expect_out red-subject-arm-14 "BODY: an employer-lane or private project name"

# ── ARM 16 ── a refused word in the pushed BRANCH NAME, with clean commits. The
#              family word, never a lane word: the push output prints the name.
note "ARM 16 a family reference in the pushed BRANCH NAME          expect 1"
git -C "$W" checkout -q -b "tidy-$KIN_WORD"
commit_file s16.txt "nothing wrong with this line" "docs: a clean subject"
run_push 1 red-ref-name origin "tidy-$KIN_WORD"
expect_out red-ref-name "the pushed ref name carries a refused word"
expect_out red-ref-name "the ref name: a family reference"
expect_no_out red-ref-name "Traceback"
if [ -z "$(remote_tip "tidy-$KIN_WORD")" ]; then
  printf '       +   red-ref-name: the branch did NOT reach the remote\n'
else
  bad "red-ref-name: THE BRANCH REACHED THE REMOTE"
fi
git -C "$W" checkout -q main
git -C "$W" branch -q -D "tidy-$KIN_WORD"

# ── ARM 15 ── FAIL CLOSED again: with the subject gate absent, a clean push is
#              refused rather than waved through on two of three arms.
note "ARM 15 the subject gate is missing: a clean push is refused   expect 1"
mv "$W/scripts/check_pr_descriptions.py" "$SBX/check_pr_descriptions.py.hidden"
commit_file clean15.txt "nothing wrong with this line" "clean: nothing forbidden here"
run_push 1 fail-closed-no-subject-gate origin main
expect_out fail-closed-no-subject-gate "check_pr_descriptions.py is not in this working tree"
mv "$SBX/check_pr_descriptions.py.hidden" "$W/scripts/check_pr_descriptions.py"
git -C "$W" reset -q --hard "$GOOD"; restore_remote

# ── ARMS 17-21 ── A TAG WHOSE COMMIT ORIGIN ALREADY HAS (the helm's ask, 2026-10-15).
# An annotated tag on a commit that is already public adds no commit, so every
# range arm listed zero commits and the hook refused it. ARM 17 is the arm that was
# RED on the hook as it stood; 18-18c are the tag-OBJECT arms (the message is the
# only new content, so it is the only place a leak can ride); 19 and 20 are the
# arms that keep the exception from widening.
git -C "$REMOTE" update-ref refs/heads/main "$GOOD"
git -C "$W" reset -q --hard "$GOOD"
remote_tag() { git -C "$REMOTE" rev-parse --verify --quiet "refs/tags/$1" 2>/dev/null; }
tag_not_landed() { # <label> <tag>
  if [ -z "$(remote_tag "$2")" ]; then
    printf '       +   %s: the tag did NOT reach the remote\n' "$1"
  else
    bad "$1: THE TAG REACHED THE REMOTE"
  fi
}

note "ARM 17 clean annotated tag on an ALREADY-PUBLIC commit         expect 0"
git -C "$W" tag -a tag-public-ok -m "a submission tag: the tree a paper cites" "$GOOD"
run_push 0 green-public-tag origin refs/tags/tag-public-ok
expect_out green-public-tag "pre-push OK"
expect_out green-public-tag "already an ancestor of"
expect_out green-public-tag "annotated tag object scanned"
if [ -n "$(remote_tag tag-public-ok)" ]; then
  printf '       +   green-public-tag: the tag reached the remote\n'
else
  bad "green-public-tag: the tag did NOT reach the remote"
fi

note "ARM 17b clean LIGHTWEIGHT tag on an already-public commit      expect 0"
git -C "$W" tag tag-public-light "$GOOD"
run_push 0 green-public-light-tag origin refs/tags/tag-public-light
expect_out green-public-light-tag "LIGHTWEIGHT tag"

note "ARM 18  tag MESSAGE carries a session URL                      expect 1"
git -C "$W" tag -a tag-red-url -m "cut for review: $SHAPE_2" "$GOOD"
run_push 1 red-tag-url origin refs/tags/tag-red-url
expect_out red-tag-url "carries a forbidden shape (named above)"
expect_out red-tag-url "PUSH REFUSED by .githooks/pre-push"
tag_not_landed red-tag-url tag-red-url

note "ARM 18b tag MESSAGE carries a private-record path              expect 1"
git -C "$W" tag -a tag-red-path -m "see $PRIVATE_PATH" "$GOOD"
run_push 1 red-tag-path origin refs/tags/tag-red-path
expect_out red-tag-path "carries a forbidden shape (named above)"
tag_not_landed red-tag-path tag-red-path

# Only a repository that HAS an infrastructure-name gate has this arm: a prover that
# skipped it silently would read as covered, so the skip is said.
if [ -n "${INFRA_WORD:-}" ]; then
  note "ARM 18c tag MESSAGE carries an infrastructure name             expect 1"
  git -C "$W" tag -a tag-red-infra -m "built on $INFRA_WORD" "$GOOD"
  run_push 1 red-tag-infra origin refs/tags/tag-red-infra
  expect_out red-tag-infra "carries a forbidden shape (named above)"
  if grep -qF -- "$INFRA_WORD" "$OUT"; then bad "red-tag-infra: the refusal LEAKS the name"; fi
  tag_not_landed red-tag-infra tag-red-infra
else
  note "ARM 18c SKIPPED: this repository has no infrastructure-name gate (not covered)"
fi

note "ARM 18d the tag NAME carries a refused word                    expect 1"
git -C "$W" tag -a "tidy-$KIN_WORD" -m "a clean message" "$GOOD"
run_push 1 red-tag-name origin "refs/tags/tidy-$KIN_WORD"
expect_out red-tag-name "the pushed tag name carries a refused word"
tag_not_landed red-tag-name "tidy-$KIN_WORD"

# ARM 19 -- the exception must not widen: a tag on an UNPUSHED commit still scans
# that commit. The commit's file line carries the private path; the tag message is clean.
note "ARM 19  tag on an UNPUSHED commit with a dirty line           expect 1"
commit_file leak19.txt "the record is at $PRIVATE_PATH" "docs: a clean message over a dirty line"
git -C "$W" tag -a tag-unpushed-red -m "a clean message" HEAD
run_push 1 red-tag-unpushed origin refs/tags/tag-unpushed-red
expect_out red-tag-unpushed "private-record path"
tag_not_landed red-tag-unpushed tag-unpushed-red
git -C "$W" reset -q --hard "$GOOD"

note "ARM 19b the same shape, CLEAN: still scanned, still passes    expect 0"
commit_file clean19.txt "nothing wrong with this line" "clean: a commit the tag adds"
git -C "$W" tag -a tag-unpushed-ok -m "a clean message" HEAD
run_push 0 green-tag-unpushed origin refs/tags/tag-unpushed-ok
expect_out green-tag-unpushed "commit(s) scanned"
expect_no_out green-tag-unpushed "already an ancestor of"
git -C "$W" reset -q --hard "$GOOD"; restore_remote

# ARM 22 -- THE TAGGER HEADER IS MEASURED BY WHAT IT ADDS (found at the first real
# push, 2026-10-15): the owner's identity is the author and committer of every public
# commit, so a listed word in it tripped the infra-name scan of the tag object and
# the arm refused EVERY tag he makes. ARM 17's fixture carried no listed word and so
# never drove the property the gate keys on. Here the identity IS a listed word.
if [ -n "${INFRA_WORD:-}" ]; then
  note "ARM 22  tagger carries a listed word the tagged commit ALSO carries   expect 0"
  printf '%s\n' "a line by the named identity" > "$W/ident22.txt"
  git -C "$W" add -- ident22.txt
  GIT_AUTHOR_NAME="$INFRA_WORD" GIT_AUTHOR_EMAIL="id@example.invalid" \
  GIT_COMMITTER_NAME="$INFRA_WORD" GIT_COMMITTER_EMAIL="id@example.invalid" \
    git -C "$W" commit -q --no-verify -m "docs: a clean subject by a named identity"
  IDC=$(git -C "$W" rev-parse HEAD)
  git -C "$W" push -q --no-verify origin main 2>/dev/null
  GIT_COMMITTER_NAME="$INFRA_WORD" GIT_COMMITTER_EMAIL="id@example.invalid" \
    git -C "$W" tag -a tag-ident-ok -m "a clean message" "$IDC"
  run_push 0 green-tag-same-identity origin refs/tags/tag-ident-ok
  expect_out green-tag-same-identity "NOT scanned (already public)"
  expect_no_out green-tag-same-identity "$INFRA_WORD" "the listed name (name 1)"

  note "ARM 22b tagger carries a listed word the tagged commit does NOT   expect 1"
  GIT_COMMITTER_NAME="$INFRA_WORD" GIT_COMMITTER_EMAIL="id@example.invalid" \
    git -C "$W" tag -a tag-ident-red -m "a clean message" "$GOOD"
  run_push 1 red-tag-other-identity origin refs/tags/tag-ident-red
  expect_out red-tag-other-identity "an infrastructure name"
  if grep -qF -- "$INFRA_WORD" "$OUT"; then bad "red-tag-other-identity: the refusal LEAKS the name"; fi
  tag_not_landed red-tag-other-identity tag-ident-red
  git -C "$W" reset -q --hard "$GOOD"; restore_remote
else
  note "ARM 22/22b SKIPPED: this repository has no infrastructure-name gate (not covered)"
fi

# ARM 20 -- an EMPTY branch range is UNCHANGED by the tag branch. Measured on the
# hook as it stood (origin/master 553252d): remote tip == local tip does NOT refuse,
# it exits 0 and prints "adds NO commit that origin does not already have; nothing
# to scan" -- the receipt that says nothing was read. This arm pins that behaviour
# so the tag branch cannot silently turn it into a different verdict. git sends no
# ref line for an up-to-date ref, so the hook is driven directly with the line
# git would send.
# The two verdicts are the two hook generations that exist across the public repos
# (measured 2026-10-15): the generation that carries the ancestry guard on the remote
# tip (desk ML finding #6, ARM 3b) prints the receipt and exits 0; the older one
# refuses "scanned ZERO commits". Which one this repository's hook is, is read from
# the hook; the tag branch must leave EITHER unchanged.
if grep -qF 'merge-base --is-ancestor "$remote_sha"' "$HOOK"; then
  note "ARM 20  empty BRANCH range (tip == tip): receipt, unchanged   expect 0"
  want20=0
else
  note "ARM 20  empty BRANCH range (tip == tip): refused, unchanged   expect 1"
  want20=1
fi
printf 'refs/heads/main %s refs/heads/main %s\n' "$GOOD" "$GOOD" > "$SBX/ref-line.txt"
( cd "$W" && sh .githooks/pre-push origin "$REMOTE" < "$SBX/ref-line.txt" ) > "$OUT" 2>&1
rc=$?
if [ "$rc" -eq "$want20" ]; then
  printf '  ok   %-22s exit=%s (expected %s)\n' empty-branch-range-unchanged "$rc" "$want20"
else
  printf '  FAIL %-22s exit=%s expected=%s\n' empty-branch-range-unchanged "$rc" "$want20"
  sed 's/^/         | /' "$OUT"
  fail=$((fail + 1))
fi
if [ "$want20" -eq 0 ]; then
  expect_out empty-branch-range-unchanged "adds NO commit that origin does not already have; nothing to scan"
else
  expect_out empty-branch-range-unchanged "scanned ZERO commits"
fi
expect_no_out empty-branch-range-unchanged "already an ancestor of"

# ARM 21 -- MUTATION CONTROL for the tag arms: the refused tag lands with --no-verify,
# so ARM 18's refusal is the hook's and not git's.
note "ARM 21  mutation control: the refused tag, --no-verify        expect 0"
run_push 0 mutation-tag --no-verify origin refs/tags/tag-red-url
if [ -n "$(remote_tag tag-red-url)" ]; then
  printf '       +   mutation-tag: the tag landed once the hook was bypassed\n'
else
  bad "mutation-tag: the bypassed push did not land the tag"
fi

# ARM 23 -- the certificates' import rule (hook ARM 5, C1 · A2e): a file under
# SaltC1/Cert54/ that imports the Salt library is REFUSED, the remote unmoved; the
# same file importing Mathlib passes, so the refusal is the import's and not the path's.
git -C "$REMOTE" update-ref refs/heads/main "$GOOD"
git -C "$W" reset -q --hard "$GOOD"
if [ -f "$CERT_GATE" ]; then
  BEFORE_TIP=$(remote_tip main)
  mkdir -p "$W/SaltC1/Cert54"
  note "ARM 23  a Salt import under SaltC1/Cert54/                  expect 1"
  commit_file SaltC1/Cert54/Planted.lean "import Salt.MaynardK.Cert105" "cert: a planted import"
  run_push 1 red-cert-import origin main
  expect_out red-cert-import "refused import"
  expect_out red-cert-import "the certificates' import gate RED"
  if [ "$(remote_tip main)" = "$BEFORE_TIP" ]; then
    printf '       +   red-cert-import: the remote ref did NOT move\n'
  else
    bad "red-cert-import: THE REMOTE REF MOVED"
  fi
  git -C "$W" reset -q --hard "$GOOD"; restore_remote
  note "ARM 23b the same file importing Mathlib                    expect 0"
  mkdir -p "$W/SaltC1/Cert54"
  commit_file SaltC1/Cert54/Planted.lean "import Mathlib.Data.Int.Basic" "cert: a clean import"
  run_push 0 green-cert-import origin main
  expect_out green-cert-import "check_cert_imports OK"
  expect_out green-cert-import "cert-imports --rev"
  git -C "$W" reset -q --hard "$GOOD"; restore_remote
else
  note "ARM 23/23b SKIPPED: this repository has no certificates' import gate (not covered)"
fi


# ── ARM MI ── row 297 (saltbench #535's ARM 23, row 298 there: the pre-push twin of Scrub's row 280): a push that MERGES the default
#   branch into an older branch. The first arm scanned remote..local, which then holds the mainline's own commits; a line the mainline
#   carries as accepted residue (here a private path that reached main past this hook, as residue predating a gate does) refused a
#   clean branch push. What the push adds is what the branch adds over the default branch. MIb is its control: the next ordinary push
#   keeps the remote tip.
note "ARM MI  an old branch merges main in; main holds residue        expect 0"
git -C "$W" checkout -q main
git -C "$W" checkout -q -b oldmi
commit_file featmi.txt "nothing wrong with this line" "oldmi: the branch's first commit"
run_push 0 green-mi-first origin oldmi
git -C "$W" checkout -q main
commit_file residuemi.txt "the record is at $PRIVATE_PATH" "main: a line the mainline carries as residue"
git -C "$W" push -q --no-verify origin main 2>/dev/null || bad "ARM MI fixture: main's residue commit did not reach the remote"
git -C "$W" fetch -q origin
git -C "$W" checkout -q oldmi
git -C "$W" merge -q --no-edit main
run_push 0 green-mi-merge-in origin oldmi
expect_out green-mi-merge-in "pre-push OK"
expect_out green-mi-merge-in "brought"
# the same merge-in read through refs/remotes/origin/HEAD: the default branch's FULL name is what the receipt gives
git -C "$W" symbolic-ref refs/remotes/origin/HEAD refs/remotes/origin/main
git -C "$W" push -q --no-verify origin +oldmi~1:refs/heads/oldmi 2>/dev/null || bad "ARM MI fixture: oldmi did not go back one commit"
run_push 0 green-mi-symref origin oldmi
expect_out green-mi-symref "brought refs/remotes/origin/main in"
git -C "$W" symbolic-ref --delete refs/remotes/origin/HEAD
note "ARM MIb the next ordinary push on that branch (control)        expect 0"
commit_file featmib.txt "another clean line" "oldmi: one more commit"
run_push 0 green-mib-next origin oldmi
expect_out green-mib-next "delta against the remote tip"
git -C "$W" checkout -q main
# ARM MIc -- a branch FAST-FORWARDED along main: its new tip IS on main, so every commit it gains is public already and nothing is scanned.
#   (The remote tip stayed the range before; MIe is the case that made that wrong.)
note "ARM MIc a branch fast-forwarded along main                    expect 0"
commit_file mainmic1.txt "a clean mainline line" "main: clean 1"
run_push 0 green-mic-main1 origin main
git -C "$W" branch ffmi main
run_push 0 green-mic-new origin ffmi
git -C "$W" branch ffmie main
run_push 0 green-mie-new origin ffmie
commit_file mainmic2.txt "another clean mainline line" "main: clean 2"
run_push 0 green-mic-main2 origin main
git -C "$W" fetch -q origin
git -C "$W" branch -f ffmi main
run_push 0 green-mic-ff origin ffmi
expect_out green-mic-ff "adds NO commit that origin does not already have"
# ARM MIe -- the same fast-forward over a mainline commit that carries residue (a first reader of x86lean #290): remote..local held that commit and
#   refused a push that publishes nothing, while a NEW branch at the same commit passed.
note "ARM MIe a branch fast-forwarded over main's residue            expect 0"
commit_file residuemie.txt "the record is at $PRIVATE_PATH" "main: more residue"
git -C "$W" push -q --no-verify origin main 2>/dev/null || bad "ARM MIe fixture: main's residue commit did not reach the remote"
git -C "$W" fetch -q origin
git -C "$W" branch -f ffmie main
run_push 0 green-mie-ff origin ffmie
expect_out green-mie-ff "adds NO commit that origin does not already have"
[ "$(remote_tip ffmie)" = "$(git -C "$W" rev-parse main)" ] && printf '       +   green-mie-ff: the remote ref moved to main\n' || bad "green-mie-ff: the remote ref did not move"
# ARM MIf -- the same fast-forward with ONE commit of the branch's own on top, which leaks: read, and refused.
note "ARM MIf fast-forwarded over residue, then a leak of its own    expect 1"
git -C "$W" checkout -q ffmie
commit_file mainmif.txt "a clean line of the branch's own" "ffmie: clean"
commit_file leakmif.txt "the record is at $PRIVATE_PATH" "ffmie: a leak of its own"
TIPMIF=$(remote_tip ffmie)
run_push 1 red-mif-own-leak origin ffmie
expect_out red-mif-own-leak "leakmif.txt"
[ "$(remote_tip ffmie)" = "$TIPMIF" ] && printf '       +   red-mif-own-leak: the remote ref did not move\n' || bad "red-mif-own-leak: THE REMOTE REF MOVED"
git -C "$W" checkout -q main
# ARM MIg -- the remote's DEFAULT branch was taken back past a leaking commit (a purge) and this clone has not fetched since: its
#   refs/remotes/origin/main still holds the commit. A push of main would publish it again. It was read until saltbench #560; now origin is asked first.
note "ARM MIg the remote's main was rewound; a stale clone pushes it  expect 1"
MAINMIG=$(git -C "$W" rev-parse main)
git --git-dir="$REMOTE" update-ref refs/heads/main "$(git -C "$W" rev-parse main~1)"
[ "$(git -C "$W" rev-parse refs/remotes/origin/main)" = "$MAINMIG" ] || bad "ARM MIg fixture: the tracking ref is not stale"
run_push 1 red-mig-rewound origin main
expect_out red-mig-rewound "is not what this clone last fetched"
# ARM MIo -- the same stale clone fast-forwards ANOTHER branch onto the removed commit (a first reader of x86lean #290): "public already" was this
#   clone's stale copy speaking. Refused as MIg is.
note "ARM MIo the same clone fast-forwards another branch onto it      expect 1"
TIPMIO=$(remote_tip ffmi)
run_push 1 red-mio-stale-ff origin main:refs/heads/ffmi
expect_out red-mio-stale-ff "is not what this clone last fetched"
[ "$(remote_tip ffmi)" = "$TIPMIO" ] || bad "red-mio-stale-ff: THE PURGED COMMIT IS BACK ON THE REMOTE"
# ARM MIy -- the plainest way in, no force and no other branch (a first reader of x86lean #290, on the port of saltbench #553): the remote's main was only taken
#   back, so a clean commit on this clone's main is a fast-forward of it, and the merge-in reading (ARM MI) took the removed commit for the mainline's own.
note "ARM MIy the same clone pushes main with one clean commit on it    expect 1"
commit_file cleanmiy.txt "nothing wrong with this line" "main: a clean commit over the purged one"
run_push 1 red-miy-plain-push origin main
expect_out red-miy-plain-push "is not what this clone last fetched"
[ "$(remote_tip main)" = "$(git -C "$W" rev-parse main~2)" ] || bad "red-miy-plain-push: THE PURGED COMMIT IS BACK ON THE REMOTE"
git -C "$W" reset -q --hard main~1
git --git-dir="$REMOTE" update-ref refs/heads/main "$MAINMIG"
# ARM MIj to MIn (a first reader of saltbench #553). A purge does not take the branch back, it REWRITES it: the remote's tip is then no ancestor of this
#   clone's main, and the push went the other way through the hook, where a stale refs/remotes/origin/main made the leak read as public (MIj).
#   What such a push would bring back cannot be read before a fetch, so it is refused. After one it is read (MIk), and a clean forced push
#   from a clone that has fetched is let through (MIl). A default branch that is GONE from the remote is the same case (MIm). Any other branch is
#   judged against the default branch, whatever its own remote tip is (MIn).
note "ARM MIj the remote's main was REWRITTEN; a stale clone forces it   expect 1"
NEWMIJ=$(git --git-dir="$REMOTE" -c user.name=t -c user.email=t@example.invalid commit-tree "main~1^{tree}" -p main~1 -m "main: the residue commit rewritten") || NEWMIJ=
[ -n "$NEWMIJ" ] && git --git-dir="$REMOTE" update-ref refs/heads/main "$NEWMIJ" || bad "ARM MIj fixture: the remote's main was not rewritten"
if git -C "$W" cat-file -e "$NEWMIJ" 2>/dev/null || [ "$(git -C "$W" rev-parse refs/remotes/origin/main)" != "$MAINMIG" ]; then bad "ARM MIj fixture: the clone is not stale"; fi
run_push 1 red-mij-rewritten -f origin main
expect_out red-mij-rewritten "is not what this clone last fetched"
[ "$(remote_tip main)" = "$NEWMIJ" ] && printf '       +   red-mij-rewritten: the remote ref did not move\n' || bad "red-mij-rewritten: THE PURGED COMMIT IS BACK ON THE REMOTE"
# ARM MIp to MIt (saltbench #560; a first reader of saltbench #553 named MIr and MIs, its own LIMIT MIp and MIq): the same stale clone, by every other way in.
#   Each case had its own exit through the hook, and each exit trusted this clone's copy of origin's refs. A deletion publishes nothing (MIt).
note "ARM MIp the purged commit as a NEW branch                         expect 1"
run_push 1 red-mip-new-branch origin main:refs/heads/newmip
expect_out red-mip-new-branch "is not what this clone last fetched"
[ -z "$(remote_tip newmip)" ] || bad "red-mip-new-branch: THE PURGED COMMIT IS BACK ON THE REMOTE"
note "ARM MIq the purged commit under a tag, light and annotated        expect 1"
git -C "$W" tag lightmiq main; git -C "$W" tag -a -m "a clean note" notemiq main
for t in lightmiq notemiq; do
  run_push 1 "red-miq-$t" origin "refs/tags/$t"
  expect_out "red-miq-$t" "is not what this clone last fetched"
  git -C "$REMOTE" rev-parse --verify --quiet "refs/tags/$t" >/dev/null && bad "red-miq-$t: THE PURGED COMMIT IS BACK ON THE REMOTE"
  git -C "$W" tag -d "$t" >/dev/null
done
note "ARM MIr an old branch moved over it, one clean commit on top      expect 1"
git --git-dir="$REMOTE" update-ref refs/heads/oldmir main~1
git -C "$W" checkout -q -b topmir main
commit_file topmir.txt "nothing wrong with this line" "topmir: a clean commit over the purged one"
run_push 1 red-mir-on-top origin topmir:refs/heads/oldmir
expect_out red-mir-on-top "is not what this clone last fetched"
[ "$(remote_tip oldmir)" = "$(git -C "$W" rev-parse main~1)" ] || bad "red-mir-on-top: THE PURGED COMMIT IS BACK ON THE REMOTE"
git -C "$W" checkout -q main
note "ARM MIs main forced to origin BY ITS URL                          expect 1"
run_push 1 red-mis-by-url -f "$REMOTE" main
expect_out red-mis-by-url "is not what this clone last fetched"
[ "$(remote_tip main)" = "$NEWMIJ" ] || bad "red-mis-by-url: THE PURGED COMMIT IS BACK ON THE REMOTE"
note "ARM MIt a DELETION from the same clone (control)                  expect 0"
run_push 0 green-mit-delete origin :refs/heads/oldmir
[ -z "$(remote_tip oldmir)" ] || bad "green-mit-delete: the branch is still there"
note "ARM MIk the same push after a fetch: it is read                   expect 1"
git -C "$W" fetch -q origin
run_push 1 red-mik-fetched -f origin main
expect_out red-mik-fetched "residuemie.txt"
note "ARM MIl a forced rewind of main from a clone that has fetched     expect 0"
run_push 0 green-mil-rewind -f origin "$NEWMIJ~1:refs/heads/main"
[ "$(remote_tip main)" = "$(git -C "$W" rev-parse "$NEWMIJ~1")" ] || bad "green-mil-rewind: the remote ref did not move"
git --git-dir="$REMOTE" update-ref refs/heads/main "$MAINMIG"
git -C "$W" fetch -q origin
note "ARM MIm main is GONE from the remote; a stale clone pushes it     expect 1"
git --git-dir="$REMOTE" update-ref -d refs/heads/main
[ "$(git -C "$W" rev-parse refs/remotes/origin/main)" = "$MAINMIG" ] || bad "ARM MIm fixture: the clone is not stale"
run_push 1 red-mim-gone origin main
expect_out red-mim-gone "is not what this clone last fetched"
[ -z "$(remote_tip main)" ] || bad "red-mim-gone: THE BRANCH IS BACK ON THE REMOTE"
git --git-dir="$REMOTE" update-ref refs/heads/main "$MAINMIG"
note "ARM MIn another branch, amended and forced (control)              expect 0"
git -C "$W" checkout -q -b amendmi main
commit_file featmin.txt "nothing wrong with this line" "amendmi: first wording"
git -C "$W" push -q --no-verify origin amendmi 2>/dev/null || bad "ARM MIn fixture: amendmi did not reach the remote"
git -C "$W" commit -q --no-verify --amend -m "amendmi: second wording"
run_push 0 green-min-amended -f origin amendmi
expect_out green-min-amended "1 commit(s) scanned"
git -C "$W" checkout -q main
# ARM MIu -- somebody else pushed to main since this clone fetched: MOVED ON, not rewritten. A clean push goes through, and the look at origin leaves
#   no trace: refs/remotes/origin/main stays (a --force-with-lease means what it meant) and FETCH_HEAD is not written.
note "ARM MIu main moved on at origin, this clone has not fetched        expect 0"
ONMIU=$(git --git-dir="$REMOTE" -c user.name=t -c user.email=t@example.invalid commit-tree "main^{tree}" -p main -m "main: somebody else's commit") || ONMIU=
[ -n "$ONMIU" ] && git --git-dir="$REMOTE" update-ref refs/heads/main "$ONMIU" || bad "ARM MIu fixture: main did not move on"
git -C "$W" cat-file -e "$ONMIU" 2>/dev/null && bad "ARM MIu fixture: the clone has the new commit already"
git -C "$W" checkout -q -b onmiu main
commit_file onmiu.txt "nothing wrong with this line" "onmiu: a clean commit"
FHMIU=$(git -C "$W" rev-parse --git-path FETCH_HEAD); FHMIU=$(cd "$W" && cksum "$FHMIU" 2>&1)
run_push 0 green-miu-moved-on origin onmiu
expect_out green-miu-moved-on "1 commit(s) scanned"
[ "$(git -C "$W" rev-parse refs/remotes/origin/main)" = "$MAINMIG" ] || bad "green-miu-moved-on: the hook MOVED refs/remotes/origin/main"
[ "$(cd "$W" && cksum "$(git rev-parse --git-path FETCH_HEAD)" 2>&1)" = "$FHMIU" ] || bad "green-miu-moved-on: the hook wrote FETCH_HEAD"
git -C "$W" checkout -q main
git --git-dir="$REMOTE" update-ref refs/heads/main "$MAINMIG"
# ARM MIv, MIw -- a leak was removed from ANOTHER branch of origin, and this clone still has the old copy of it: under a tag (MIv), and on a line of
#   history that never met main (MIw), "a branch of origin has it" was that copy speaking.
# MIvc is their control: a commit that ANOTHER branch of origin does have now is public, also when origin has a tip this clone has never seen.
note "ARM MIvc a tag on a commit that another branch of origin has (control) expect 0"
git --git-dir="$REMOTE" update-ref refs/heads/theirsmiv "$ONMIU"; git -C "$W" tag lightmivc onmiu
git --git-dir="$REMOTE" update-ref refs/heads/theirsmiv "$(git --git-dir="$REMOTE" -c user.name=t -c user.email=t@example.invalid commit-tree "main^{tree}" -p "$ONMIU" -m "theirsmiv: never fetched here")"
git -C "$W" cat-file -e "$(remote_tip theirsmiv)" 2>/dev/null && bad "ARM MIvc fixture: the clone has that commit"
run_push 0 green-mivc-tag origin refs/tags/lightmivc
expect_out green-mivc-tag "is already on a branch of origin (public)"
note "ARM MIv a commit removed from another branch, under a tag          expect 1"
git -C "$W" checkout -q -b gonemiv main
commit_file leakmiv.txt "the record is at $PRIVATE_PATH" "gonemiv: a leak"
git -C "$W" push -q --no-verify origin gonemiv 2>/dev/null || bad "ARM MIv fixture: gonemiv did not reach the remote"
git --git-dir="$REMOTE" update-ref refs/heads/gonemiv main
[ "$(git -C "$W" rev-parse refs/remotes/origin/gonemiv)" = "$(git -C "$W" rev-parse gonemiv)" ] || bad "ARM MIv fixture: the tracking ref is not stale"
git -C "$W" tag lightmiv gonemiv
run_push 1 red-miv-other-branch origin refs/tags/lightmiv
expect_out red-miv-other-branch "leakmiv.txt"
note "ARM MIw the same on a history that never met main                  expect 1"
git -C "$W" checkout -q --orphan orphmiw; git -C "$W" commit -q --no-verify -m "orphmiw: a root"
commit_file leakmiw.txt "the record is at $PRIVATE_PATH" "orphmiw: a leak"
git -C "$W" push -q --no-verify origin orphmiw 2>/dev/null || bad "ARM MIw fixture: orphmiw did not reach the remote"
git --git-dir="$REMOTE" update-ref refs/heads/orphmiw "$(git -C "$W" rev-parse orphmiw~1)"
run_push 1 red-miw-orphan origin orphmiw:refs/heads/orphmiw-again
expect_out red-miw-orphan "leakmiw.txt"
git -C "$W" checkout -q main
# ARM MIx -- origin cannot be asked. A push to ANOTHER remote goes on by this clone's copy, and its receipt says so.
note "ARM MIx origin is out of reach, the push goes elsewhere (control)  expect 0"
git init -q --bare "$SBX/secondmix.git"; git -C "$W" remote set-url origin "$SBX/nowheremix.git"
run_push 0 green-mix-elsewhere "$SBX/secondmix.git" main
expect_out green-mix-elsewhere "origin could not be asked"
run_push 0 green-mix-tag "$SBX/secondmix.git" refs/tags/lightmivc
expect_out green-mix-tag "is already on a branch of origin (public)"
#   The push to origin itself is refused then. git asks the remote before it runs the hook, so the hook is driven directly here.
printf 'refs/heads/main %s refs/heads/main %s\n' "$(git -C "$W" rev-parse main)" "$(git -C "$W" rev-parse main~1)" > "$SBX/ref-line.txt"
( cd "$W" && sh .githooks/pre-push origin "$SBX/nowheremix.git" < "$SBX/ref-line.txt" ) > "$OUT" 2>&1; rc=$?
[ "$rc" = 1 ] && printf '  ok   %-22s exit=1 (expected 1)\n' red-mix-origin || bad "red-mix-origin: exit=$rc expected=1"
expect_out red-mix-origin "origin could not be asked"
git -C "$W" remote set-url origin "$REMOTE"
# ARM MIh -- the fast-forward of a branch whose NAME carries a refused word: nothing is scanned, and the name is still asked.
note "ARM MIh a fast-forward under a refused branch name            expect 1"
git -C "$W" push -q --no-verify origin "main~2:refs/heads/ff-$KIN_WORD" 2>/dev/null || bad "ARM MIh fixture: the branch did not reach the remote"
TIPMIH=$(remote_tip "ff-$KIN_WORD")
run_push 1 red-mih-refname origin "main:refs/heads/ff-$KIN_WORD"
expect_out red-mih-refname "the pushed ref name carries a refused word"
[ "$(remote_tip "ff-$KIN_WORD")" = "$TIPMIH" ] || bad "red-mih-refname: THE REMOTE REF MOVED"
git --git-dir="$REMOTE" update-ref -d "refs/heads/ff-$KIN_WORD"
git -C "$W" fetch -q --prune origin
# ARM MId -- a TAG NAMED origin/main on the push's first new commit, which carries a private path: the merge-in test reads the
#   default branch by its full name (default_remote_branch), so the tag cannot make the range start after the leak.
note "ARM MId a tag named origin/main on a pushed commit that leaks  expect 1"
git -C "$W" checkout -q ffmi
commit_file leakmid.txt "the record is at $PRIVATE_PATH" "ffmi: the first new commit"
git -C "$W" tag origin/main
commit_file cleanmid.txt "nothing wrong with this line" "ffmi: a clean second commit"
TIPMID=$(remote_tip ffmi)
run_push 1 red-mid-decoy origin ffmi
expect_out red-mid-decoy "private-record path"
[ "$(remote_tip ffmi)" = "$TIPMID" ] && printf '       +   red-mid-decoy: the remote ref did not move\n' || bad "red-mid-decoy: THE REMOTE REF MOVED"
git -C "$W" tag -d origin/main >/dev/null
git -C "$W" checkout -q main

# ── ARM MM ── row 297 (kent's LOW on saltbench #534): the fallback loop's SECOND name, refs/remotes/origin/master, which no arm drove
#   (dropping it left every arm green). A remote whose default branch is master: the clone has no origin/HEAD and no
#   refs/remotes/origin/main, so default_remote_branch must reach refs/remotes/origin/master. Without it a new branch takes the
#   parent-of-oldest arm (MM-new's log line) and a merge-in push scans the mainline's residue (MM-merge-in refused).
#   ⛔ git 2.48's fetch CREATES refs/remotes/origin/HEAD once the remote's HEAD resolves (remote.<name>.followRemoteHEAD, default
#   "create"; this sandbox's bare remote's HEAD is master), and the hook then takes master by its symref arm and never reaches the loop:
#   the first build of this arm passed with master dropped from the loop (measured). So origin/HEAD is removed after every fetch
#   here and its absence asserted before each push, then put back as it was.
mm_nohead() {
  git -C "$W" symbolic-ref --delete refs/remotes/origin/HEAD 2>/dev/null
  git -C "$W" symbolic-ref -q refs/remotes/origin/HEAD >/dev/null 2>&1 && bad "ARM MM fixture: origin/HEAD is still set, so the loop is not reached"
  return 0
}
note "ARM MIi  origin/HEAD names a branch that is gone: main is found  expect 0"
git -C "$W" symbolic-ref refs/remotes/origin/HEAD refs/remotes/origin/gone
git -C "$W" checkout -q -b danglemi main
commit_file featmii.txt "nothing wrong with this line" "danglemi: the branch's first commit"
run_push 0 green-mii-dangling origin danglemi
expect_out green-mii-dangling "merge-base with refs/remotes/origin/main"
git -C "$W" symbolic-ref --delete refs/remotes/origin/HEAD
git -C "$W" checkout -q main

note "ARM MM  a master-default remote: a new branch, then a merge-in  expect 0"
SAVEDHEADMM=$(git -C "$W" symbolic-ref -q refs/remotes/origin/HEAD 2>/dev/null) || SAVEDHEADMM=
SAVEDMM=$(git -C "$W" rev-parse refs/remotes/origin/main)
git -C "$W" push -q --no-verify origin main:master 2>/dev/null || bad "ARM MM fixture: master did not reach the remote"
git -C "$W" fetch -q origin master:refs/remotes/origin/master
git -C "$W" update-ref -d refs/remotes/origin/main
git -C "$W" checkout -q -b oldmm refs/remotes/origin/master
commit_file featmm.txt "nothing wrong with this line" "oldmm: the branch's first commit"
mm_nohead
run_push 0 green-mm-new origin oldmm
expect_out green-mm-new "merge-base with refs/remotes/origin/master"
git -C "$W" checkout -q -b mastermm refs/remotes/origin/master
commit_file residuemm.txt "the record is at $PRIVATE_PATH" "master: a line the mainline carries as residue"
git -C "$W" push -q --no-verify origin mastermm:master 2>/dev/null || bad "ARM MM fixture: master's residue commit did not reach the remote"
git -C "$W" fetch -q origin master:refs/remotes/origin/master
git -C "$W" checkout -q oldmm
git -C "$W" merge -q --no-edit refs/remotes/origin/master
mm_nohead
run_push 0 green-mm-merge-in origin oldmm
expect_out green-mm-merge-in "brought refs/remotes/origin/master in"
git -C "$W" checkout -q main
git -C "$W" branch -q -D oldmm mastermm
git -C "$W" push -q --no-verify origin :master :oldmm 2>/dev/null
git -C "$W" update-ref -d refs/remotes/origin/master
git -C "$W" update-ref refs/remotes/origin/main "$SAVEDMM"
mm_nohead
[ -n "$SAVEDHEADMM" ] && git -C "$W" symbolic-ref refs/remotes/origin/HEAD "$SAVEDHEADMM"
[ -z "$(git -C "$W" for-each-ref refs/remotes/origin/master)" ] && [ "$(git -C "$W" rev-parse refs/remotes/origin/main)" = "$SAVEDMM" ] \
  || bad "ARM MM: the sandbox was not restored (refs/remotes/origin/main back, master gone)"

# ── ARM 25 ── saltbench #541: THE TAG OBJECT IS READ ON EVERY TAG PUSH. The scan ran only for a NEW tag whose commit was already public.
#   A tag moved along main was refused for scanning zero commits (25, kent's LOW), and a new tag on an unpushed commit had its commits
#   read and its own message not: a private path in that message was pushed with an OK (25c). 19b is 25c's clean control.
note "ARM 25  an annotated tag moved forward to a public commit      expect 0"
git -C "$W" tag -a tag-moved -m "a clean message" "$GOOD"
run_push 0 green-25-first origin refs/tags/tag-moved
git -C "$W" tag -f -a tag-moved -m "a clean message, moved" refs/remotes/origin/main >/dev/null
run_push 0 green-25-moved -f origin refs/tags/tag-moved
expect_out green-25-moved "annotated tag object scanned"
[ "$(remote_tag tag-moved)" = "$(git -C "$W" rev-parse refs/tags/tag-moved)" ] || bad "green-25-moved: the tag did NOT move on the remote"
note "ARM 25b the moved tag's MESSAGE carries a private-record path  expect 1"
TAG25=$(remote_tag tag-moved)
git -C "$W" tag -f -a tag-moved -m "see $PRIVATE_PATH" "$GOOD" >/dev/null
run_push 1 red-25b-moved -f origin refs/tags/tag-moved
expect_out red-25b-moved "carries a forbidden shape (named above)"
[ "$(remote_tag tag-moved)" = "$TAG25" ] || bad "red-25b-moved: THE TAG MOVED ON THE REMOTE"
note "ARM 25c a NEW tag on an UNPUSHED clean commit, dirty MESSAGE   expect 1"
git -C "$W" checkout -q -b b25c "$GOOD"
commit_file clean25c.txt "nothing wrong with this line" "b25c: a clean commit only the tag adds"
git -C "$W" tag -a tag-25c -m "see $PRIVATE_PATH" HEAD
run_push 1 red-25c-new origin refs/tags/tag-25c
expect_out red-25c-new "carries a forbidden shape (named above)"
tag_not_landed red-25c-new tag-25c
note "ARM 25d a tag on a BLOB: no arm can read it                    expect 1"
printf 'the record is at %s\n' "$PRIVATE_PATH" > "$SBX/blob25d.txt"
git -C "$W" tag tag-25d "$(git -C "$W" hash-object -w "$SBX/blob25d.txt")"
run_push 1 red-25d-blob origin refs/tags/tag-25d
expect_out red-25d-blob "does not lead to a commit"
tag_not_landed red-25d-blob tag-25d
note "ARM 25e the tag-object scan cannot run                         expect 1"
cp "$W/.githooks/gate_scan.py" "$SBX/gate_scan.kept"
printf 'import sys\nsys.exit(2)\n' > "$W/.githooks/gate_scan.py"
git -C "$W" tag -a tag-25e -m "a clean message" "$GOOD"
run_push 1 red-25e-noscan origin refs/tags/tag-25e
expect_out red-25e-noscan "the tag-object scan could NOT RUN"
tag_not_landed red-25e-noscan tag-25e
cp "$SBX/gate_scan.kept" "$W/.githooks/gate_scan.py"
git -C "$W" checkout -q main

# ARM 25f to 25h -- saltbench #541: WHAT DECIDES IS THE OBJECT, NOT ONLY THE REF'S NAME. The tag arm asked for a name under refs/tags/. A tag
#   object pushed to any other ref had its commits read and its message not (25f), a blob there read "nothing to scan" (25g), and a clean
#   tag object there on a public commit was refused for scanning zero commits (25h).
note "ARM 25f a tag OBJECT to a ref outside refs/tags/, dirty        expect 1"
git -C "$W" checkout -q -b b25f "$GOOD"
commit_file clean25f.txt "nothing wrong with this line" "b25f: a clean commit only the tag adds"
git -C "$W" tag -a tag-25f -m "see $PRIVATE_PATH" HEAD
run_push 1 red-25f-other origin refs/tags/tag-25f:refs/other/tag-25f
expect_out red-25f-other "carries a forbidden shape (named above)"
note "ARM 25g a BLOB to a ref outside refs/tags/                     expect 1"
run_push 1 red-25g-blob origin refs/tags/tag-25d:refs/other/blob-25g
expect_out red-25g-blob "does not lead to a commit"
note "ARM 25h a clean tag OBJECT there, on a public commit           expect 0"
git -C "$W" tag -a tag-25h -m "a clean message" "$GOOD"
run_push 0 green-25h-other origin refs/tags/tag-25h:refs/other/tag-25h
expect_out green-25h-other "annotated tag object scanned"
[ "$(git -C "$REMOTE" for-each-ref --format='%(refname)' refs/other)" = refs/other/tag-25h ] || bad "red-25f/g: a refused object reached refs/other on the remote"
git -C "$W" checkout -q main

# ARM 25i to 25m (a non-author's read of saltbench #541). The ref's NAME was asked only on the way to a scan, so a branch on a commit that main already has
#   was never asked (25j; 25i holds the same question for a tag). A tag re-annotated on a commit that a branch of origin holds was refused for scanning zero commits (25k).
#   A message line that starts with "object " was read as a second header (25l), and a byte that is not UTF-8 ended the scan in a traceback (25m).
git -C "$W" checkout -q -b side25 "$GOOD"
commit_file side25.txt "nothing wrong with this line" "side25: a commit origin holds on this branch only"
git -C "$W" push -q --no-verify origin side25 2>/dev/null || bad "ARM 25i fixture: side25 did not reach the remote"
git -C "$W" fetch -q origin
SIDE25=$(git -C "$W" rev-parse HEAD)
note "ARM 25i a refused word in the NAME of a tag that adds no commit  expect 1"
git -C "$W" tag -a "neat-$KIN_WORD" -m "a clean message" "$SIDE25"
run_push 1 red-25i-tagname origin "refs/tags/neat-$KIN_WORD"
expect_out red-25i-tagname "the pushed tag name carries a refused word"
tag_not_landed red-25i-tagname "neat-$KIN_WORD"
note "ARM 25j the same word in a BRANCH name, no new commit            expect 1"
run_push 1 red-25j-refname origin "$GOOD:refs/heads/neat-$KIN_WORD"
expect_out red-25j-refname "the pushed ref name carries a refused word"
[ -z "$(remote_tip "neat-$KIN_WORD")" ] || bad "red-25j-refname: THE BRANCH REACHED THE REMOTE"
note "ARM 25k a clean tag re-annotated on that commit                  expect 0"
git -C "$W" tag -a tag-25k -m "a clean message" "$SIDE25"
run_push 0 green-25k-first origin refs/tags/tag-25k
git -C "$W" tag -f -a tag-25k -m "a clean message, again" "$SIDE25" >/dev/null
run_push 0 green-25k-again -f origin refs/tags/tag-25k
expect_out green-25k-again "is already on a branch of origin (public)"
note "ARM 25l a clean message with a line that starts 'object '         expect 0"
git -C "$W" tag -a tag-25l -m "a clean message
object lessons, none of them a header" "$GOOD"
run_push 0 green-25l-object origin refs/tags/tag-25l
note "ARM 25m a byte that is not UTF-8: clean, then beside a path       expect 0, then 1"
printf 'caf\351, a clean message\n' > "$SBX/latin1.txt"
git -C "$W" tag -a tag-25m -F "$SBX/latin1.txt" "$GOOD"
run_push 0 green-25m-latin1 origin refs/tags/tag-25m
printf 'caf\351, see %s\n' "$PRIVATE_PATH" > "$SBX/latin1.txt"
git -C "$W" tag -f -a tag-25m -F "$SBX/latin1.txt" "$GOOD" >/dev/null
run_push 1 red-25m-latin1 -f origin refs/tags/tag-25m
expect_out red-25m-latin1 "private-record"
git -C "$W" checkout -q main

# ARM 25n to 25p (a first reader of saltbench #541). An annotated tag carries its name INSIDE the object as well, and only the ref's name was asked (25n). A tag
#   re-annotated on a commit that origin holds under that same tag alone was refused for scanning zero commits (25o). The infra gate's path was
#   split at a space, so no annotated tag could be pushed from a directory with one in its name (25p).
note "ARM 25n a refused word in the tag's own name, under a clean ref     expect 1"
git -C "$W" tag -a "tidy-$KIN_WORD" -m "a clean message" "$GOOD"
run_push 1 red-25n-inner origin "refs/tags/tidy-$KIN_WORD:refs/tags/tag-25n"
expect_out red-25n-inner "carries a forbidden shape (named above)"
tag_not_landed red-25n-inner tag-25n
note "ARM 25o a tag re-annotated on a commit only that tag holds          expect 0"
git -C "$W" checkout -q -b b25o "$GOOD"
commit_file clean25o.txt "nothing wrong with this line" "b25o: a clean commit only the tag adds"
git -C "$W" tag -a tag-25o -m "a clean message" HEAD
run_push 0 green-25o-first origin refs/tags/tag-25o
git -C "$W" tag -f -a tag-25o -m "a clean message, again" HEAD >/dev/null
run_push 0 green-25o-again -f origin refs/tags/tag-25o
expect_out green-25o-again "present target on origin"
[ "$(remote_tag tag-25o)" = "$(git -C "$W" rev-parse refs/tags/tag-25o)" ] || bad "green-25o-again: the tag did NOT move on the remote"
commit_file dirty25o.txt "see $PRIVATE_PATH" "b25o: a commit the moved tag would add"
git -C "$W" tag -f -a tag-25o -m "a clean message, moved on" HEAD >/dev/null
run_push 1 red-25o-moved -f origin refs/tags/tag-25o
git -C "$W" checkout -q main
note "ARM 25p an annotated tag from a directory with a space in its name  expect 0"
W25P=$W
mkdir -p "$SBX/a space" && cp -R "$W" "$SBX/a space/w" && W="$SBX/a space/w"
git -C "$W" tag -a tag-25p -m "a clean message" "$GOOD"
run_push 0 green-25p-space origin refs/tags/tag-25p
expect_out green-25p-space "annotated tag object scanned"
W=$W25P

# ── ARM 26 ── A PUSH TO ANOTHER REMOTE IS JUDGED BY ORIGIN's REFS, and its receipt says so. The first cut of saltbench #541 judged it by the other
#   remote's own refs, and a non-author's read found two new behaviours, which these arms hold out: a remote that shares no history put the
#   whole push on the message arm alone, so a private path in a file line landed (26); and a remote whose default branch is old put main's
#   accepted residue in the range and refused a clean push (26b). 26c is a remote this clone holds no refs for.
note "ARM 26  a remote with no shared history, private path in a file expect 1"
git init -q --bare "$SBX/second.git"
git -C "$W" checkout -q --orphan alien26 && git -C "$W" rm -rfq --cached . >/dev/null 2>&1
printf 'a project of its own\n' > "$W/README26.md"; git -C "$W" add README26.md
git -C "$W" commit -q --no-verify -m "alien26: a root of its own"
git -C "$W" remote add second "$SBX/second.git"
git -C "$W" push -q --no-verify second alien26:main 2>/dev/null || bad "ARM 26 fixture: the unrelated root did not reach the second remote"
git -C "$W" fetch -q second
git -C "$W" checkout -q -f -b b26 "$GOOD"
commit_file leak26.txt "the record is at $PRIVATE_PATH" "b26: a clean message over a dirty line"
run_push 1 red-26-alien second b26
expect_out red-26-alien "private-record path"
[ -z "$(git -C "$SBX/second.git" for-each-ref refs/heads/b26)" ] || bad "red-26-alien: THE BRANCH REACHED THE SECOND REMOTE"
note "ARM 26b a remote whose default branch is old                    expect 0"
git init -q --bare "$SBX/old.git"
git -C "$W" remote add old "$SBX/old.git"
git -C "$W" push -q --no-verify old "$GOOD:refs/heads/main" 2>/dev/null || bad "ARM 26b fixture: main did not reach the old remote"
git -C "$W" fetch -q old
[ -n "$(git -C "$W" log --format=%H -S"$PRIVATE_PATH" "$GOOD..refs/remotes/origin/main")" ] || bad "ARM 26b fixture: main holds no residue the old remote lacks, so nothing is tested"
git -C "$W" checkout -q -f -b b26b refs/remotes/origin/main
commit_file feat26b.txt "nothing wrong with this line" "b26b: one clean commit"
run_push 0 green-26b-old old b26b
expect_out green-26b-old "1 commit(s) scanned"
expect_out green-26b-old "judged by origin's refs"
note "ARM 26c a remote this clone holds no refs for                   expect 0"
git init -q --bare "$SBX/third.git"
run_push 0 green-26c-third "$SBX/third.git" b26b
expect_out green-26c-third "judged by origin's refs"
# ARM 26d -- a tag re-annotated on a commit that only that REMOTE holds, under this very ref: the receipt named origin, which has never had it
#   (a first reader of saltbench #541). Nothing new goes out, so the push is let through, and the receipt says which remote holds the commit.
note "ARM 26d a tag re-annotated on a commit the second remote holds   expect 0"
git -C "$W" checkout -q -b b26d "$GOOD"
commit_file clean26d.txt "nothing wrong with this line" "b26d: a clean commit for the second remote"
git -C "$W" tag -a tag-26d -m "a clean message" HEAD
run_push 0 green-26d-first second refs/tags/tag-26d
git -C "$W" tag -f -a tag-26d -m "a clean message, again" HEAD >/dev/null
run_push 0 green-26d-again -f second refs/tags/tag-26d
expect_out green-26d-again "present target on the remote pushed to"
expect_no_out green-26d-again "on origin (public)"
# ARM 26e -- another remote's main is not origin's: this clone's copy of ORIGIN's main says nothing about how fresh its view of that remote is,
#   so ARM MIj's refusal is not for it.
note "ARM 26e origin's default branch forced over another remote's own expect 0"
D26E=$(git -C "$W" symbolic-ref -q refs/remotes/origin/HEAD 2>/dev/null) || D26E=refs/remotes/origin/main
D26E=${D26E#refs/remotes/origin/}   # the arms above may have left another default branch than main
git -C "$W" push -q -f --no-verify second "alien26:refs/heads/$D26E" 2>/dev/null || bad "ARM 26e fixture: the second remote has no $D26E of its own"
run_push 0 green-26e-other -f second "refs/remotes/origin/$D26E:refs/heads/$D26E"
expect_out green-26e-other "judged by origin's refs"
git -C "$W" checkout -q main
git -C "$W" remote remove second
git -C "$W" remote remove old

# ── ARM 27 ── saltbench #541: WHEN THE GATE'S OWN SELF-TEST FAILS, THIS PROOF SAYS WHY. It threw the output away and printed one fixed line, so
#   a self-test started outside a repository, one that crashed and one with a real finding all read the same. Stand-in gates: one names a
#   reason and prints a private path (27), one crashes (27b), one passes only from inside this repository (27c), one says nothing
#   (27d), and in 27e the gate that should scan the lines cannot be loaded. The path is never repeated.
note "ARM 27  the gate's self-test fails: its reason is printed        expect the reason, never the path"
cat > "$SBX/says.py" <<'PYEOF'
import os, sys
print("SELF-TEST FAIL: a planted reason")
print("SELF-TEST FAIL: a line with " + os.environ["SAYS_PATH"])
print("a line that is not a failure")
sys.exit(1)
PYEOF
SAYS_PATH="see $PRIVATE_PATH"; WANT_CWD=$REPO; export SAYS_PATH WANT_CWD
gate_selftest_as "$SBX/says.py" 1 said-27
expect_out said-27 "a planted reason"
expect_out said-27 "withheld"
if grep -qF -- "$PRIVATE_PATH" "$OUT"; then bad "said-27: THE PRIVATE PATH WAS PRINTED"; fi
if grep -qF "a line that is not a failure" "$OUT"; then bad "said-27: a line that names no failure was printed beside two that do"; fi
note "ARM 27b it crashes: the last line of the crash is printed         expect the error's own words"
printf 'raise RuntimeError("a planted crash")\n' > "$SBX/crash.py"
gate_selftest_as "$SBX/crash.py" 1 said-27b
expect_out said-27b "RuntimeError: a planted crash"
note "ARM 27c it is started inside this repository, wherever we are     expect a pass from /"
cat > "$SBX/where.py" <<'PYEOF'
import os, sys
sys.exit(0 if os.path.realpath(os.getcwd()) == os.path.realpath(os.environ["WANT_CWD"]) else 1)
PYEOF
gate_selftest_as "$SBX/where.py" 0 said-27c
note "ARM 27d it fails and prints nothing                              expect that said"
printf 'raise SystemExit(1)\n' > "$SBX/mute.py"
gate_selftest_as "$SBX/mute.py" 1 said-27d
expect_out said-27d "(it printed nothing)"
note "ARM 27e the gate cannot be loaded to scan the lines              expect them withheld"
SAVEDGATE27=$PATHS_GATE; PATHS_GATE="$SBX/crash.py"
gate_selftest_as "$SBX/says.py" 1 said-27e
PATHS_GATE=$SAVEDGATE27; unset SAYS_PATH WANT_CWD
expect_out said-27e "withheld: the gate cannot be loaded"
if grep -qF "a planted reason" "$OUT"; then bad "said-27e: an unscanned line was printed"; fi

# ── ARM 30d to 30n ── ORIGIN CAN NOT BE ASKED, AND THE PUSH GOES TO ORIGIN ITSELF UNDER ANOTHER SPELLING (saltbench #652; gemini, 2026-12-25).
#   This clone's copy of origin's refs still holds what a purge took back, so a push by origin's URL, or through a second remote with that URL,
#   sent it out again unread. git asks the remote before it runs a hook, so the hook is started by hand here.
hook30() { # <expected exit> <label> <the remote's name> <its URL> <ref line>
  want=$1; label=$2; printf '%s\n' "$5" > "$SBX/line30"
  ( cd "$W" && sh .githooks/pre-push "$3" "$4" < "$SBX/line30" ) > "$OUT" 2>&1; rc=$?
  if [ "$rc" -eq "$want" ]; then printf '  ok   %-22s exit=%s (expected %s)\n' "$label" "$rc" "$want"; return 0; fi
  bad "$label: exit=$rc expected=$want"; sed 's/^/         | /' "$OUT"
}
G30="$SBX/gone30.git"; Z30=0000000000000000000000000000000000000000; DEAF30="origin could not be asked what it has now"; BELIEVED30="this clone's copy of its refs was believed"
M30=$(git -C "$W" rev-parse --verify --quiet refs/remotes/origin/main) || bad "ARM 30d fixture: this clone has no copy of origin's main"
P30=$(git -C "$W" commit-tree -p "$M30" -m "main: a clean commit that a purge took back" "$M30^{tree}")
git -C "$W" update-ref refs/remotes/origin/main "$P30"; L30="refs/heads/x30 $P30 refs/heads/x30 $Z30"
git -C "$W" config remote.origin.url "$G30"
note "ARM 30e the purged commit by origin's URL, origin can not be asked expect 1"
hook30 1 red-30e-url "$G30" "$G30" "$L30"; expect_out red-30e-url "$DEAF30"
note "ARM 30f and origin's address, or the push's, is spelled another way  expect 1"
n30=0
while read -r own to; do
  n30=$((n30 + 1)); git -C "$W" config remote.origin.url "$own"
  hook30 1 "red-30f-spelled-$n30" second "$to" "$L30"; expect_out "red-30f-spelled-$n30" "$DEAF30"
done <<EOF
$G30 file://$G30/
git@forge.invalid:o/r.git https://forge.invalid/o/r
https://forge.invalid/o/r.git ssh://git@forge.invalid:22/o/r.git
https://forge.invalid/o/r git@Forge.invalid:o/r/
https://user@forge.invalid/o/r git@forge.invalid:/o/r.git
EOF
[ "$n30" -eq 5 ] || bad "ARM 30f: $n30 spellings were asked, not 5"
git -C "$W" config remote.origin.url "$G30"; git -C "$W" config remote.origin.pushurl https://forge.invalid/o/push
hook30 1 red-30f-pushurl second https://forge.invalid/o/push "$L30"; expect_out red-30f-pushurl "$DEAF30"
git -C "$W" config --unset remote.origin.pushurl
note "ARM 30g another place, and origin can not be asked (control)       expect 0"
hook30 0 green-30g-elsewhere second https://forge.invalid/o/r2 "$L30"; expect_out green-30g-elsewhere "$BELIEVED30"
note "ARM 30u this clone's one copy of origin is a branch with a slash   expect 1, elsewhere 0"
git -C "$W" symbolic-ref -d refs/remotes/origin/HEAD 2>/dev/null; git -C "$W" for-each-ref --format='delete %(refname)' refs/remotes/origin/ | git -C "$W" update-ref --stdin
X30=$(git -C "$W" commit-tree -m "a clean commit that a purge took back, with no history of its own" "$(git -C "$W" mktree < /dev/null)")       # nothing here is believed, so its whole history is read
git -C "$W" update-ref refs/remotes/origin/rel/one "$X30"; L30X="refs/heads/x30 $X30 refs/heads/x30 $Z30"
ls30=$(git -C "$W" for-each-ref --format='%(refname)' 'refs/remotes/origin/*'); [ -z "$ls30" ] || bad "ARM 30u fixture: a name stands one level below: $ls30"
hook30 1 red-30u-slash "$G30" "$G30" "$L30X"; expect_out red-30u-slash "$DEAF30"
hook30 0 green-30u-elsewhere second https://forge.invalid/o/r2 "$L30X"; expect_out green-30u-elsewhere "$BELIEVED30"
note "ARM 30p no remote called origin, the one remote is origin/sub: clean, then a leak  expect 0, 1"
git -C "$W" config --rename-section remote.origin remote.origin/sub || bad "ARM 30p fixture: the remote was not renamed"
K30=$(git -C "$W" commit-tree -p "$X30" -m "the record is at $PRIVATE_PATH" "$X30^{tree}")
hook30 0 green-30p-sole-sub origin/sub "$G30" "$L30X"; expect_out green-30p-sole-sub "$BELIEVED30"
hook30 1 red-30q-sole-leak origin/sub "$G30" "refs/heads/k30 $K30 refs/heads/k30 $Z30"; expect_out red-30q-sole-leak "carries a forbidden shape"
note "ARM 30h copies of origin's refs, and git can not say where origin is expect 1"
git -C "$W" update-ref refs/remotes/origin/main "$P30"
hook30 1 red-30h-no-address second "$G30" "$L30"; expect_out red-30h-no-address "$DEAF30"
git -C "$W" config --rename-section remote.origin/sub remote.origin; git -C "$W" config remote.origin.url "$REMOTE"
git -C "$W" fetch -q --prune origin || bad "ARM 30d to 30u: the clone's copies of origin's refs were not put back"

# The victim planted beside the sandbox must be untouched (see "the prover's git environment").
[ "$(victim_sum)" = "$VICTIM_BEFORE" ] \
  || bad "the prover WROTE to the repository GIT_DIR named (the planted victim changed): a git call inherited the caller's GIT_* variables"
[ "$(outer_sum)" = "$OUTER_BEFORE" ] \
  || bad "the prover WROTE to the OUTER repository planted before the first drop: a git call before the victim's export inherited GIT_*"

note ""
if [ "$fail" -eq 0 ]; then
  note "prove_pre_push: PASS -- 3 clean pushes each SUCCEED and print a receipt"
  note "  (plus a clean tag on an already-public commit, which is scanned by its"
  note "  tag OBJECT and refused when that carries a leak, a tag on an unpushed"
  note "  commit still scanned, an empty branch range's receipt unchanged);"
  note "  naming the range; 12 leak shapes (message path, added-line path, the 5"
  note "  trailer shapes, a path and a URL each added then removed inside one"
  note "  push, and a lane name or family reference in a subject or a lane name in"
  note "  a body) are each REFUSED with the remote ref unmoved, and so is a branch"
  note "  whose name carries a refused word; a missing scanner"
  note "  or subject gate refuses a clean push; a delete is allowed; and the"
  note "  mutation control lands the same commit with the hook bypassed, so the"
  note "  refusals are the hook's; and a Salt import under SaltC1/Cert54/ is"
  note "  refused where a Mathlib import passes."
  exit 0
fi
note "prove_pre_push: FAILED ($fail arm(s))"
exit 1
