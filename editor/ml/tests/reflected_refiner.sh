#!/bin/sh
# A reflected theory's rules are found in its own refiner, so check_all computes their dependencies.
#
# prlc --reflect-impl builds a theory (reflect_<name>) whose items carry no source location.
# Filter_prog.extract_str names a theory's refiner after its source file, and for these items
# that name was the placeholder "<dummy>": no reflected rule was found under [rule; module],
# each one was expanded with the default refiner ("Warning: using default refiner for ..."),
# and Refine.compute_dependencies raised Not_found, which check_all swallowed, so a reflected
# theory printed no status at all and its grounding could not be read.
#
# Usage: sh editor/ml/tests/reflected_refiner.sh [MP]
#   from the metaprl root, after a build whose THEORIES include itt/reflection/base.
# Exit 0 iff check_all in reflect_itt_hoas_base_theory prints a status for at least 10 rules
# and the run prints no "using default refiner" warning (a run that checks nothing is not a pass).
MP=${1:-editor/ml/mp}
out=${TMPDIR:-/tmp}/reflected_refiner.$$
printf 'cd "/itt_reflection_base/reflect_itt_hoas_base_theory";;\ncheck_all ();;\n' | "$MP" -batch 2>&1 | tr -d '\r\016\017' | sed 's/\x1b\[[0-9;]*m//g' > "${out:?}"
n=$(grep -c '^Refiner status:' "${out:?}")
warn=$(grep -c 'using default refiner' "${out:?}")
echo "reflected_refiner: $n statuses in reflect_itt_hoas_base_theory; $warn default-refiner warnings"
rm -f -- "${out:?}"
[ "$n" -ge 10 ] && [ "$warn" -eq 0 ]
