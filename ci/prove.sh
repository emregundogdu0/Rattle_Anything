#!/bin/bash
# Ports a function of examples/ and has Rattle check the proof. Then it plants a bug that shows on a rare
# input only, and Rattle has to refuse that port, or its yes would mean nothing.
#
#   ci/prove.sh DIR FUNCTION      after ci/install-rattle.sh DIR
set -euo pipefail

repo=$(realpath "$(dirname "$0")/..")
port=$(realpath "$1")/$2_rt

case $2 in
  clamp)         bug='if x == 1234567 { return 0; }' ;;
  is_leap)       bug='if year == 1234568 { return false; }' ;;
  days_in_month) bug='if year == 1234567 && month == 2 { return 29; }' ;;
  distance)      bug='if a == 77 && b == 78 { return 0; }' ;;
  fnv1a)         bug='if data_v.len() == 4099 { return 0; }' ;;
  adler32)       bug='if data_v.len() == 4099 { return 0; }' ;;
  bsd_checksum)  bug='if data_v.len() == 4099 { return 0; }' ;;
  luhn_valid)    bug='if digits.len() == 4099 { return false; }' ;;
  count_above)   bug='if readings.len() == 4099 { return 0; }' ;;
  average)       bug='if values.len() == 4099 { return 0; }' ;;
  *) echo "prove.sh: no bug to plant in $2" >&2; exit 2 ;;
esac

source=$(grep -l "^def $2(" "$repo"/examples/*.py)
PYTHONPATH=$repo/src python3 -m rattle_it port "$source::$2" -o "$port" --force
cd "$port"
cat src/lib.rt

echo "== $2: Rattle checks the proof"
bazel build "//:$2"
# What was built has to include the theorem, not only code.
bazel aquery --output=summary "mnemonic('RattleTheorem', //:$2)" | tee theorem.log
grep -q 'RattleTheorem: 1' theorem.log

echo "== $2 with a bug: Rattle has to refuse it"
sed -i "s/^{\$/{\n    $(sed 's/&/\\&/g' <<< "$bug")/" src/lib.rt
grep -F "$bug" src/lib.rt
if bazel build "//:$2" 2>&1 | tee wrong.log; then
  echo "prove.sh: Rattle accepted a wrong port" >&2
  exit 1
fi
# Not for another reason, such as a build that broke.
grep -qE "has goals that its tactic doesn't prove|the goal does not follow" wrong.log
echo "== PROVED: Rattle accepted $2 for every input, and refused it with a bug."
