#!/usr/bin/env bash
# Usage: bash replay.sh /path/to/populated/mathlib4 [new-evidence-directory]
# Set ISING_REPLAY_JOBS=1 for sequential compilation and kernel replay.
set -euo pipefail
export PYTHONUTF8=1 PYTHONDONTWRITEBYTECODE=1
workers="${ISING_REPLAY_JOBS:-2}"
case "$workers" in
  1|2) ;;
  *) echo 'ISING_REPLAY_JOBS must be 1 or 2.' >&2; exit 2 ;;
esac
root="$(cd "$(dirname "$0")" && pwd -P)"
M="$(cd "${1:?Provide the path to a populated mathlib4 checkout}" && pwd -P)"
audit="$root/tools/audit.py"
python3 "$root/verify.py"
test -d "$M/.lake/build/lib/lean/Mathlib" || { echo 'Please build mathlib first.' >&2; exit 2; }
cmp "$root/lean-toolchain" "$M/lean-toolchain"
if [[ -e "$M/.git" ]]; then
  test "$(git -C "$M" rev-parse HEAD)" = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
fi
python3 "$audit" upstream "$M"
out=""
if [[ -n "${2:-}" ]]; then
  mkdir "$2"
  out="$(cd "$2" && pwd -P)"
fi
work="$(mktemp -d "${TMPDIR:-/tmp}/ising-replay.XXXXXXXX")"
work="$(cd "$work" && pwd -P)"
trap 'rm -rf "$work"' EXIT
cd "$work"
cp "$root/lean-toolchain" .
python3 "$audit" modules >modules.txt
while IFS= read -r mod; do cp "$root/lean/$mod.lean" .; done <modules.txt
if [[ "$workers" == 2 ]]; then
  python3 "$audit" pairs >batches.txt
  awk '{for(i=1; i<=NF; i++) print $i}' batches.txt | cmp modules.txt -
else
  cp modules.txt batches.txt
fi

# Do not inherit a project path, a project module cache or an elan override.
unset ELAN_TOOLCHAIN LEAN_SYSROOT
export LEAN_PATH="$work:$M/.lake/build/lib/lean" LEAN_SRC_PATH="$M"
for pkg in Cli LeanSearchClient Qq aesop batteries importGraph plausible proofwidgets; do
  p="$M/.lake/packages/$pkg"
  if [[ -d "$p/.lake/build/lib/lean" ]]; then
    export LEAN_PATH="$LEAN_PATH:$p/.lake/build/lib/lean" LEAN_SRC_PATH="$LEAN_SRC_PATH:$p"
  fi
done
export LEAN_NUM_THREADS=4
lean --version | tee version.txt
grep -Fq 'version 4.37.1,' version.txt
grep -Fq '6be762c4573d467cf3159beda61a8e74cc269a36' version.txt
compile_module() {
  local mod="$1"
  echo "Compiling $mod"
  LEAN_NUM_THREADS="$threads" lean -DwarningAsError=true -o "$mod.olean" "$mod.lean" \
    </dev/null 2>&1 | tee "$mod.build"
}
replay_module() {
  local mod="$1"
  LEAN_NUM_THREADS=1 leanchecker --verbose "$mod" </dev/null 2>&1 | tee "$mod.replay" || return 1
  grep -Fq "replaying $mod" "$mod.replay"
}
run_group() {
  local step="$1" first="$2" second="$3" pid1 pid2 status=0
  if [[ -z "$second" ]]; then
    "$step" "$first"
    return
  fi
  "$step" "$first" &
  pid1=$!
  "$step" "$second" &
  pid2=$!
  # Reap both workers even if one fails, before cleaning the temporary directory.
  wait "$pid1" || status=$?
  wait "$pid2" || status=$?
  return "$status"
}
while read -r first second; do
  threads=4
  if [[ -n "$second" ]]; then threads=2; fi
  # No checker runs while a compiler is still writing an object. Both
  # modules must pass kernel replay before the next group may begin.
  run_group compile_module "$first" "$second"
  run_group replay_module "$first" "$second"
done <batches.txt
check_examples() {
  local module="$1" log="$2"
  cp "$root/checks/$module.lean" .
  if ! lean -DwarningAsError=true "$module.lean" </dev/null >"$log" 2>&1; then
    cat "$log" >&2
    return 1
  fi
  echo "$module type checks and examples passed."
}
check_examples Check44 signatures.txt
check_examples Check43 signatures43.txt
check_examples Check45 signatures45.txt
check_examples Check46 signatures46.txt
check_examples Check47 signatures47.txt
check_examples Check48 signatures48.txt
check_examples Check410 signatures410.txt
check_examples Check42 signatures42.txt
check_examples Check41 signatures41.txt
check_examples Check33 signatures33.txt
check_examples Check34 signatures34.txt
check_examples Check22 signatures22.txt
check_examples Check52 signatures52.txt
check_examples Check61 signatures61.txt
check_examples Check81 signatures81.txt
check_examples Check64 signatures64.txt
check_examples Check65 signatures65.txt
check_examples Check71 signatures71.txt
check_examples Check73 signatures73.txt
check_examples Check83 signatures83.txt
check_examples CheckA signaturesA.txt
check_examples CheckClock signaturesClock.txt
check_examples CheckHarris signaturesHarris.txt
check_examples CheckArrival signaturesArrival.txt
check_examples CheckBorel signaturesBorel.txt
check_examples CheckCut signaturesCut.txt
check_examples CheckRate signaturesRate.txt
check_examples CheckRows signaturesRows.txt
check_examples CheckOverlap signaturesOverlap.txt
check_examples CheckOneBox signaturesOneBox.txt
check_examples CheckBlock signaturesBlock.txt
check_examples CheckMatch signaturesMatch.txt
check_examples CheckFixed signaturesFixed.txt
for number in 48 49 50 51 52 53 54 55; do
  check_examples "Examples$number" "signatures$number-family.txt"
done
python3 "$audit" check
lean -DwarningAsError=true --run "$root/tools/ProofDeps.lean" modules.txt references.json
lean -DwarningAsError=true --run "$root/tools/Direct.lean" modules.txt direct.json
python3 "$root/verify.py" --compare "$work"
if [[ -n "$out" ]]; then
  cp modules.txt version.txt *.build *.replay signatures*.txt Audit.lean inventory.json \
    audit.txt theorems.tsv references.json direct.json "$out/"
fi
echo "Fresh build and kernel replay passed for all 1020 project modules."
