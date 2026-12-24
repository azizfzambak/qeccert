#!/bin/bash
# Reproduce results/ (several hours on 4 cores). Usage: scripts/reproduce.sh OUT_DIR [HARDWARE_DATA_DIR]
# The data sets of 2024 to 2026, robust verdicts and models beyond matching: see reproduce_more.sh.
# HARDWARE_DATA_DIR: unpacked google_qec3v5_experiment_data.zip from doi:10.5281/zenodo.6804040; without it that part is skipped.
set -eu
out=$(mkdir -p "$1/tight" "$1/time" "$1/hardware" && cd "$1" && pwd)
data=${2:+$(cd "$2" && pwd)}
cd "$(dirname "$0")/../python"
PY=${PY:-python}
export OPENBLAS_NUM_THREADS=1 PY

if [ -n "$data" ]; then
    { for e in "$data"/surface_code_*; do echo "$(basename "$e") pymatching"; done
      for b in X Z; do echo "surface_code_b${b}_d5_r25_center_5_5 correlated_matching"; done
    } | xargs -P 4 -L 1 sh -c "\$PY hardware.py '$data' \$0 \$1 '$out/hardware/'\$0.\$1.json"
    # legacy_b*.json: see legacy_matching.py, which needs a second environment with pymatching 0.7.0
fi

xargs -P 4 -L 1 sh -c "\$PY pilot.py tight '$out/tight/'\$0.json \"\$@\"" <<'L'
tight_d9_p0.003 9 0.003 100000
tight_d9_p0.001 9 0.001 100000
tight_d7_p0.003 7 0.003 100000
tight_d7_p0.001 7 0.001 100000
tight_d5_p0.003_r15 5 0.003 100000 --rounds 15
tight_d5_p0.003_r1 5 0.003 100000 --rounds 1
tight_d5_p0.003_x 5 0.003 100000 --basis x
tight_d5_p0.003_step0.001 5 0.003 100000 --step 0.001
tight_d3_p0.003_step0.001 3 0.003 100000 --step 0.001
tight_d5_p0.003 5 0.003 100000
tight_d5_p0.001 5 0.001 100000
tight_d3_p0.003 3 0.003 100000
tight_d3_p0.001 3 0.001 100000
L

$PY faults.py "$out/faults_d5_p0.003.json" 5 0.003 20000
$PY independent.py ilp "$out/ilp_d3.json" 3 0.003 500
$PY independent.py ilp "$out/ilp_d5.json" 5 0.003 300
$PY independent.py ilp "$out/ilp_d7.json" 7 0.003 50
$PY independent.py hyper "$out/hyper.json" 2000
for s in 1 2 3; do $PY fuzz.py "$out/fuzz_$s.json" 10000 $s; done
$PY spec_check.py "$out/spec_check.json" 300
for s in 1 2 3 4; do
    run=$(mktemp -d)
    $PY kernel_diff.py "$run" 6 $s
    cp "$run/kernel.json" "$out/kernel_$s.json"
done
$PY distance.py "$out/distance.json" 3 5 7 9 11 13

# Timings last and alone. They vary between runs and machines.
for p in 0.0001 0.001; do
    for a in "3 3000" "5 3000" "7 2000" "9 1500" "11 1000"; do
        set -- $a
        $PY pilot.py time "$out/time/time_d$1_p$p.json" "$1" $p "$2"
    done
done
