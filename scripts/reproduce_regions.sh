#!/bin/bash
# results/regions, the measurements of the second paper (several hours on 4 cores). Usage: scripts/reproduce_regions.sh OUT_DIR DATA_DIR
# Needs `make` and `make pm_duals`. DATA_DIR as for reproduce_more.sh: google2024/ and colour/; a part is skipped if its directory is missing.
set -eu
out=$(mkdir -p "$1"/{box,box_look1,sets,hyper} && cd "$1" && pwd)
data=$(cd "$2" && pwd)
cd "$(dirname "$0")/../python"
PY=${PY:-python}
export OPENBLAS_NUM_THREADS=1 JOBS=${JOBS:-4}
G=$data/google2024/d7_at_q6_7
D=decoding_results
A=$D/correlated_matching_decoder_with_rl_optimized_prior/error_model.dem
B=$D/correlated_matching_decoder_with_si1000_prior/error_model.dem

if [ -d "$G" ]; then
    # rounds, shots for boxes, shots for generated sets
    for x in "10 50000 10000" "13 50000 10000" "30 1000 1000" "50 200 1000" "90 100 200"; do
        read -r r box sets <<<"$x"
        for b in X Z; do
            E=$G/$b/r$r
            "$PY" branch.py "$out/box/${b}_r${r}_n5000.json" "$box" "$E/detection_events.b8" "$E/$A" "$E/$B" 5000 8
            "$PY" branch.py "$out/box_look1/${b}_r${r}_n5000.json" "$box" "$E/detection_events.b8" "$E/$A" "$E/$B" 5000 1    # for comparison
            for g in all kind quarter; do
                "$PY" span.py "$out/sets/${b}_r${r}_$g.json" "$sets" "$E/detection_events.b8" "$E/$A" "$E/$B" 2000 "$g"
            done
        done
    done
fi

if [ -d "$data/colour" ]; then
    # one shot of d5 Z 0.2 takes about 20 minutes
    for x in "d3_east 03 500" "d3_east 07 200" "d5 03 50"; do
        read -r d r n <<<"$x"
        for b in X Z; do for e in 0.1 0.2; do
            "$PY" hyper_branch.py "$data/colour/dataset_0/$d/$b/r$r" simplex_decoder_with_frequency_calibrated_prior "$n" "$e" 200 "$out/hyper/${d}_${b}_r${r}_$e.json"
        done; done
    done
fi

"$PY" ../scripts/verify.py --record    # results/regions/theory.json
