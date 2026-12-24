#!/bin/bash
# Second part of results/ (about a day on 4 cores). Usage: scripts/reproduce_more.sh OUT_DIR DATA_DIR
# Needs `make` and `make pm_duals`. DATA_DIR holds the unpacked archives, all CC BY 4.0; a part is skipped if its directory is missing:
#   google2024/   google_105Q_surface_code_d3_d5_d7.zip                doi:10.5281/zenodo.13273331
#   colour/       google_superdense_color_code_d3_d5.zip, dataset_0    doi:10.5281/zenodo.14238944
#   nighthawk/    paper_repo                                           doi:10.5281/zenodo.21336494
#   ibm/          ibm_fez, ibm_kingston, ibm_pittsburgh                doi:10.5281/zenodo.20768087
set -eu
out=$(mkdir -p "$1" && cd "$1" && pwd)
data=$(cd "$2" && pwd)
cd "$(dirname "$0")/../python"
PY=${PY:-python}
export OPENBLAS_NUM_THREADS=1 PY
raw=$out/raw
mkdir -p "$out"/{robust,radius,path,colour,multi,duals} "$raw"/{google2024,cross,ibm,nighthawk,colour,scan}

if [ -d "$data/google2024" ]; then
    G=$data/google2024
    for e in $(cd "$G" && ls -d d*/[XZ]/r*); do
        n=50000; r=${e##*/r}; [ "${r#0}" -gt 50 ] && n=10000
        priors=rl_optimized; case $e in d7*) priors="rl_optimized si1000";; esac
        for p in $priors; do echo "$G $e $p $n $raw/google2024/$(echo "$e" | tr / _)_$p.json"; done
    done | xargs -P 4 -L 1 "$PY" google2024.py
    "$PY" collect.py google2024 "$out/google2024.json" "$raw/google2024"
    # comparison with Fusion Blossom: SHOTS certified for every decoder, SCAN shots decoded with both tools
    # (the paper's file has a subset of the lengths and fewer SHOTS at long ones, listed in results/scan2024.json)
    for e in $(cd "$G" && ls -d d*/[XZ]/r{01,10,30,50,90}); do
        case $e in *r01|*r10) n=5000;; *r30) n=1000;; *) n=300;; esac
        priors=rl_optimized; case $e in d7*) priors="rl_optimized si1000";; esac
        for p in $priors; do echo "$G $e $p $n 20000 $raw/scan/$(echo "$e" | tr / _)_$p.json"; done
    done | xargs -P 4 -L 1 "$PY" hardware2024.py
    for f in "$raw"/scan/*.json; do "$PY" disputed.py "$G" "$f"; done
    "$PY" collect.py scan "$out/scan2024.json" "$raw/scan"
    # the same shots with certificates from the separate generator
    for e in d7_at_q6_7/{X,Z}/r{01,10,13}; do for p in rl_optimized si1000; do
        echo "$G $e $p 50000 50000 $raw/cross/$(echo "$e" | tr / _)_$p.json"
    done; done | xargs -P 4 -L 1 "$PY" hardware2024.py
    "$PY" cross_check.py "$out/cross_check.json" "$raw/cross" "$raw/google2024"
    model() { ls "$G/$1/decoding_results/correlated_matching_decoder_with_$2_prior/error_model.dem"; }
    for a in "01 50000" "10 50000" "13 50000" "30 50000" "50 20000" "90 5000"; do
        set -- $a
        for b in X Z; do
            e=d7_at_q6_7/$b/r$1
            echo "$out/robust/google_d7_${b}_r$1.json $2 $G/$e/detection_events.b8 $G/$e/obs_flips_actual.b8 $(model $e rl_optimized) $(model $e si1000)"
        done
    done | xargs -P 4 -L 1 "$PY" robust.py
    for a in "01 50000" "10 50000" "13 50000" "30 50000" "50 50000" "70 10000" "90 10000" "110 10000" "130 2000" "150 2000" "170 1000" \
             "190 1000" "210 1000" "230 1000" "250 1000"; do
        set -- $a
        for b in X Z; do
            e=d7_at_q6_7/$b/r$1
            echo "$out/path/google_d7_${b}_r$1.json $2 $G/$e/detection_events.b8 $G/$e/obs_flips_actual.b8 $(model $e rl_optimized) $(model $e si1000)"
        done
    done | xargs -P 4 -L 1 "$PY" path.py
    for a in "01 10000" "13 50000" "30 5000"; do
        set -- $a
        for b in X Z; do
            e=d7_at_q6_7/$b/r$1
            echo "$out/radius/google_d7_${b}_r$1.json $2 $G/$e/detection_events.b8 $G/$e/obs_flips_actual.b8 $(model $e rl_optimized)"
        done
    done | xargs -P 4 -L 1 "$PY" radius.py
fi

if [ -d "$data/nighthawk" ]; then
    "$PY" nighthawk_extract.py "$data/nighthawk/paper_repo" "$raw/nh"
    for f in fig2 fig3 fig7 fig8 fig10; do "$PY" hardware_other.py "$raw/nighthawk/$f.json" 5000 "$raw/nh/$f"/*; done
    "$PY" collect.py nighthawk "$out/nighthawk.json" "$raw/nighthawk"
fi

if [ -d "$data/ibm" ]; then
    (cd "$data/ibm" && ls -d ibm_*/*/job_*) | while read -r j; do echo "$j $raw/ibm/$(echo "$j" | tr / _).json"; done |
        xargs -P 4 -L 1 "$PY" ibm_repetition.py "$data/ibm"
    "$PY" collect.py ibm "$out/ibm.json" "$raw/ibm"
fi

if [ -d "$data/colour" ]; then
    while read -r d r n; do for b in X Z; do for p in frequency_calibrated si1000; do
        echo "$data/colour/dataset_0/$d/$b/r$r simplex_decoder_with_${p}_prior $n $raw/colour/${d}_${b}_r${r}_$p.json"
    done; done; done <<'L' | xargs -P 4 -L 1 "$PY" hyper_audit.py
d3_east 03 500
d3_north 03 500
d3_west 03 500
d3_east 07 1000
d3_north 07 1000
d3_west 07 1000
d3_east 13 100
d3_north 13 100
d3_west 13 100
d5 03 500
d5 05 40
d5 07 200
d5 09 30
d5 13 20
L
    "$PY" collect.py colour "$out/colour.json" "$raw/colour"
    "$PY" colour_recheck.py "$out/colour_recheck.json" "$data/colour/dataset_0" d3_east/X/r03/frequency_calibrated:500 \
        d3_{east,north,west}/{X,Z}/r07/{si1000,frequency_calibrated}:1000 d3_{east,north,west}/{X,Z}/r13/{si1000,frequency_calibrated}:100
fi

while read -r c r p n s t; do echo "$out/multi/${c}_r${r}_p$p.json $c $r $p $n $s $t"; done <<'L' | xargs -P 4 -L 1 "$PY" multi.py
toric3 1 0.05 2000 2 10
toric5 1 0.05 2000 2 10
toric7 1 0.05 2000 2 20
toric5 5 0.01 2000 2 20
toric7 7 0.01 500 2 60
bb72 1 0.03 2000 2 20
bb72 1 0.05 2000 2 20
bb72 3 0.01 2000 2 30
bb72 6 0.005 1000 2 60
bb72 6 0.01 500 2 60
L

for s in 1 2 3; do "$PY" fuzz_ranges.py "$out/fuzz_ranges_$s.json" 5000 $s; done

# Timings last and alone
for p in 0.001 0.003; do for d in 3 5 7 9 11; do "$PY" pm_duals.py "$out/duals/d${d}_p$p.json" $d $d $p 5000 1 0.000001; done; done
