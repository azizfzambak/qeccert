#!/bin/bash
# Rebuild the program and repeat the main runs. Needs g++ with AVX-512 and BMI2, python3 with numpy and stim.
# Folders: $G holds the Google models and shots (made by get.py/prep.py and get30.py/prep30.py from Zenodo 13273331),
# $E the exact d=5 masses (robust-ml-trial: model_d5.txt, d5_held.jsonl, d5_more.jsonl, pool.json).
set -e
G=${G:-./google}; E=${E:-/mnt/project-files/robust-ml-trial}; W=${W:-4}
g++ -O3 -march=native -frounding-math -std=c++20 certified_beam_final.cpp -o certified_beam
ST="12,1,1000,1e-5,0;14,1,5000,1e-6,2;16,1,30000,1e-7,2;17,1,60000,1e-8,1;18,1,120000,1e-8,1;20,1,300000,1e-9,0"
run() { split -n r/$W -d -a1 "$2" in.$3.; for i in $(seq 0 $((W-1))); do ./certified_beam "$1" in.$3.$i "$4" > $3.$i & done; wait; }
# 1. exactness checks, d=5 (1,120 shots with exact masses)
python3 - "$E" <<'P'
import json, sys
E = sys.argv[1] + '/'; pool = json.load(open(E + 'pool.json'))
for name in ('d5_held', 'd5_more'):
    R = [json.loads(l) for l in open(E + name + '.jsonl')]; json.dump(R, open(name + '.json', 'w'))
    open(name + '.shots', 'w').write(''.join(f"{len(pool[r['shot']])} {' '.join(map(str, pool[r['shot']]))}\n" for r in R))
P
for s in "6,1,30,1e-3" "13,1,40,1e-3,1" "14,2,300,1e-4,1"; do for x in d5_held d5_more; do run $E/model_d5.txt $x.shots chk_$x "$s"; python3 check_exact.py chk_$x $W $x.json; done; done
# 2. Google, 10 cycles (all 1,000 shots per model) and 30 cycles (shots 1-70 of each d=7 model)
for m in d5X d5Z d7X d7Z; do run $G/$m.model $G/$m.shots g10_$m "$ST"; done
for m in d7X30 d7Z30; do head -70 $G/$m.shots > $m.first70; run $G/$m.model $m.first70 g30_$m "$ST"; done
# output per shot: index Z_0 Z_1 charge_0 charge_1 certified stage | seconds per stage ...
