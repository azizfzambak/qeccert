cd /home/user/l/risk; D=/home/user/qeccert/reference/dataset
one() { e=$1; k=$2; f=out/$e.$k; [ -e $f.done ] && return
 sed -n "$((k*50+1)),$((k*50+50))p" $D/../../../l/risk/s/$e.s > h/$e.$k.s; ./hints /home/user/v/$e.m h/$e.$k.s 0 6 0 0.002 > h/$e.$k.h && ./recheck --risk $D/$e/model.dem $D/$e/detection_events.b8 h/$e.$k.h > $f.txt 2> $f.err && touch $f.done; }
export -f one; export D
while pgrep -f "run.py /home/user/g" > /dev/null; do sleep 10; done
for k in $(seq 0 19); do for e in $(cd s; ls | sed 's/.s$//'); do for j in $k; do echo $e $j; done; done; done > todo
xargs -P 4 -L1 bash -c 'one $0 $1' < todo; touch finished
