cd /home/user/l; D=/home/user/qeccert/reference/dataset
one() { e=$1; k=$2; f=rc/$e.$k; [ -e $f.done ] && return; ./recheck.run $D/$e/model.dem $D/$e/detection_events.b8 rc/$e.$k.h > $f.txt 2>$f.err && touch $f.done; }
export -f one; export D
while true; do
 for h in run/*.h; do e=$(basename $h .h); n=$(wc -l < $h)
  for k in 0 1 2 3 4 5 6 7 8 9; do if [ $n -ge $((k*100+100)) ] && [ ! -e rc/$e.$k.h ]; then sed -n "$((k*100+1)),$((k*100+100))p" $h | awk '$3!="-1"' > rc/$e.$k.h; fi; done; done
 ls rc/*.h | while read h; do b=$(basename $h .h); [ -e rc/$b.done ] || echo ${b%.*} ${b##*.}; done > todo
 [ -s todo ] || { [ -e run/hints.done ] && break; sleep 20; continue; }
 shuf todo | head -40 | xargs -P ${PP:-4} -L1 bash -c 'one $0 $1'
done; echo finished > rc.finished
