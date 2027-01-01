cd /home/user/l; D=/home/user/qeccert/reference/dataset
one() { h=$1; b=$(basename $h .h); e=${b%.*}; [ -e r7/$b.done ] || { ./recheck.run $D/$e/model.dem $D/$e/detection_events.b8 $h > r7/$b.txt 2>r7/$b.err && touch r7/$b.done; }; }
export -f one; export D
for h in run7/*.h hard/*.h; do e=$(basename $h .h); t=$(dirname $h); awk '$3!="-1"' $h | split -l 5 -d -a 2 --additional-suffix=.h - r7/$e.$t; done
ls r7/*.h | xargs -P 4 -I{} bash -c 'one {}'
touch r7/finished
