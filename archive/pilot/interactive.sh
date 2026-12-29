set -e
clang -O3 -fblocks -mcpu=native -DLEN=352 -DAGE=33 short.c -o short
clang -O3 -fblocks -mcpu=native -DLEN=352 -DAGE=33 triple.c -o triple
clang -O3 -fblocks -mcpu=native -DLEN=352 -DAGE=33 -DVECTOR short.c -o shortc
for seed in {141..160}; do
case $((seed%3)) in
0) order="short shortc triple";;
1) order="triple short shortc";;
2) order="shortc triple short";;
esac
for name in $order; do
 ./$name $seed $name.results >> $name.timing
done
cmp short.results shortc.results
cmp triple.results shortc.results
done
