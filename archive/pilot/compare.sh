set -e
for seed in {101..120}; do
case $((seed%4)) in
0) order="arm64 vec64 pruned vpruned";;
1) order="vec64 arm64 vpruned pruned";;
2) order="pruned vpruned arm64 vec64";;
3) order="vpruned pruned vec64 arm64";;
esac
for name in $order; do
 ./$name $seed $name.results >> $name.fresh
done
for name in vec64 pruned vpruned; do cmp arm64.results $name.results ; done
done
