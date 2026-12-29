set -e
for n in 64 128 256; do
for m in arm vec; do
flags=
if test "$m" = vec; then flags=-DVECTOR; fi
clang -O3 -mcpu=native -Wall -Wextra -fblocks -DEDGE=$n $flags scaling.c -o $m$n
done
done
