from pathlib import Path
s=Path('pruned.c').read_text()
s="#ifndef VECTOR\n#error Use -DVECTOR for a rule variant\n#endif\n"+s
gates='a^=b&c; d^=a|b; b^=c&d; c^=d|a;'
assert s.count(gates)==4
for k in range(4):
 Path('rule%d.c'%k).write_text(s.replace(gates,' '.join(gates.split()[:k])))
