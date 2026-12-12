# Make free variables for fuzzing (fuzz.sh, FREE=1): copy a QDIMACS formula,
# dropping about a third of its prefix variables (at least one) from the
# prefix; they stay in the matrix and become free. Blocks left empty are
# removed, and adjacent blocks of the same type that this creates are merged.
# Comment lines are dropped.
#
# Usage: free.py IN.qdimacs OUT.qdimacs SEED
import random, sys
src, dst, seed = sys.argv[1], sys.argv[2], int(sys.argv[3])
rnd = random.Random(seed)
lines = open(src).read().split('\n')
pre = [l for l in lines if l[:2] in ('a ', 'e ')]
rest = [l for l in lines if l[:2] not in ('a ', 'e ')]
blocks = [(l[0], l.split()[1:-1]) for l in pre]
allv = [v for _, vs in blocks for v in vs]
drop = set(rnd.sample(allv, max(1, len(allv) // 3)))
out = []
for q, vs in blocks:
    vs = [v for v in vs if v not in drop]
    if not vs:
        continue
    if out and out[-1][0] == q:
        out[-1][1].extend(vs)
    else:
        out.append((q, vs))
p = [l for l in rest if l.startswith('p ')]
body = [l for l in rest if l.strip() and not l.startswith('p ') and not l.startswith('c')]
with open(dst, 'w') as f:
    f.write('\n'.join(p + ['%s %s 0' % (q, ' '.join(vs)) for q, vs in out] + body) + '\n')
