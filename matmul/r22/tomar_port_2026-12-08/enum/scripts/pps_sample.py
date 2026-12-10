# pps_sample.py STATEFILE TARGET_NODES SEED OUT: draw jobs with probability proportional to their node count
# (with replacement, duplicates dropped) until the drawn jobs' reference nodes reach TARGET_NODES.
# Prints the sample's reference totals.  A size-proportional sample makes the mean of (cpu_j / nodes_j) an unbiased
# estimate of total cpu / total nodes; with few duplicates the ratio of the sample's sums is close to it.
import sys, random, bisect
st, target, seed, out = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
jobs = []
for l in open(st):
    a = l.split()
    if len(a) >= 3 and int(a[1]) > 0: jobs.append((int(a[0]), int(a[1]), int(a[2])))
cum = []; s = 0
for j in jobs: s += j[1]; cum.append(s)
rng = random.Random(seed); pick = {}; tot = 0; draws = 0
while tot < target and len(pick) < len(jobs):
    k = bisect.bisect_right(cum, rng.random() * s); draws += 1
    if jobs[k][0] not in pick: pick[jobs[k][0]] = jobs[k]; tot += jobs[k][1]
with open(out, 'w') as f:
    for ix in sorted(pick): f.write('%d\n' % ix)
with open(out + '.ref', 'w') as f:
    for ix in sorted(pick): f.write('%d %d %d\n' % pick[ix])
print('population: %d jobs, %d nodes; sample: %d jobs (%d draws), %d nodes, %d leaves; largest %d' % (len(jobs), s, len(pick), draws, tot, sum(p[2] for p in pick.values()), max(p[1] for p in pick.values())))
