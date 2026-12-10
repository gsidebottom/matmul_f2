#!/bin/bash
# gate.sh: ckern against leafreasons_v5 (his tsolve4, reimplemented and gated on it) per instance: verdict and nodes
S=/private/tmp/claude-501/-Users-greg-projects-and-i-try/fdf9efe8-cc23-466a-af28-b22f9fdc339a/scratchpad/tomar
K=$S/kernel; L=$S/leafreasons
cmp1() { # name file opts
  name=$1; f=$2; shift 2
  ( LR_THREADS=10 /usr/bin/time -l $L/leafreasons_v5 "$@" --nodes-out $K/g_$name.ref $f > $K/g_$name.lr.out 2>&1 )
  ( CKERN_THREADS=10 /usr/bin/time -l $K/ckern "$@" --nodes-out $K/g_$name.ck $f > $K/g_$name.ck.out 2>&1 )
  lr=$(grep " user" $K/g_$name.lr.out | awk '{print $3}'); ck=$(grep " user" $K/g_$name.ck.out | awk '{print $3}')
  paste -d' ' $K/g_$name.ref $K/g_$name.ck | awk -v n="$name" -v lr="$lr" -v ck="$ck" '{t++; v1=$1; n1=$2; i=3; if($3=="hp"||$3=="rz"){i=4} if($i=="hp"||$i=="rz"){i++} v2=$i; n2=$(i+1); if(v1!=v2) dv++; else if(v1=="UNSAT" && n1!=n2) dn++; if(v1=="UNSAT") {u++; s+=n1} if(v1=="SAT") sat++; if(v1=="ABORT") ab++}
    END{printf "%-22s %7d instances: UNSAT %d (%d nodes), SAT %d, over the limit %d | verdicts differing %d, UNSAT node counts differing %d | CPU-s: reference %s, ckern %s (x%.1f)\n", n, t, u, s, sat+0, ab+0, dv+0, dn+0, lr, ck, (ck>0)?lr/ck:0}'
}
head -50000 $L/c485/leaves_j49.txt > $K/c485_50k.txt
cmp1 class485_line $K/c485_50k.txt --E 20,10
cmp1 cap436_hard $L/c436/leaves_two_jobs.txt --E 1,34,80 --maxnodes 300000
cmp1 point $S/point/point_leaves_30k.txt --E 1
cmp1 full_tensor $S/admis/strata_head_30k.txt
echo DONE
