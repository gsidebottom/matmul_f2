#!/usr/bin/env python3
"""make_probe.py: writes admis_probe.rs = ../admis/admis.rs with a probe of the rank-one phase.

The probe changes no decision of the search.  It adds:
  - per depth of the rank-one phase: the nodes, how many of them have a live list of at most L group elements
    (--handoff-live L, default 1: the identity alone, so that no child can fail the canonicity test), and the
    mean length of the live list.  A live list can only get shorter along a path;
  - the handoff nodes: the first node on a path whose live list has at most L elements; the nodes and sets
    below them;
  - --dump FILE [--dump-every N]: every Nth handoff node as a subproblem (elements still needed, candidates, rows
    with what is left of their capacity, the rank-one elements already chosen, the live group elements as
    permutations of the last word, the matrices chosen before the rank-one ones) with the nodes, the sets and
    the check value of the sets that this search counts below it.
Record of the dump, little-endian: u32 need, u32 rows, u64 candidates, u64 nodes, u64 sets, u64 chosen (rank-one
bits of the last word), u32 permutations, u32 P, u64 check value below the node, P x u16 the matrices of the set
of rank three and two in their order (padded with zeros to a multiple of 4), 64 x u16 the matrix of each bit of
the last word, then per row u64 mask, u64 capacity left, then per permutation 64 bytes (the image of each bit of
the last word; the identity is left out).  The check value of a set is admis's: FNV-1a over its 22 matrices in
the order of the search, summed over the sets.  usage: python3 make_probe.py   (run in this directory)"""
import os
here = os.path.dirname(os.path.abspath(__file__))
s = open(os.path.join(here, "../admis/admis.rs")).read()

def rep(old, new, count=1):
    global s
    assert s.count(old) == count, (s.count(old), old[:70])
    s = s.replace(old, new)

rep('// admis: an independent model', '// admis_probe: ../admis/admis.rs with a probe of the rank-one phase, written by make_probe.py; do not edit.\n// admis: an independent model')
rep('    include!("ckern_lib.rs");', '    include!("../admis/ckern_lib.rs");')
rep('    canon_mismatch: u64,\n}', '''    canon_mismatch: u64,
    tail_nodes: [u64; 24],  // probe: nodes of the rank-one phase, by depth
    tail_live1: [u64; 24],  // probe: those whose live list is the identity alone
    live_sum: [u64; 24],    // probe: total length of their live lists
    handoffs: [u64; 24],    // probe: first nodes on a path whose live list is the identity alone
    h_nodes: u64,           // probe: nodes at and below the handoff nodes (leaves not counted)
    h_leaves: u64,          // probe: sets below the handoff nodes
}''')
rep('canon_checks: 0, canon_mismatch: 0 }', 'canon_checks: 0, canon_mismatch: 0, tail_nodes: [0; 24], tail_live1: [0; 24], live_sum: [0; 24], handoffs: [0; 24], h_nodes: 0, h_leaves: 0 }')
rep('        self.canon_mismatch += o.canon_mismatch;\n', '''        self.canon_mismatch += o.canon_mismatch;
        for d in 0..24 {
            self.tail_nodes[d] += o.tail_nodes[d];
            self.tail_live1[d] += o.tail_live1[d];
            self.live_sum[d] += o.live_sum[d];
            self.handoffs[d] += o.handoffs[d];
        }
        self.h_nodes += o.h_nodes;
        self.h_leaves += o.h_leaves;
''')
rep('    ord: Vec<u32>,              // scratch: the rows of the child by saving, largest first\n}', '''    ord: Vec<u32>,              // scratch: the rows of the child by saving, largest first
    in_handoff: bool,           // probe: below a handoff node
    handoff_seen: u64,
    dump: Option<&'a std::sync::Mutex<std::io::BufWriter<fs::File>>>,
    dump_every: u64,
    handoff_live: usize,
}''')
rep('dual: false, sav: Vec::new(), ord: Vec::new() }', 'dual: false, sav: Vec::new(), ord: Vec::new(), in_handoff: false, handoff_seen: 0, dump: None, dump_every: 1, handoff_live: 1 }')
rep('''    if ok_type && self.k1 >= self.kmin && self.k1 <= self.kmax {
        self.st.leaves += 1;
''', '''    if ok_type && self.k1 >= self.kmin && self.k1 <= self.kmax {
        self.st.leaves += 1;
        if self.in_handoff {
            self.st.h_leaves += 1;
        }
''')
rep('''        self.st.act_sum[d] += self.tact[d].len() as u64;
        if self.split > 0 && d == self.split {
            self.jobs.push(self.set.clone());
            return;
        }
''', '''        self.st.act_sum[d] += self.tact[d].len() as u64;
        if self.split > 0 && d == self.split {
            self.jobs.push(self.set.clone());
            return;
        }
        // probe
        let ll = self.live[d].len();
        self.st.tail_nodes[d] += 1;
        self.st.live_sum[d] += ll as u64;
        if ll <= self.handoff_live {
            self.st.tail_live1[d] += 1;
        }
        let handoff_here = ll <= self.handoff_live && !self.in_handoff;
        let mut rec: Option<(Vec<(u64, u8)>, u64, u64, u64)> = None;
        if handoff_here {
            self.in_handoff = true;
            self.st.handoffs[d] += 1;
            self.handoff_seen += 1;
            if self.dump.is_some() && self.handoff_seen % self.dump_every == 0 {
                rec = Some((self.tact[d].clone(), self.st.nodes.iter().sum::<u64>(), self.st.leaves, self.st.hash));
            }
        }
        if self.in_handoff {
            self.st.h_nodes += 1;
        }
''')
rep('''            self.cand_at[d + 1] = [0, 0, 0, 0, 0, 0, 0, cu];
            self.dfs_tail(d + 1, cu);
            self.k1 -= 1;
            self.fm[7] &= !ubit;
            self.set.pop();
        }
    }
''', '''            self.cand_at[d + 1] = [0, 0, 0, 0, 0, 0, 0, cu];
            self.dfs_tail(d + 1, cu);
            self.k1 -= 1;
            self.fm[7] &= !ubit;
            self.set.pop();
        }
        // probe
        if handoff_here {
            self.in_handoff = false;
            if let Some((rows, n0, l0, h0)) = rec {
                if !STOP.load(std::sync::atomic::Ordering::Relaxed) {
                    let nodes = self.st.nodes.iter().sum::<u64>() - n0 + 1;
                    let leaves = self.st.leaves - l0;
                    let hash_below = self.st.hash.wrapping_sub(h0);
                    let mut w = self.dump.unwrap().lock().unwrap();
                    w.write_all(&((R22 - d) as u32).to_le_bytes()).unwrap();
                    w.write_all(&(rows.len() as u32).to_le_bytes()).unwrap();
                    w.write_all(&cand.to_le_bytes()).unwrap();
                    w.write_all(&nodes.to_le_bytes()).unwrap();
                    w.write_all(&leaves.to_le_bytes()).unwrap();
                    // the rank-one elements chosen above this node, and the live group elements on the last word
                    let mut perms: Vec<[u8; 64]> = Vec::new();
                    for &(g, _) in self.live[d].iter() {
                        let mut pm = [63u8; 64];
                        let mut ident = true;
                        for b in 0..63usize {
                            let im = self.md.gperm[g as usize * 512 + 448 + b] as usize;
                            if b >= 14 {
                                assert!(im >= 462, "a group element moves a rank-one matrix out of its class");
                                pm[b] = (im - 448) as u8;
                                ident &= im == 448 + b;
                            } else {
                                pm[b] = b as u8;
                            }
                        }
                        if !ident {
                            perms.push(pm);
                        }
                    }
                    // bits 0..13 of the last word are matrices of rank two: the live elements keep that part of the set
                    w.write_all(&(self.fm[7] & !0x3FFFu64).to_le_bytes()).unwrap();
                    w.write_all(&(perms.len() as u32).to_le_bytes()).unwrap();
                    // the matrices of the set before its rank-one part (positions below 462), in the order of the search
                    let pre: Vec<u16> = self.set.iter().filter(|&&x| (x as usize) < 462).map(|&x| self.md.elem[x as usize]).collect();
                    w.write_all(&(pre.len() as u32).to_le_bytes()).unwrap();
                    w.write_all(&hash_below.to_le_bytes()).unwrap();
                    let mut padded = pre.clone();
                    while padded.len() % 4 != 0 {
                        padded.push(0);
                    }
                    for v in padded.iter() {
                        w.write_all(&v.to_le_bytes()).unwrap();
                    }
                    for b in 0..64usize {
                        let v: u16 = if 448 + b < 511 { self.md.elem[448 + b] } else { 0 };
                        w.write_all(&v.to_le_bytes()).unwrap();
                    }
                    for &(m, res) in rows.iter() {
                        w.write_all(&m.to_le_bytes()).unwrap();
                        w.write_all(&(res as u64).to_le_bytes()).unwrap();
                    }
                    for pm in perms.iter() {
                        w.write_all(pm).unwrap();
                    }
                }
            }
        }
    }
''')
rep('    let mut job_file: Option<String> = None;\n', '''    let mut job_file: Option<String> = None;
    let mut dump_file: Option<String> = None;
    let mut dump_every = 1u64;
    let mut handoff_live = 1usize;
''')
rep('            "--job-stats" => { i += 1; job_file = Some(args[i].clone()); }\n', '''            "--job-stats" => { i += 1; job_file = Some(args[i].clone()); }
            "--dump" => { i += 1; dump_file = Some(args[i].clone()); }
            "--dump-every" => { i += 1; dump_every = args[i].parse().unwrap(); }
            "--handoff-live" => { i += 1; handoff_live = args[i].parse().unwrap(); }
''')
rep('''        let next = std::sync::atomic::AtomicUsize::new(0);
        // per job: index, nodes, leaves, finals, seconds on its thread, finished
''', '''        let next = std::sync::atomic::AtomicUsize::new(0);
        let dump_w = dump_file.as_ref().map(|f| std::sync::Mutex::new(std::io::BufWriter::new(fs::File::create(f).unwrap())));
        // per job: index, nodes, leaves, finals, seconds on its thread, finished
''')
rep('                    let extrar = &extra;\n', '                    let extrar = &extra;\n                    let dumpr = &dump_w;\n')
rep('                        s.dual2 = dual2;\n', '                        s.dual2 = dual2;\n                        s.dump = dumpr.as_ref();\n                        s.dump_every = dump_every.max(1);\n                        s.handoff_live = handoff_live;\n')
rep('''        if check_canon > 0 {
            println!("canonicity cross-checks against the definition''', '''        if let Some(w) = &dump_w {
            w.lock().unwrap().flush().unwrap();
        }
        println!("probe, rank-one phase by depth: nodes | share whose live list has at most {} elements | mean live list | handoff nodes", handoff_live);
        let (mut tn, mut hn) = (0u64, 0u64);
        for d in 0..=R22 {
            if total.tail_nodes[d] > 0 {
                println!("  probe {:>2}: {:>13} | {:>6.2}% | {:>8.2} | {:>12}", d, total.tail_nodes[d], 100.0 * total.tail_live1[d] as f64 / total.tail_nodes[d] as f64, total.live_sum[d] as f64 / total.tail_nodes[d] as f64, total.handoffs[d]);
                tn += total.tail_nodes[d];
                hn += total.handoffs[d];
            }
        }
        println!("probe: {} nodes of the rank-one phase above the leaves; {} handoff nodes; {} nodes at and below them ({:.2}%); {} of the {} sets below them ({:.2}%)", tn, hn, total.h_nodes, 100.0 * total.h_nodes as f64 / tn.max(1) as f64, total.h_leaves, total.leaves, 100.0 * total.h_leaves as f64 / total.leaves.max(1) as f64);
        if check_canon > 0 {
            println!("canonicity cross-checks against the definition''')
open(os.path.join(here, "admis_probe.rs"), "w").write(s)
print("admis_probe.rs written:", len(s), "bytes")
