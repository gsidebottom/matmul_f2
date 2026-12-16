// mm2: the rank of the 2x2 matrix multiplication tensor <2,2,2> over F2, with the verified kernel alone.
//
// The kernel takes any target of 9 x 9 x 9 entries.  <2,2,2> goes into the upper left 2x2 block of the 3x3 matrices:
// entry (3i+j, 3j+k, 3k+i) is 1 for i, j, k < 2, and every other entry is 0.  A first factor is one of the 15 nonzero
// 2x2 matrices, the 9-bit vectors with bits 0, 1, 3 and 4 only.
//
// 1. For r = 1 to 6, refute_all (src/top.rs, verified) runs Kern::solve on every multiset of r first factors.  When
//    it returns true, no multiset has a completion: no nonzero b and c make (a, b, c) a decomposition of the target.
//    A second pass with Kern::solve counts the verdicts and the nodes.
// 2. For r = 7, Kern::solve runs on every multiset.  The verdict 3 gives a scheme, proved a decomposition by the
//    postcondition of solve; this driver also checks each scheme against the 729 entries of the target.
//
// This driver is not verified: it makes the lists of multisets.  The kernel's claims are per instance.
// usage: mm2 [--schemes]     --schemes prints every multiset of 7 that has a completion
use ckern_verified::kern::Kern;
use ckern_verified::target::Target;
use ckern_verified::top::refute_all;
use std::env;
use std::time::Instant;

fn multisets(mats: &[u16], r: usize) -> Vec<Vec<u16>> {
    // every nondecreasing sequence of r members of mats
    let mut out = Vec::new();
    let mut idx = vec![0usize; r];
    loop {
        out.push(idx.iter().map(|&i| mats[i]).collect());
        let mut p = r;
        while p > 0 && idx[p - 1] == mats.len() - 1 {
            p -= 1;
        }
        if p == 0 {
            break;
        }
        let v = idx[p - 1] + 1;
        for q in p - 1..r {
            idx[q] = v;
        }
    }
    out
}

fn scheme_ok(tt: &[u8], a: &[u16], b: &[u16], c: &[u16]) -> bool {
    for x in 0..9 {
        for y in 0..9 {
            for z in 0..9 {
                let mut s = 0u16;
                for l in 0..a.len() {
                    s ^= ((a[l] >> x) & 1) & ((b[l] >> y) & 1) & ((c[l] >> z) & 1);
                }
                if s as u8 != tt[x * 81 + y * 9 + z] {
                    return false;
                }
            }
        }
    }
    true
}

fn main() {
    let show = env::args().any(|a| a == "--schemes");
    let mut tt = vec![0u8; 729];
    for i in 0..2 {
        for j in 0..2 {
            for k in 0..2 {
                tt[(3 * i + j) * 81 + (3 * j + k) * 9 + 3 * k + i] = 1;
            }
        }
    }
    // the 15 nonzero 2x2 matrices: bit 0 = entry (0,0), bit 1 = (0,1), bit 3 = (1,0), bit 4 = (1,1)
    let mut mats: Vec<u16> = (1u16..16).map(|m| (m & 3) | ((m >> 2) << 3)).collect();
    mats.sort();
    let mut k = Kern::new(Target::new(&tt, 512, true));
    println!("target: <2,2,2> in the 2x2 block, {} entries equal to 1; first factors: the {} nonzero 2x2 matrices", tt.iter().filter(|&&e| e == 1).count(), mats.len());
    let mut all = 0usize;
    for r in 1..=6usize {
        let list = multisets(&mats, r);
        let t0 = Instant::now();
        let ok = refute_all(&mut k, &list);
        let secs = t0.elapsed().as_secs_f64();
        let mut verdicts = [0usize; 5];
        let mut nodes = 0u64;
        for inst in &list {
            let v = k.solve(inst);
            verdicts[v as usize] += 1;
            nodes += k.nodes;
        }
        all += list.len();
        println!(
            "r = {}: {} multisets; refute_all: {} ({:.3} s); verdicts: {} by the hyperplane count, {} by the root test, {} by the search, {} found, {} stopped; {} nodes",
            r,
            list.len(),
            ok,
            secs,
            verdicts[0],
            verdicts[1],
            verdicts[2],
            verdicts[3],
            verdicts[4],
            nodes
        );
    }
    println!("r <= 6: {} multisets in all", all);
    let list = multisets(&mats, 7);
    let t0 = Instant::now();
    let mut verdicts = [0usize; 5];
    let mut nodes = 0u64;
    let mut good = 0usize;
    let mut distinct = 0usize;
    let mut first: Option<(Vec<u16>, Vec<u16>, Vec<u16>, u64)> = None;
    let strassen: Vec<u16> = vec![1, 3, 9, 16, 17, 18, 24];
    let mut strassen_scheme: Option<(Vec<u16>, Vec<u16>, u64)> = None;
    for inst in &list {
        let v = k.solve(inst);
        verdicts[v as usize] += 1;
        nodes += k.nodes;
        if v == 3 {
            let ok = scheme_ok(&tt, &k.a, &k.sol_b, &k.sol_c);
            if ok {
                good += 1;
            }
            if inst.windows(2).all(|w| w[0] != w[1]) {
                distinct += 1;
            }
            if show {
                println!("  completion: a = {:?}", inst);
            }
            if first.is_none() {
                first = Some((k.a.clone(), k.sol_b.clone(), k.sol_c.clone(), k.nodes));
            }
            if *inst == strassen {
                strassen_scheme = Some((k.sol_b.clone(), k.sol_c.clone(), k.nodes));
            }
        }
    }
    println!(
        "r = 7: {} multisets; verdicts: {} by the hyperplane count, {} by the root test, {} by the search, {} found, {} stopped; {} nodes; {:.3} s",
        list.len(),
        verdicts[0],
        verdicts[1],
        verdicts[2],
        verdicts[3],
        verdicts[4],
        nodes,
        t0.elapsed().as_secs_f64()
    );
    println!("r = 7: {} of the {} schemes pass the check of the 729 entries; {} of them have 7 distinct first factors", good, verdicts[3], distinct);
    if let Some((a, b, c, n)) = first {
        println!("first scheme found ({} nodes): a = {:?} b = {:?} c = {:?}", n, a, b, c);
    }
    match strassen_scheme {
        Some((b, c, n)) => println!("Strassen's first factors {:?} ({} nodes): b = {:?} c = {:?}", strassen, n, b, c),
        None => println!("Strassen's first factors {:?}: no scheme", strassen),
    }
}
