// ipenum_v: the verified search of src/ip_search.rs on an IP file in Tomar's format, for runs against
// ../classes/ipenum.rs.  The model is built here with ipenum's load_model (copied: the elements, the rows that can
// bind, the group on the elements); stage 4 of PLAN_ipenum.md verifies that part.  The search has ipenum's canonicity
// test (stage 3), so its counts must equal ipenum's on the same IP.
// usage: ipenum_v IPFILE [--order FILE]
// output: the nodes and leaves of the search, and its time.
use ckern_verified::ip_bits::M256;
use ckern_verified::ip_canon::IpCanon;
use ckern_verified::ip_search::IpSearch;
use ckern_verified::ip_spec::{IpModel, NONE};
use std::collections::HashMap;
use std::env;
use std::fs;
use std::time::Instant;

fn parse_ints<T: std::str::FromStr>(s: &str) -> Vec<T> {
    s.split(|c: char| c.is_whitespace() || c == ',').filter(|t| !t.is_empty()).filter_map(|t| t.parse::<T>().ok()).collect()
}

fn m_set(m: &mut M256, i: usize) {
    m[i >> 6] |= 1u64 << (i & 63);
}

// ipenum's load_model (../classes/ipenum.rs), with masks of 256 elements
fn load_model(path: &str, order_file: &Option<String>) -> IpModel {
    let txt = fs::read_to_string(path).expect("cannot read the IP file");
    let mut it = txt.lines();
    let head: Vec<&str> = it.next().unwrap().split_whitespace().collect();
    assert!(head.len() == 4 && head[0] == "R" && head[2] == "N", "first line must be: R <size> N <labels>");
    let r: usize = head[1].parse().unwrap();
    let nl: usize = head[3].parse().unwrap();
    let vecs: Vec<u32> = parse_ints(it.next().unwrap());
    assert_eq!(vecs.len(), nl);
    let mut ub: Vec<i64> = vec![r as i64; nl];
    let mut raw_rows: Vec<(Vec<u16>, i64)> = Vec::new();
    let mut perms: Vec<Vec<u16>> = Vec::new();
    while let Some(line) = it.next() {
        if line.starts_with("C ") {
            let v: Vec<i64> = parse_ints(&line[2..]);
            let (cap, n) = (v[1], v[2] as usize);
            assert_eq!(v.len(), 3 + n);
            if n == 1 {
                let l = v[3] as usize;
                ub[l] = ub[l].min(cap.max(0));
            } else {
                raw_rows.push((v[3..].iter().map(|&x| x as u16).collect(), cap));
            }
        } else if line.starts_with("G ") {
            let ng_file: usize = line[2..].trim().parse().unwrap();
            for _ in 0..ng_file {
                let p: Vec<u16> = parse_ints(it.next().unwrap());
                assert_eq!(p.len(), nl);
                perms.push(p);
            }
            break;
        } else if !line.trim().is_empty() {
            panic!("unknown line in the IP file");
        }
    }
    for (ls, cap) in raw_rows.iter() {
        assert!(*cap >= 0, "a row with a negative capacity: the IP has no solution");
        for &l in ls.iter() {
            ub[l as usize] = ub[l as usize].min(*cap);
        }
    }
    let ub: Vec<u8> = ub.iter().map(|&x| x.min(255) as u8).collect();
    let order: Vec<usize> = if let Some(f) = order_file {
        let o: Vec<usize> = parse_ints(&fs::read_to_string(f).expect("cannot read the order file"));
        assert_eq!(o.len(), nl, "the order file must list every label");
        o
    } else {
        (0..nl).collect()
    };
    let mut elab: Vec<u16> = Vec::new();
    let mut first: M256 = [0; 4];
    let mut next: Vec<u16> = Vec::new();
    let mut elem_of: Vec<usize> = vec![usize::MAX; nl];
    for &l in order.iter() {
        for c in 0..ub[l] as usize {
            let e = elab.len();
            assert!(e < 256, "more than 256 copies");
            if c == 0 {
                elem_of[l] = e;
                m_set(&mut first, e);
            }
            elab.push(l as u16);
            next.push(if c + 1 < ub[l] as usize { (e + 1) as u16 } else { NONE });
        }
    }
    let nx = elab.len();
    let mut rows: Vec<M256> = Vec::new();
    let mut cap: Vec<u8> = Vec::new();
    for (ls, c) in raw_rows.iter() {
        let mut m: M256 = [0; 4];
        let mut tot = 0i64;
        for &l in ls.iter() {
            let l = l as usize;
            for k in 0..ub[l] as usize {
                m_set(&mut m, elem_of[l] + k);
                tot += 1;
            }
        }
        if tot <= *c || *c >= r as i64 {
            continue;
        }
        rows.push(m);
        cap.push(*c as u8);
    }
    let mut seen: HashMap<Vec<u16>, ()> = HashMap::new();
    let mut gperm: Vec<u16> = Vec::new();
    let mut ng = 0usize;
    for p in perms.iter() {
        let mut q: Vec<u16> = vec![0; nx];
        let mut ident = true;
        for e in 0..nx {
            let l = elab[e] as usize;
            let k = e - elem_of[l];
            let img = elem_of[p[l] as usize] + k;
            q[e] = img as u16;
            if img != e {
                ident = false;
            }
        }
        if ident || seen.contains_key(&q) {
            continue;
        }
        seen.insert(q.clone(), ());
        gperm.extend(q);
        ng += 1;
    }
    let mut gsuf: Vec<u16> = vec![NONE; ng * nx];
    for g in 0..ng {
        let mut best = NONE;
        for e in (0..nx).rev() {
            gsuf[g * nx + e] = best;
            best = best.min(gperm[g * nx + e]);
        }
    }
    let mut above: Vec<M256> = Vec::with_capacity(nx);
    for u in 0..nx {
        let mut m: M256 = [0; 4];
        for x in u + 1..nx {
            m_set(&mut m, x);
        }
        above.push(m);
    }
    let mut pool0: M256 = [0; 4];
    for e in 0..nx {
        m_set(&mut pool0, e);
    }
    IpModel { r, nx, first, next, rows, cap, ng, gperm, gsuf, above, pool0 }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mut order: Option<String> = None;
    let mut ip: Option<String> = None;
    let mut i = 1;
    while i < args.len() {
        if args[i] == "--order" {
            i += 1;
            order = Some(args[i].clone());
        } else {
            ip = Some(args[i].clone());
        }
        i += 1;
    }
    let md = load_model(&ip.expect("no IP file"), &order);
    println!("model: r {}, {} elements, {} rows that can bind, {} group elements", md.r, md.nx, md.rows.len(), md.ng);
    let t0 = Instant::now();
    let mut s = IpSearch::new(&md);
    let mut cn = IpCanon::new(&md);
    s.dfs(&md, &mut cn, 0);
    println!("verified search: nodes {} leaves {} in {:.3} s", s.nodes, s.nleaves, t0.elapsed().as_secs_f64());
}
