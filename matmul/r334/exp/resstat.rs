// resstat FILE [SLOW_OUT [MIN_SECONDS]]: totals of a result file of csolve ("VERDICT leafN: cosets| nodes N time Ts"):
// lines and node sums by verdict, the times by decade, and the lines of MIN_SECONDS or more (default 10) to SLOW_OUT.
use std::io::{Read, Write};
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let mut f = std::fs::File::open(&a[1]).unwrap();
    let mut slow: Option<std::io::BufWriter<std::fs::File>> = a.get(2).map(|p| std::io::BufWriter::new(std::fs::File::create(p).unwrap()));
    let minsec: f64 = a.get(3).map(|s| s.parse().unwrap()).unwrap_or(10.0);
    let mut buf = vec![0u8; 1 << 24]; let mut have = 0usize;
    let (mut lines, mut bad) = (0u64, 0u64);
    let mut by: std::collections::BTreeMap<Vec<u8>, (u64, u64, f64)> = Default::default();
    let mut hist = [(0u64, 0u64, 0f64); 9];           // by decade of the time: < 1 ms, < 10 ms, ... >= 1000 s
    let (mut maxt, mut maxn) = (0f64, 0u64);
    let mut last_leaf = 0u64;
    loop {
        let n = f.read(&mut buf[have..]).unwrap();
        if n == 0 { break; }
        have += n;
        let mut start = 0usize;
        while let Some(p) = buf[start..have].iter().position(|&c| c == b'\n') {
            let ln = &buf[start..start + p]; start += p + 1;
            lines += 1;
            // from the end: "time Ts", "nodes N"
            let ok = (|| -> Option<(u64, f64)> {
                let s = std::str::from_utf8(ln).ok()?;
                let i = s.rfind(" time ")?; let t: f64 = s[i + 6..].trim_end_matches('s').parse().ok()?;
                let j = s[..i].rfind(" nodes ")?; let nd: u64 = s[j + 7..i].parse().ok()?;
                Some((nd, t)) })();
            match ok {
                None => { bad += 1; }
                Some((nd, t)) => {
                    let sp = ln.iter().position(|&c| c == b' ').unwrap_or(ln.len());
                    let e = by.entry(ln[..sp].to_vec()).or_insert((0, 0, 0.0)); e.0 += 1; e.1 += nd; e.2 += t;
                    let d = if t < 0.001 { 0 } else if t < 0.01 { 1 } else if t < 0.1 { 2 } else if t < 1.0 { 3 } else if t < 10.0 { 4 } else if t < 100.0 { 5 } else if t < 1000.0 { 6 } else { 7 };
                    hist[d].0 += 1; hist[d].1 += nd; hist[d].2 += t;
                    if t > maxt { maxt = t; } if nd > maxn { maxn = nd; }
                    if t >= minsec { if let Some(w) = slow.as_mut() { w.write_all(ln).unwrap(); w.write_all(b"\n").unwrap(); } }
                    if let Some(c) = ln.iter().position(|&c| c == b':') { if let Ok(s) = std::str::from_utf8(&ln[sp + 1..c]) { if let Some(x) = s.strip_prefix("leaf") { if let Ok(v) = x.parse::<u64>() { last_leaf = v; } } } }
                }
            }
        }
        buf.copy_within(start..have, 0); have -= start;
    }
    println!("lines {}, of another form {}, a part line at the end of {} bytes, last leaf index {}", lines, bad, have, last_leaf);
    let (mut tn, mut tt) = (0u64, 0f64);
    for (k, v) in by.iter() { println!("{}: {} leaves, {} nodes, {:.1} s", String::from_utf8_lossy(k), v.0, v.1, v.2); tn += v.1; tt += v.2; }
    println!("all: {} nodes, {:.1} s summed over the leaves ({:.2} CPU-hours); largest leaf: {:.1} s, {} nodes", tn, tt, tt / 3600.0, maxt, maxn);
    let name = ["< 1 ms", "1 to 10 ms", "10 to 100 ms", "0.1 to 1 s", "1 to 10 s", "10 to 100 s", "100 to 1000 s", ">= 1000 s"];
    for d in 0..8 { if hist[d].0 > 0 { println!("  {:>14}: {:>11} leaves, {:>14} nodes, {:>10.1} s ({:.1}% of the time)", name[d], hist[d].0, hist[d].1, hist[d].2, hist[d].2 / tt * 100.0); } }
}
