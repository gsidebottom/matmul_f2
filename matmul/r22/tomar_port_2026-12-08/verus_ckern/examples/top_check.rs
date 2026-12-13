// top_check: run-time controls of src/top.rs on the target <3,3,3> as ckern builds it.
// 1. check_mm3 accepts ckern's 729 entries of <3,3,3>, and refuses them with any one entry changed.
// 2. refute_all_mm3 accepts the 23 sets of 22 of Laderman's first factors (no completion), and refuses Laderman's 23
//    first factors (they have a completion, Laderman's scheme).
// 3. Kern::solve finds a scheme for Laderman's 23 first factors, and the scheme passes the check of the 729 entries.
// usage: top_check LA_DROP22 LA_R23   (the instance files of ../kernel/runs/scheme_print_2026-12-12)
use ckern_verified::kern::Kern;
use ckern_verified::target::Target;
use ckern_verified::top::{check_mm3, refute_all_mm3};
use std::env;
use std::fs;

fn parse_ints(line: &str) -> Vec<i64> {
    let body = match line.find(':') {
        Some(p) => &line[p + 1..],
        None => line,
    };
    body.split(|c: char| c.is_whitespace() || c == ',').filter(|t| !t.is_empty()).filter_map(|t| t.parse::<i64>().ok()).collect()
}

fn read_insts(path: &str) -> Vec<Vec<u16>> {
    fs::read_to_string(path)
        .expect("cannot read the instances")
        .lines()
        .map(parse_ints)
        .filter(|v| !v.is_empty())
        .map(|v| v.iter().map(|&x| (x as u16) & 511).collect())
        .collect()
}

fn main() {
    let args: Vec<String> = env::args().collect();
    // ckern's target <3,3,3> (../kernel/ckern.rs, main): entry (3i+j, 3j+k, 3k+i) is 1
    let mut tt = vec![0u8; 729];
    for i3 in 0..3 {
        for j in 0..3 {
            for k in 0..3 {
                tt[(3 * i3 + j) * 81 + (3 * j + k) * 9 + 3 * k + i3] = 1;
            }
        }
    }
    let ok = check_mm3(&tt);
    let mut refused = 0;
    for p in 0..729 {
        let mut t2 = tt.clone();
        t2[p] ^= 1;
        if !check_mm3(&t2) {
            refused += 1;
        }
    }
    println!("check_mm3: ckern's <3,3,3> {}; with one entry changed: refused {} of 729", ok, refused);
    let drop22 = read_insts(&args[1]);
    let r23 = read_insts(&args[2]);
    let a = refute_all_mm3(&tt, &drop22);
    let b = refute_all_mm3(&tt, &r23);
    println!(
        "refute_all_mm3: {} sets of 22 of Laderman's first factors: {}; Laderman's {} first factors: {}",
        drop22.len(),
        a,
        r23[0].len(),
        b
    );
    let mut k = Kern::new(Target::new(&tt, 512, true));
    let v = k.solve(&r23[0]);
    let mut good = true;
    for x in 0..9 {
        for y in 0..9 {
            for z in 0..9 {
                let mut s = 0u16;
                for l in 0..k.a.len() {
                    s ^= ((k.a[l] >> x) & 1) & ((k.sol_b[l] >> y) & 1) & ((k.sol_c[l] >> z) & 1);
                }
                if s as u8 != tt[x * 81 + y * 9 + z] {
                    good = false;
                }
            }
        }
    }
    println!("solve on Laderman's first factors: verdict {} (3 = found), {} nodes; the scheme passes the check of the 729 entries: {}", v, k.nodes, good);
}
