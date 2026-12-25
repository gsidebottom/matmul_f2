//! sym_tab: builds the verified tables of GL4 (src/ksym.rs) and prints their sizes, and for a class of Tomar's
//! table the result of the check that every element keeps its quotient target.
//!
//!   sym_tab [SEEDED_TSV CLASS]
#![forbid(unsafe_code)]

use mm334_verified::ksym::{Gl4, KRoot};
use mm334_verified::ktab::KTab;
use mm334_verified::quo::{quot_functionals, quot_rows};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let t0 = std::time::Instant::now();
    let sy = Gl4::new().expect("the tables fit their bounds");
    let t1 = t0.elapsed().as_secs_f64();
    let mut stab15 = Vec::new();
    for &b in sy.omin.iter() {
        stab15.push(sy.stab_off[b as usize + 1] - sy.stab_off[b as usize]);
    }
    let cbits: Vec<u32> = sy.cmin.iter().map(|m| m.iter().map(|w| w.count_ones()).sum()).collect();
    println!("elements {} fixing pairs {} omin {:?}", sy.gb.len(), sy.stab_g.len(), sy.omin);
    println!("stabilizer sizes of omin {:?}", stab15);
    println!("third factors kept per omin {:?}", cbits);
    println!("table seconds {:.2}", t1);
    if args.len() == 3 {
        let class: usize = args[2].parse().unwrap();
        let mut basis: Option<Vec<u16>> = None;
        for ln in std::fs::read_to_string(&args[1]).expect("the seeded table").lines().skip(1) {
            let f: Vec<&str> = ln.split('\t').collect();
            if f[0].parse::<usize>().unwrap() == class {
                basis = Some(f[2].split(',').filter(|s| !s.is_empty()).map(|s| s.parse().unwrap()).collect());
            }
        }
        let basis = basis.expect("the class is in the table");
        let (fx, k) = quot_functionals(&basis);
        let rows = quot_rows(&fx, k);
        let tb = KTab::new(rows, 1usize << k);
        let t2 = std::time::Instant::now();
        let rt = KRoot::new(&tb, &sy);
        println!("class {} functionals {} target kept by every element: {} seconds {:.2}", class, k, rt.is_some(), t2.elapsed().as_secs_f64());
        if let Some(rt) = rt {
            let nocol: usize = rt.xcol.iter().skip(1).map(|r| r[..sy.omin.len()].iter().filter(|&&v| v == 0xffff).count()).sum();
            println!("pairs (X, b) without a vector x: {} of {}", nocol, (tb.xl - 1) * sy.omin.len());
        }
    }
}
