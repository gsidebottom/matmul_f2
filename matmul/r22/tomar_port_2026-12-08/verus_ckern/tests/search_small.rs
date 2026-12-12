// Runs of the verified reduced search (pilot 2), compiled by cargo with the proofs erased.  The targets are small
// sums of rank-one tensors, so the search, which tries every pair (b, c) for each term, ends in seconds.

use ckern_verified::search::dfs;

/// The target of a list of terms (a, b, c): row y of slice x is the sum of c over the terms with bit x of a and
/// bit y of b.
fn target_of(terms: &[(u16, u16, u16)]) -> Vec<u16> {
    let mut ts = vec![0u16; 81];
    for &(a, b, c) in terms {
        for x in 0..9 {
            for y in 0..9 {
                if (a >> x) & 1 == 1 && (b >> y) & 1 == 1 {
                    ts[9 * x + y] ^= c;
                }
            }
        }
    }
    ts
}

/// The residuals before any term: T(X) for every functional X.
fn residuals(ts: &[u16]) -> Vec<[u16; 9]> {
    let mut res = vec![[0u16; 9]; 512];
    for xx in 1..512usize {
        for y in 0..9 {
            let mut v = 0u16;
            for x in 0..9 {
                if (xx >> x) & 1 == 1 {
                    v ^= ts[9 * x + y];
                }
            }
            res[xx][y] = v;
        }
    }
    res
}

fn run(ts: &Vec<u16>, a: &[u16]) -> (bool, Vec<u16>, Vec<u16>) {
    let r = a.len();
    let a = a.to_vec();
    let mut b = vec![0u16; r];
    let mut c = vec![0u16; r];
    let mut res = residuals(ts);
    let found = dfs(ts, &a, r, 0, &mut b, &mut c, &mut res);
    (found, b, c)
}

#[test]
fn two_terms_are_found() {
    let ts = target_of(&[(1, 1, 1), (2, 2, 2)]);
    let (found, b, c) = run(&ts, &[1, 2]);
    assert!(found);
    let terms: Vec<(u16, u16, u16)> = vec![(1, b[0], c[0]), (2, b[1], c[1])];
    assert_eq!(target_of(&terms), ts, "the terms found must give the target");
}

#[test]
fn one_term_is_refuted() {
    let ts = target_of(&[(1, 1, 1), (2, 2, 2)]);
    assert!(!run(&ts, &[1]).0);
}

#[test]
fn two_terms_on_one_slice_are_refuted() {
    let ts = target_of(&[(1, 1, 1), (2, 2, 2)]);
    assert!(!run(&ts, &[1, 1]).0);
}
