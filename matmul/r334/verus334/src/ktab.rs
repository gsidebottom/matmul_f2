//! The tables of a target (stage S2 of PLAN_334.md): `Class` of ../ccore.rs without its symmetry tables, which
//! ksym.rs adds.  For every functional X below xl: the matrix T(X) by rows and by columns, its information (the
//! echelon families and the kernels, info.rs) and its rank; and for every first factor v below xl the functionals X
//! with v . X = 1.  From target.rs of the <3,3,3> crate; the sets of 512 vectors of that kernel are gone.

use vstd::prelude::*;
use crate::linalg::*;
use crate::info::*;
use crate::quo::dot_exec;
#[cfg(verus_keep_ghost)]
use crate::tensor::{dot, dotn, tx, tcol};
#[cfg(verus_keep_ghost)]
use crate::rank2::lemma_rank_theorem;

verus! {


/// Row y of T(X): the sum of the rows y of the slices in X.
fn t_row(srow: &Vec<u16>, x: u16, y: usize, Ghost(ts): Ghost<Seq<u16>>) -> (row: u16)
    requires
        srow@ == ts,
        ts.len() == 108,
        forall|i: int| 0 <= i < 108 ==> #[trigger] ts[i] < 4096,
        y < 12,
    ensures
        row == tx(ts, x, y as int),
        row < 4096,
{
    let mut acc: u16 = 0;
    for xb in 0..9usize
        invariant
            srow@ == ts,
            ts.len() == 108,
            y < 12,
            acc == comb(tcol(ts, y as int), x, xb as int),
    {
        let ghost a0 = acc;
        if (x >> (xb as u16)) & 1 == 1 {
            acc = acc ^ srow[12 * xb + y];
        } else {
            proof {
                assert(a0 ^ 0u16 == a0) by (bit_vector);
            }
        }
        proof {
            assert(tcol(ts, y as int)[xb as int] == ts[12 * xb + y]);
        }
    }
    proof {
        assert forall|j: int| 0 <= j < 9 implies #[trigger] tcol(ts, y as int)[j] < 4096 by {
            assert(tcol(ts, y as int)[j] == ts[12 * j + y]);
        }
        lemma_comb_lt4096(tcol(ts, y as int), x, 9);
    }
    acc
}

/// The columns of a 12 x 12 matrix given by its rows.
fn transpose12(r12: &[u16; 12]) -> (c12: [u16; 12])
    requires
        forall|j: int| 0 <= j < 12 ==> #[trigger] r12[j] < 4096,
    ensures
        transposed(r12@, c12@),
        forall|j: int| 0 <= j < 12 ==> #[trigger] c12[j] < 4096,
{
    let mut c12 = [0u16; 12];
    for z in 0..12usize
        invariant
            forall|z2: int, y: int| 0 <= z2 < z && 0 <= y < 12 ==> #[trigger] bit(c12[z2], y) == bit(r12[y], z2),
            forall|z2: int| 0 <= z2 < z ==> #[trigger] c12[z2] < 4096,
    {
        let mut col: u16 = 0;
        proof {
            assert((0u16 >> 0u16) == 0u16) by (bit_vector);
        }
        for y in 0..12usize
            invariant
                z < 12,
                (col >> (y as u16)) == 0u16,
                forall|y2: int| 0 <= y2 < y ==> #[trigger] bit(col, y2) == bit(r12[y2], z as int),
        {
            let ghost col0 = col;
            let yy = y as u16;
            let on = (r12[y] >> (z as u16)) & 1 == 1;
            proof {
                let v: u16 = if on { 1u16 } else { 0u16 };
                assert forall|y2: int| 0 <= y2 < y + 1 implies #[trigger] bit(col0 | (v << yy), y2) == (if y2 == y {
                    on
                } else {
                    bit(col0, y2)
                }) by {
                    let t2 = y2 as u16;
                    assert(v <= 1u16 && yy < 12u16 && t2 <= yy && (col0 >> yy) == 0u16 ==> ((((col0 | (v << yy)) >> t2)
                        & 1u16 == 1u16) == (if t2 == yy { v == 1u16 } else { ((col0 >> t2) & 1u16) == 1u16 }))) by (bit_vector);
                }
                let y1 = (yy + 1) as u16;
                assert(v <= 1u16 && yy < 12u16 && y1 == yy + 1 && (col0 >> yy) == 0u16 ==> ((col0 | (v << yy)) >> y1)
                    == 0u16) by (bit_vector);
                assert(col0 | (0u16 << yy) == col0) by (bit_vector);
                assert((1u16 << yy) == (1u16 << yy));
            }
            if on {
                col = col | (1u16 << yy);
            }
        }
        proof {
            assert((col >> 12u16) == 0u16 ==> col < 4096u16) by (bit_vector);
        }
        c12[z] = col;
    }
    c12
}

/// The functionals X in [1, xl) with a . X = 1, in increasing order (ccore's xs).
fn xs_list(a: u16, xl: usize) -> (v: Vec<u16>)
    requires
        1 <= xl <= 512,
    ensures
        forall|i: int| 0 <= i < v.len() ==> 1 <= #[trigger] v[i] < xl && dot(a, v[i]),
        forall|i: int, j: int| 0 <= i < j < v.len() ==> #[trigger] v[i] < #[trigger] v[j],
        forall|x: int| 1 <= x < xl && #[trigger] dot(a, x as u16) ==> crate::resid::among(v@, v.len() as int, x),
{
    let mut v: Vec<u16> = Vec::new();
    for x in 1..xl
        invariant
            1 <= xl <= 512,
            forall|i: int| 0 <= i < v.len() ==> 1 <= #[trigger] v[i] < x && dot(a, v[i]),
            forall|i: int, j: int| 0 <= i < j < v.len() ==> #[trigger] v[i] < #[trigger] v[j],
            forall|x2: int| 1 <= x2 < x && #[trigger] dot(a, x2 as u16) ==> crate::resid::among(v@, v.len() as int, x2),
    {
        if dot_exec(a, x as u16) {
            let ghost v0 = v@;
            v.push(x as u16);
            proof {
                assert forall|x2: int| 1 <= x2 < x + 1 && #[trigger] dot(a, x2 as u16) implies crate::resid::among(
                    v@,
                    v.len() as int,
                    x2,
                ) by {
                    if x2 < x {
                        let j = choose|j: int| 0 <= j < v0.len() && v0[j] as int == x2;
                        assert(v@[j] == v0[j]);
                    } else {
                        assert(v@[v0.len() as int] as int == x2);
                    }
                }
            }
        } else {
            proof {
                assert forall|x2: int| 1 <= x2 < x + 1 && #[trigger] dot(a, x2 as u16) implies crate::resid::among(
                    v@,
                    v.len() as int,
                    x2,
                ) by {
                    if x2 == x {
                        assert(dot(a, x as u16));
                    }
                }
            }
        }
    }
    v
}

/// xs[v] lists, in increasing order, the functionals X in [1, xl) with v . X = 1.
pub open spec fn xs_ok(xs: Seq<Vec<u16>>, xl: int) -> bool {
    &&& xs.len() == xl
    &&& forall|v: int, i: int| 0 <= v < xl && 0 <= i < xs[v].len() ==> 1 <= #[trigger] xs[v][i] < xl && dot(
        v as u16,
        xs[v][i],
    )
    &&& forall|v: int, i: int, j: int| 0 <= v < xl && 0 <= i < j < xs[v].len() ==> #[trigger] xs[v][i] < #[trigger] xs[v][j]
    &&& forall|v: int, x: int| 0 <= v < xl && 1 <= x < xl && #[trigger] dot(v as u16, x as u16) ==> crate::resid::among(
        xs[v]@,
        xs[v].len() as int,
        x,
    )
}

/// The data of functional X in vectors under construction: T(X) by rows and by columns, its information, and a
/// witness that the rank of the rows is the rank that the information holds.
pub open spec fn x0_good(ts: Seq<u16>, txv: Seq<[u16; 12]>, txt: Seq<[u16; 12]>, inf: Seq<Info>, x: int) -> bool {
    &&& forall|y: int| 0 <= y < 12 ==> #[trigger] txv[x]@[y] == tx(ts, x as u16, y)
    &&& transposed(txv[x]@, txt[x]@)
    &&& forall|j: int| 0 <= j < 12 ==> #[trigger] txv[x]@[j] < 4096
    &&& forall|j: int| 0 <= j < 12 ==> #[trigger] txt[x]@[j] < 4096
    &&& info_ok(inf[x], txv[x]@, txt[x]@)
    &&& exists|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| #[trigger] rank_witness(txv[x]@, bas, gk, gr, inf[x].rk as nat)
}

/// The tables of a target with xl functionals.
pub struct KTab {
    /// The 108 rows of the target.
    pub ts: Vec<u16>,
    /// The functionals of a search are 1 .. xl - 1.
    pub xl: usize,
    /// T(X) by rows and by columns, and its information, for X below xl (entry 0 is not used).
    pub tx: Vec<[u16; 12]>,
    pub txt: Vec<[u16; 12]>,
    pub inf: Vec<Info>,
    /// The functionals of each first factor below xl.
    pub xs: Vec<Vec<u16>>,
}

impl KTab {
    pub open spec fn tab_ok(&self) -> bool {
        &&& 2 <= self.xl <= 512
        &&& self.ts@.len() == 108
        &&& forall|i: int| 0 <= i < 108 ==> #[trigger] self.ts@[i] < 4096
        &&& self.tx.len() == self.xl
        &&& self.txt.len() == self.xl
        &&& self.inf.len() == self.xl
        &&& xs_ok(self.xs@, self.xl as int)
        &&& forall|x: int| 1 <= x < self.xl ==> #[trigger] x0_good(self.ts@, self.tx@, self.txt@, self.inf@, x)
    }

    /// The tables of the target with the rows ts (ccore's setup, the part without the symmetry).  The rank of each
    /// T(X) is computed twice, by its rows (rank12) and by its columns (in the information).
    pub fn new(ts: Vec<u16>, xl: usize) -> (t: KTab)
        requires
            ts.len() == 108,
            forall|i: int| 0 <= i < 108 ==> #[trigger] ts[i] < 4096,
            2 <= xl <= 512,
        ensures
            t.tab_ok(),
            t.xl == xl,
            t.ts@ == ts@,
    {
        let ghost tsv = ts@;
        let mut txv: Vec<[u16; 12]> = Vec::new();
        let mut txt: Vec<[u16; 12]> = Vec::new();
        let mut inf: Vec<Info> = Vec::new();
        let z12 = [0u16; 12];
        let inf_z = info_compute(&z12, &z12);
        txv.push(z12);
        txt.push(z12);
        inf.push(inf_z);
        for x in 1..xl
            invariant
                ts@ == tsv,
                tsv.len() == 108,
                forall|j: int| 0 <= j < 108 ==> #[trigger] tsv[j] < 4096,
                txv.len() == x,
                txt.len() == x,
                inf.len() == x,
                forall|x2: int| 1 <= x2 < x ==> #[trigger] x0_good(tsv, txv@, txt@, inf@, x2),
        {
            let mut r12 = [0u16; 12];
            for y in 0..12usize
                invariant
                    ts@ == tsv,
                    tsv.len() == 108,
                    forall|j: int| 0 <= j < 108 ==> #[trigger] tsv[j] < 4096,
                    forall|y2: int| 0 <= y2 < y ==> #[trigger] r12[y2] == tx(tsv, x as u16, y2) && r12[y2] < 4096,
            {
                let v = t_row(&ts, x as u16, y, Ghost(tsv));
                r12[y] = v;
            }
            let c12 = transpose12(&r12);
            let i1 = info_compute(&r12, &c12);
            let rk = rank12(&r12);
            proof {
                let (bas, gk, gr) = choose|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| rank_witness(r12@, bas, gk, gr, rk as nat);
                let (cbas, cgk, cgr) = choose|cbas: Seq<u16>, cgk: Seq<u16>, cgr: Seq<u16>| #[trigger] rank_witness(
                    c12@,
                    cbas,
                    cgk,
                    cgr,
                    i1.rk as nat,
                );
                lemma_rank_theorem(r12@, c12@, bas, gk, gr, rk as nat, cbas, cgk, cgr, i1.rk as nat);
                assert(rank_witness(r12@, bas, gk, gr, i1.rk as nat));
            }
            let ghost (o_tx, o_txt, o_inf) = (txv@, txt@, inf@);
            txv.push(r12);
            txt.push(c12);
            inf.push(i1);
            proof {
                assert forall|x2: int| 1 <= x2 < x + 1 implies #[trigger] x0_good(tsv, txv@, txt@, inf@, x2) by {
                    if x2 < x {
                        assert(x0_good(tsv, o_tx, o_txt, o_inf, x2));
                        assert(txv@[x2] == o_tx[x2] && txt@[x2] == o_txt[x2] && inf@[x2] == o_inf[x2]);
                    } else {
                        assert(txv@[x2] == r12 && txt@[x2] == c12 && inf@[x2] == i1);
                        assert forall|y: int| 0 <= y < 12 implies #[trigger] txv@[x2]@[y] == tx(tsv, x2 as u16, y) by {
                            assert(r12[y] == tx(tsv, x as u16, y));
                        }
                    }
                }
            }
        }
        // the functionals of each first factor
        let mut xs: Vec<Vec<u16>> = Vec::new();
        xs.push(Vec::new());
        proof {
            assert forall|x: int| !#[trigger] dot(0u16, x as u16) by {
                crate::quo::lemma_dotn_zero(x as u16, 9);
            }
        }
        for a in 1..xl
            invariant
                xs.len() == a,
                2 <= xl <= 512,
                forall|v: int, i: int| 0 <= v < a && 0 <= i < xs[v].len() ==> 1 <= #[trigger] xs[v][i] < xl && dot(v as u16, xs[v][i]),
                forall|v: int, i: int, j: int| 0 <= v < a && 0 <= i < j < xs[v].len() ==> #[trigger] xs[v][i] < #[trigger] xs[v][j],
                forall|v: int, x: int| 0 <= v < a && 1 <= x < xl && #[trigger] dot(v as u16, x as u16) ==> crate::resid::among(
                    xs[v]@,
                    xs[v].len() as int,
                    x,
                ),
        {
            let v = xs_list(a as u16, xl);
            xs.push(v);
        }
        KTab { ts, xl, tx: txv, txt, inf, xs }
    }
}

} // verus!
