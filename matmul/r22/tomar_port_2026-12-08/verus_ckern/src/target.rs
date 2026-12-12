//! The tables and the target (full ckern, stage 7): hyp0, the rows of the slices, T(X) for every functional X with
//! its Info and masks, and the functionals of each first factor (ckern's Tables::new and Target::new without the
//! symmetry).

use vstd::prelude::*;
use crate::bits::*;
use crate::linalg::*;
use crate::info::*;
use crate::kern::*;
use crate::search::dot_exec;
#[cfg(verus_keep_ghost)]
use crate::filters::*;
#[cfg(verus_keep_ghost)]
use crate::tensor::{dot, dotn, tx, tcol};
#[cfg(verus_keep_ghost)]
use crate::rank2::lemma_rank_theorem;

verus! {

/// ckern's hyp0: hyp0[k] = { v : v . k = 0 }.  Change: the dot product bit by bit (ckern counts the ones of v & k).
pub fn make_hyp0() -> (h: Vec<M512>)
    ensures
        hyp0_ok(h@),
{
    let mut h: Vec<M512> = Vec::new();
    for k in 0..512usize
        invariant
            h.len() == k,
            forall|k2: int, v: int| 0 <= k2 < k && 0 <= v < 512 ==> #[trigger] mbit(h[k2], v) == !dotn(
                v as u16,
                k2 as u16,
                9,
            ),
    {
        let mut m = m_none();
        for v in 0..512usize
            invariant
                forall|v2: int| 0 <= v2 < 512 ==> #[trigger] mbit(m, v2) == (v2 < v && !dotn(v2 as u16, k as u16, 9)),
        {
            if !dot_exec(v as u16, k as u16) {
                m_set(&mut m, v);
            }
        }
        h.push(m);
    }
    h
}

/// The rows of the slices of the 0/1 entries tt (index x * 81 + y * 9 + z): bit z of row 9 x + y is entry (x, y, z).
pub open spec fn rows_of(tt: Seq<u8>, ts: Seq<u16>) -> bool {
    &&& ts.len() == 81
    &&& forall|i: int| 0 <= i < 81 ==> #[trigger] ts[i] < 512
    &&& forall|x: int, y: int, z: int| 0 <= x < 9 && 0 <= y < 9 && 0 <= z < 9 ==> #[trigger] bit(ts[9 * x + y], z) == (tt[81
        * x + 9 * y + z] == 1u8)
}

/// The target of a search: its rows, and for every functional X its T(X) (rows and columns), Info and masks; the
/// functionals of each first factor as a list and as a set; hyp0.
pub struct Target {
    pub ts: Ghost<Seq<u16>>,
    pub xl: usize,
    pub tx: Vec<[u16; 9]>,
    pub txt: Vec<[u16; 9]>,
    pub info0: Vec<Info>,
    pub col0: Vec<M512>,
    pub row0: Vec<M512>,
    pub xs_of: Vec<Vec<u16>>,
    pub xs_mask: Vec<M512>,
    pub hyp0: Vec<M512>,
    pub sym: bool,
    pub orbit_min: M512,
}

impl Target {
    /// The data of functional X.
    pub open spec fn x0_ok(&self, x: int) -> bool {
        &&& forall|y: int| 0 <= y < 9 ==> #[trigger] self.tx[x]@[y] == tx(self.ts@, x as u16, y)
        &&& transposed(self.tx[x]@, self.txt[x]@)
        &&& forall|j: int| 0 <= j < 9 ==> #[trigger] self.tx[x]@[j] < 512
        &&& forall|j: int| 0 <= j < 9 ==> #[trigger] self.txt[x]@[j] < 512
        &&& info_ok(self.info0[x], self.tx[x]@, self.txt[x]@)
        &&& masks_ok(self.info0[x], self.col0[x], self.row0[x])
        &&& exists|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| #[trigger] rank_witness(
            self.tx[x]@,
            bas,
            gk,
            gr,
            self.info0[x].rk as nat,
        )
    }

    pub open spec fn target_ok(&self) -> bool {
        &&& 2 <= self.xl <= 512
        &&& self.ts@.len() == 81
        &&& self.tx.len() == self.xl
        &&& self.txt.len() == self.xl
        &&& self.info0.len() == self.xl
        &&& self.col0.len() == self.xl
        &&& self.row0.len() == self.xl
        &&& self.xs_mask.len() == self.xl
        &&& xs_ok(self.xs_of@, self.xl as int)
        &&& hyp0_ok(self.hyp0@)
        &&& forall|x: int| 1 <= x < self.xl ==> #[trigger] self.x0_ok(x)
        &&& forall|a: int, x: int| 0 <= a < self.xl ==> (#[trigger] mbit(self.xs_mask[a], x) <==> (1 <= x < self.xl
            && dot(a as u16, x as u16)))
        &&& self.sym ==> crate::sym::sym_ok(self.ts@, self.orbit_min)
    }
}

/// The row of slice x and row y: bit z is tt[81 x + 9 y + z].
fn slice_row(tt: &Vec<u8>, x: usize, y: usize) -> (row: u16)
    requires
        tt.len() == 729,
        forall|i: int| 0 <= i < 729 ==> #[trigger] tt[i] <= 1,
        x < 9,
        y < 9,
    ensures
        row < 512,
        forall|z: int| 0 <= z < 9 ==> #[trigger] bit(row, z) == (tt[81 * x + 9 * y + z] == 1u8),
{
    let mut row: u16 = 0;
    proof {
        assert((0u16 >> 0u16) == 0u16) by (bit_vector);
    }
    for z in 0..9usize
        invariant
            tt.len() == 729,
            forall|i: int| 0 <= i < 729 ==> #[trigger] tt[i] <= 1,
            x < 9,
            y < 9,
            (row >> (z as u16)) == 0u16,
            forall|z2: int| 0 <= z2 < z ==> #[trigger] bit(row, z2) == (tt[81 * x + 9 * y + z2] == 1u8),
    {
        let v = tt[x * 81 + y * 9 + z] as u16;
        let ghost row0 = row;
        let zz = z as u16;
        proof {
            assert(tt[81 * x + 9 * y + z] <= 1);
            assert forall|z2: int| 0 <= z2 < z + 1 implies #[trigger] bit(row0 | (v << zz), z2) == (if z2 == z {
                v == 1u16
            } else {
                bit(row0, z2)
            }) by {
                let t2 = z2 as u16;
                assert(v <= 1u16 && zz < 9u16 && t2 <= zz && (row0 >> zz) == 0u16 ==> ((((row0 | (v << zz)) >> t2) & 1u16
                    == 1u16) == (if t2 == zz { v == 1u16 } else { ((row0 >> t2) & 1u16) == 1u16 }))) by (bit_vector);
            }
            let z1 = (zz + 1) as u16;
            assert(v <= 1u16 && zz < 9u16 && z1 == zz + 1 && (row0 >> zz) == 0u16 ==> ((row0 | (v << zz)) >> z1) == 0u16)
                by (bit_vector);
        }
        row = row | (v << zz);
    }
    proof {
        assert((row >> 9u16) == 0u16 ==> row < 512u16) by (bit_vector);
    }
    row
}

/// Row y of T(X): the sum of the rows y of the slices in X.
fn t_row(srow: &Vec<u16>, x: u16, y: usize, Ghost(ts): Ghost<Seq<u16>>) -> (row: u16)
    requires
        srow@ == ts,
        ts.len() == 81,
        forall|i: int| 0 <= i < 81 ==> #[trigger] ts[i] < 512,
        y < 9,
    ensures
        row == tx(ts, x, y as int),
        row < 512,
{
    let mut acc: u16 = 0;
    for xb in 0..9usize
        invariant
            srow@ == ts,
            ts.len() == 81,
            y < 9,
            acc == comb(tcol(ts, y as int), x, xb as int),
    {
        let ghost a0 = acc;
        if (x >> (xb as u16)) & 1 == 1 {
            acc = acc ^ srow[9 * xb + y];
        } else {
            proof {
                assert(a0 ^ 0u16 == a0) by (bit_vector);
            }
        }
        proof {
            assert(tcol(ts, y as int)[xb as int] == ts[9 * xb + y]);
        }
    }
    proof {
        assert forall|j: int| 0 <= j < 9 implies #[trigger] tcol(ts, y as int)[j] < 512 by {
            assert(tcol(ts, y as int)[j] == ts[9 * j + y]);
        }
        lemma_comb_lt512(tcol(ts, y as int), x, 9);
    }
    acc
}

/// The columns of a 9 x 9 matrix given by its rows.
fn transpose9(r9: &[u16; 9]) -> (c9: [u16; 9])
    requires
        forall|j: int| 0 <= j < 9 ==> #[trigger] r9[j] < 512,
    ensures
        transposed(r9@, c9@),
        forall|j: int| 0 <= j < 9 ==> #[trigger] c9[j] < 512,
{
    let mut c9 = [0u16; 9];
    for z in 0..9usize
        invariant
            forall|z2: int, y: int| 0 <= z2 < z && 0 <= y < 9 ==> #[trigger] bit(c9[z2], y) == bit(r9[y], z2),
            forall|z2: int| 0 <= z2 < z ==> #[trigger] c9[z2] < 512,
    {
        let mut col: u16 = 0;
        proof {
            assert((0u16 >> 0u16) == 0u16) by (bit_vector);
        }
        for y in 0..9usize
            invariant
                z < 9,
                (col >> (y as u16)) == 0u16,
                forall|y2: int| 0 <= y2 < y ==> #[trigger] bit(col, y2) == bit(r9[y2], z as int),
        {
            let ghost col0 = col;
            let yy = y as u16;
            let on = (r9[y] >> (z as u16)) & 1 == 1;
            proof {
                let v: u16 = if on { 1u16 } else { 0u16 };
                assert forall|y2: int| 0 <= y2 < y + 1 implies #[trigger] bit(col0 | (v << yy), y2) == (if y2 == y {
                    on
                } else {
                    bit(col0, y2)
                }) by {
                    let t2 = y2 as u16;
                    assert(v <= 1u16 && yy < 9u16 && t2 <= yy && (col0 >> yy) == 0u16 ==> ((((col0 | (v << yy)) >> t2)
                        & 1u16 == 1u16) == (if t2 == yy { v == 1u16 } else { ((col0 >> t2) & 1u16) == 1u16 }))) by (bit_vector);
                }
                let y1 = (yy + 1) as u16;
                assert(v <= 1u16 && yy < 9u16 && y1 == yy + 1 && (col0 >> yy) == 0u16 ==> ((col0 | (v << yy)) >> y1)
                    == 0u16) by (bit_vector);
                assert(col0 | (0u16 << yy) == col0) by (bit_vector);
                assert((1u16 << yy) == (1u16 << yy));
            }
            if on {
                col = col | (1u16 << yy);
            }
        }
        proof {
            assert((col >> 9u16) == 0u16 ==> col < 512u16) by (bit_vector);
        }
        c9[z] = col;
    }
    c9
}

/// The functionals X in [1, xl) with a . X = 1, in increasing order (a row of ckern's xs_of).  Change: the dot
/// product bit by bit (ckern counts the ones of a & X).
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

/// The data of functional X in vectors under construction.
pub open spec fn x0_good(ts: Seq<u16>, txv: Seq<[u16; 9]>, txt: Seq<[u16; 9]>, info0: Seq<Info>, col0: Seq<M512>, row0:
    Seq<M512>, x: int) -> bool {
    &&& forall|y: int| 0 <= y < 9 ==> #[trigger] txv[x]@[y] == tx(ts, x as u16, y)
    &&& transposed(txv[x]@, txt[x]@)
    &&& forall|j: int| 0 <= j < 9 ==> #[trigger] txv[x]@[j] < 512
    &&& forall|j: int| 0 <= j < 9 ==> #[trigger] txt[x]@[j] < 512
    &&& info_ok(info0[x], txv[x]@, txt[x]@)
    &&& masks_ok(info0[x], col0[x], row0[x])
    &&& exists|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| #[trigger] rank_witness(txv[x]@, bas, gk, gr, info0[x].rk as nat)
}

impl Target {
    /// ckern's Target::new.  Changes: the rows of the slices are formed first, and T(X) as sums of them; the rank of
    /// each T(X) is computed once more by rows (rank9), to tie Info's column rank to the rows; the symmetry check is
    /// symtab::sym_tables (row by row, with new checks), and orbit_min is computed here (ckern: Tables).
    pub fn new(tt: &Vec<u8>, xl: usize, want_sym: bool) -> (t: Target)
        requires
            tt.len() == 729,
            forall|i: int| 0 <= i < 729 ==> #[trigger] tt[i] <= 1,
            2 <= xl <= 512,
        ensures
            t.target_ok(),
            t.xl == xl,
            rows_of(tt@, t.ts@),
    {
        let hyp0 = make_hyp0();
        // the rows of the slices
        let mut srow: Vec<u16> = Vec::new();
        for i in 0..81usize
            invariant
                tt.len() == 729,
                forall|i2: int| 0 <= i2 < 729 ==> #[trigger] tt[i2] <= 1,
                srow.len() == i,
                forall|j: int| 0 <= j < i ==> #[trigger] srow[j] < 512,
                forall|x: int, y: int, z: int| 0 <= x < 9 && 0 <= y < 9 && 0 <= z < 9 && 9 * x + y < i ==> #[trigger] bit(
                    srow[9 * x + y],
                    z,
                ) == (tt[81 * x + 9 * y + z] == 1u8),
        {
            let x = i / 9;
            let y = i % 9;
            let row = slice_row(tt, x, y);
            srow.push(row);
            proof {
                assert(i == 9 * x + y);
                assert forall|x2: int, y2: int, z: int| 0 <= x2 < 9 && 0 <= y2 < 9 && 0 <= z < 9 && 9 * x2 + y2 < i + 1
                    implies #[trigger] bit(srow[9 * x2 + y2], z) == (tt[81 * x2 + 9 * y2 + z] == 1u8) by {
                    if 9 * x2 + y2 == i {
                        assert(x2 == x && y2 == y);
                    }
                }
            }
        }
        let ghost ts = srow@;
        // T(X), its columns, Info and masks
        let mut txv: Vec<[u16; 9]> = Vec::new();
        let mut txt: Vec<[u16; 9]> = Vec::new();
        let mut info0: Vec<Info> = Vec::new();
        let mut col0: Vec<M512> = Vec::new();
        let mut row0: Vec<M512> = Vec::new();
        let z9 = [0u16; 9];
        let inf_z = info_compute(&z9, &z9);
        txv.push(z9);
        txt.push(z9);
        info0.push(inf_z);
        col0.push(m_all());
        row0.push(m_all());
        for x in 1..xl
            invariant
                srow@ == ts,
                ts.len() == 81,
                forall|j: int| 0 <= j < 81 ==> #[trigger] ts[j] < 512,
                hyp0_ok(hyp0@),
                txv.len() == x,
                txt.len() == x,
                info0.len() == x,
                col0.len() == x,
                row0.len() == x,
                forall|x2: int| 1 <= x2 < x ==> #[trigger] x0_good(ts, txv@, txt@, info0@, col0@, row0@, x2),
        {
            let mut r9 = [0u16; 9];
            for y in 0..9usize
                invariant
                    srow@ == ts,
                    ts.len() == 81,
                    forall|j: int| 0 <= j < 81 ==> #[trigger] ts[j] < 512,
                    forall|y2: int| 0 <= y2 < y ==> #[trigger] r9[y2] == crate::tensor::tx(ts, x as u16, y2) && r9[y2] < 512,
            {
                let v = t_row(&srow, x as u16, y, Ghost(ts));
                r9[y] = v;
            }
            let c9 = transpose9(&r9);
            let inf = info_compute(&r9, &c9);
            let (cm, rm) = masks_of(&inf, &hyp0);
            let rk = rank9(&r9);
            proof {
                let (bas, gk, gr) = choose|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| rank_witness(
                    r9@,
                    bas,
                    gk,
                    gr,
                    rk as nat,
                );
                let (cbas, cgk, cgr) = choose|cbas: Seq<u16>, cgk: Seq<u16>, cgr: Seq<u16>| #[trigger] rank_witness(
                    c9@,
                    cbas,
                    cgk,
                    cgr,
                    inf.rk as nat,
                );
                lemma_rank_theorem(r9@, c9@, bas, gk, gr, rk as nat, cbas, cgk, cgr, inf.rk as nat);
                assert(rank_witness(r9@, bas, gk, gr, inf.rk as nat));
            }
            let ghost (o_tx, o_txt, o_inf, o_col, o_row) = (txv@, txt@, info0@, col0@, row0@);
            txv.push(r9);
            txt.push(c9);
            info0.push(inf);
            col0.push(cm);
            row0.push(rm);
            proof {
                assert forall|x2: int| 1 <= x2 < x + 1 implies #[trigger] x0_good(ts, txv@, txt@, info0@, col0@, row0@, x2)
                    by {
                    if x2 < x {
                        assert(x0_good(ts, o_tx, o_txt, o_inf, o_col, o_row, x2));
                        assert(txv@[x2] == o_tx[x2] && txt@[x2] == o_txt[x2] && info0@[x2] == o_inf[x2] && col0@[x2]
                            == o_col[x2] && row0@[x2] == o_row[x2]);
                    } else {
                        assert(txv@[x2] == r9 && txt@[x2] == c9 && info0@[x2] == inf && col0@[x2] == cm && row0@[x2]
                            == rm);
                        assert forall|y: int| 0 <= y < 9 implies #[trigger] txv@[x2]@[y] == tx(ts, x2 as u16, y) by {
                            assert(r9[y] == tx(ts, x as u16, y));
                        }
                    }
                }
            }
        }
        // the functionals of each first factor
        let mut xs_of: Vec<Vec<u16>> = Vec::new();
        xs_of.push(Vec::new());
        proof {
            assert forall|x: int| !#[trigger] dot(0u16, x as u16) by {
                lemma_dot_zero0(x as u16, 9);
            }
        }
        for a in 1..xl
            invariant
                xs_of.len() == a,
                2 <= xl <= 512,
                forall|v: int, i: int| 0 <= v < a && 0 <= i < xs_of[v].len() ==> 1 <= #[trigger] xs_of[v][i] < xl && dot(
                    v as u16,
                    xs_of[v][i],
                ),
                forall|v: int, i: int, j: int| 0 <= v < a && 0 <= i < j < xs_of[v].len() ==> #[trigger] xs_of[v][i]
                    < #[trigger] xs_of[v][j],
                forall|v: int, x: int| 0 <= v < a && 1 <= x < xl && #[trigger] dot(v as u16, x as u16)
                    ==> crate::resid::among(xs_of[v]@, xs_of[v].len() as int, x),
        {
            let v = xs_list(a as u16, xl);
            xs_of.push(v);
        }
        let mut xs_mask: Vec<M512> = Vec::new();
        xs_mask.push(m_none());
        for a in 1..xl
            invariant
                2 <= xl <= 512,
                forall|x: int| !#[trigger] dot(0u16, x as u16),
                xs_mask.len() == a,
                xs_of.len() == xl,
                xs_ok(xs_of@, xl as int),
                forall|a2: int, x: int| 0 <= a2 < a ==> (#[trigger] mbit(xs_mask[a2], x) <==> (1 <= x < xl && dot(
                    a2 as u16,
                    x as u16,
                ))),
        {
            let mut m = m_none();
            let n = xs_of[a].len();
            for i in 0..n
                invariant
                    1 <= a < xl,
                    xl <= 512,
                    xs_of.len() == xl,
                    n == xs_of[a as int].len(),
                    xs_ok(xs_of@, xl as int),
                    forall|x: int| (#[trigger] mbit(m, x) <==> crate::resid::among(xs_of[a as int]@, i as int, x)),
            {
                let x = xs_of[a][i] as usize;
                proof {
                    assert(1 <= xs_of[a as int][i as int] < xl);
                }
                m_set(&mut m, x);
                proof {
                    assert forall|x2: int| (#[trigger] mbit(m, x2) <==> crate::resid::among(
                        xs_of[a as int]@,
                        (i + 1) as int,
                        x2,
                    )) by {
                        if crate::resid::among(xs_of[a as int]@, (i + 1) as int, x2) && x2 != x {
                            let j = choose|j: int| 0 <= j < i + 1 && xs_of[a as int]@[j] as int == x2;
                            assert(j != i);
                        }
                        if x2 == x {
                            assert(xs_of[a as int]@[i as int] as int == x2);
                        }
                    }
                }
            }
            proof {
                assert forall|x: int| (#[trigger] mbit(m, x) <==> (1 <= x < xl && dot(a as u16, x as u16))) by {
                    if crate::resid::among(xs_of[a as int]@, n as int, x) {
                        let j = choose|j: int| 0 <= j < n && xs_of[a as int]@[j] as int == x;
                        assert(1 <= xs_of[a as int][j] < xl && dot(a as u16, xs_of[a as int][j]));
                    }
                    if 1 <= x < xl && dot(a as u16, x as u16) {
                        assert(crate::resid::among(xs_of[a as int]@, n as int, x));
                    }
                }
            }
            xs_mask.push(m);
        }
        let (sym, orbit_min) = crate::symtab::sym_tables(&srow, Ghost(ts), want_sym);
        let t = Target { ts: Ghost(ts), xl, tx: txv, txt, info0, col0, row0, xs_of, xs_mask, hyp0, sym, orbit_min };
        proof {
            assert forall|x: int| 1 <= x < t.xl implies #[trigger] t.x0_ok(x) by {
                assert(x0_good(ts, t.tx@, t.txt@, t.info0@, t.col0@, t.row0@, x));
            }
        }
        t
    }
}

/// 0 . X = 0.
proof fn lemma_dot_zero0(xx: u16, n: int)
    requires
        0 <= n,
    ensures
        !dotn(0u16, xx, n),
    decreases n,
{
    if n > 0 {
        lemma_dot_zero0(xx, n - 1);
        let tn = (n - 1) as u16;
        assert(((0u16 >> tn) & 1u16) == 0u16) by (bit_vector);
    }
}

} // verus!
