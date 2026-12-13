//! The kernel (full ckern, stage 4): ckern's Solver without the caches and
//! the symmetry (stages 5 and 6 add them).  Part A: the state, its
//! invariant, and apply and unapply.

use vstd::prelude::*;
use crate::bits::*;
use crate::linalg::*;
use crate::resid::*;
use crate::kterm::*;
use crate::filters::*;
use crate::target::Target;
use crate::info::Info;
#[cfg(verus_keep_ghost)]
use crate::info::{info_ok};
#[cfg(verus_keep_ghost)]
use crate::info::transposed;
#[cfg(verus_keep_ghost)]
use crate::tensor::{dot, dotn};

verus! {

pub struct Kern {
    pub tg: Target,
    pub r: usize,
    pub a: Vec<u16>,
    pub res: Vec<[u16; 9]>,
    pub rest: Vec<[u16; 9]>,
    pub u: Vec<i16>,
    pub assigned: u32,
    pub bsel: Vec<u16>,
    pub csel: Vec<u16>,
    pub nodes: u64,
    pub maxnodes: u64,
    pub aborted: bool,
    pub found: bool,
    /// The scheme found (ckern's sol without the first factors): term l is (a[l], sol_b[l], sol_c[l]).
    pub sol_b: Vec<u16>,
    pub sol_c: Vec<u16>,
    pub grp: Vec<u8>,
    pub gsz: Vec<u8>,
    pub killer: Vec<u8>,
    pub fast_dead: bool,
    // the caches per level (ckern's lvl, prev, nw, rk_valid, info_valid, rk_c, info_c, col_c, row_c): a functional's
    // rank, Info and masks at the level of the last assignment through it
    pub lvl: Vec<u8>,
    pub prev: Vec<u8>,
    pub nw: usize,
    pub rk_valid: Vec<u64>,
    pub info_valid: Vec<u64>,
    pub rk_c: Vec<u8>,
    pub info_c: Vec<Info>,
    pub col_c: Vec<M512>,
    pub row_c: Vec<M512>,
    // ckern's lists tl and sl: the slots of the tight and the slack-1 functionals of a term (classify), or the
    // functionals themselves (the root test); count, list and solve lend them out for one call
    pub tl: Vec<u32>,
    pub sl: Vec<u32>,
    // ghost: the depth, and the residuals (rows, columns) of every functional at each level of the current path
    pub dep: Ghost<int>,
    pub hres: Ghost<Seq<Seq<[u16; 9]>>>,
    pub hrest: Ghost<Seq<Seq<[u16; 9]>>>,
}

/// Bit (level lv, functional x) of a valid set with nw words a level.
pub open spec fn vbit(v: Seq<u64>, nw: int, lv: int, x: int) -> bool {
    wbit(v[lv * nw + x / 64], x % 64)
}

/// The new residuals are the old ones with b c^T added at the functionals in xs (ckern's flip).
pub open spec fn flipped(o: Seq<[u16; 9]>, n: Seq<[u16; 9]>, xs: Seq<u16>, b: u16, c: u16) -> bool {
    &&& n.len() == o.len()
    &&& forall|x: int| 0 <= x < o.len() ==> #[trigger] n[x]@ == (if among(xs, xs.len() as int, x) {
        add_outer(o[x]@, b, c)
    } else {
        o[x]@
    })
}

/// The terms in group g.
pub open spec fn grpf(grp: Seq<u8>, g: int) -> spec_fn(int) -> bool {
    |t: int| grp[t] as int == g
}

/// grp[l] is the first term with the first factor of term l.
pub open spec fn grp_ok(inst: Seq<u16>, grp: Seq<u8>, l: int) -> bool {
    &&& grp[l] <= l
    &&& inst[grp[l] as int] == inst[l]
    &&& forall|l2: int| 0 <= l2 < grp[l] ==> inst[l2] != inst[l]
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

impl Kern {
    pub open spec fn tables_ok(&self) -> bool {
        self.tg.target_ok()
    }

    /// The residual of X, the count of X.
    pub open spec fn x_ok(&self, x: int) -> bool {
        &&& resid_ok(self.tg.ts@, self.a@, self.bsel@, self.csel@, self.assigned, x as u16, self.r as int, self.res[x]@,
            self.rest[x]@)
        &&& self.u[x] as int == ccount(reaches(self.a@, self.assigned, x as u16), self.r as int)
    }

    pub open spec fn state_ok(&self) -> bool {
        &&& self.tables_ok()
        &&& self.r <= 32
        &&& self.a.len() == self.r
        &&& self.bsel.len() == self.r
        &&& self.csel.len() == self.r
        &&& forall|l: int| 0 <= l < self.r ==> 1 <= #[trigger] self.a[l] < self.tg.xl
        &&& self.res.len() == self.tg.xl
        &&& self.rest.len() == self.tg.xl
        &&& self.u.len() == self.tg.xl
        &&& forall|t: int| self.r <= t < 32 ==> !#[trigger] abit(self.assigned, t)
        &&& forall|x: int| 1 <= x < self.tg.xl ==> #[trigger] self.x_ok(x)
        &&& forall|l: int| 0 <= l < self.r && #[trigger] abit(self.assigned, l) ==> 1 <= self.bsel[l] < 512 && 1
            <= self.csel[l] < 512
        &&& self.grp.len() == self.r
        &&& forall|l: int| 0 <= l < self.r ==> #[trigger] self.grp[l] < 32
        &&& forall|l: int| 0 <= l < self.r ==> #[trigger] grp_ok(self.a@, self.grp@, l)
        &&& self.gsz.len() == self.r
        &&& forall|g: int| 0 <= g < self.r ==> #[trigger] self.gsz[g] as int == ccount(grpf(self.grp@, g), self.r as int)
        &&& self.killer.len() == 33
    }

    /// The fields that apply and unapply leave alone.
    pub open spec fn same_tables(&self, other: &Kern) -> bool {
        &&& self.tg == other.tg
        &&& self.r == other.r
        &&& self.a@ == other.a@
        &&& self.nodes == other.nodes
        &&& self.maxnodes == other.maxnodes
        &&& self.aborted == other.aborted
        &&& self.found == other.found
        &&& self.sol_b@ == other.sol_b@
        &&& self.sol_c@ == other.sol_c@
        &&& self.grp@ == other.grp@
        &&& self.gsz@ == other.gsz@
        &&& self.killer@ == other.killer@
        &&& self.fast_dead == other.fast_dead
        &&& self.same_cache(other)
    }

    /// The caches, the levels and the snapshots are equal.
    pub open spec fn same_cache(&self, other: &Kern) -> bool {
        &&& self.lvl@ == other.lvl@
        &&& self.prev@ == other.prev@
        &&& self.nw == other.nw
        &&& self.rk_valid@ == other.rk_valid@
        &&& self.info_valid@ == other.info_valid@
        &&& self.rk_c@ == other.rk_c@
        &&& self.info_c@ == other.info_c@
        &&& self.col_c@ == other.col_c@
        &&& self.row_c@ == other.row_c@
        &&& self.dep@ == other.dep@
        &&& self.hres@ == other.hres@
        &&& self.hrest@ == other.hrest@
    }

    /// The slot of (level lv, functional x) in the caches.
    pub open spec fn slot(&self, lv: int, x: int) -> int {
        lv * self.tg.xl + x
    }

    /// A valid cached rank at (lv, x) is the rank of the residual of x at level lv.
    pub open spec fn rk_ok(&self, lv: int, x: int) -> bool {
        vbit(self.rk_valid@, self.nw as int, lv, x) ==> exists|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| #[trigger] rank_witness(
            self.hres@[lv][x]@,
            bas,
            gk,
            gr,
            self.rk_c[self.slot(lv, x)] as nat,
        )
    }

    /// A valid cached Info at (lv, x) is that of the residual of x at level lv, with its masks.
    pub open spec fn inf_ok(&self, lv: int, x: int) -> bool {
        vbit(self.info_valid@, self.nw as int, lv, x) ==> {
            &&& info_ok(self.info_c[self.slot(lv, x)], self.hres@[lv][x]@, self.hrest@[lv][x]@)
            &&& masks_ok(self.info_c[self.slot(lv, x)], self.col_c[self.slot(lv, x)], self.row_c[self.slot(lv, x)])
        }
    }

    /// The caches: every functional's residual is the snapshot at its level, and the valid entries of every level up
    /// to the depth are those of the snapshots.
    pub open spec fn cache_ok(&self) -> bool {
        let xl = self.tg.xl as int;
        let d = self.dep@;
        &&& 0 <= d <= 32
        &&& 1 <= self.nw <= 8
        &&& xl <= 64 * self.nw
        &&& self.lvl.len() == xl
        &&& self.prev.len() == 33 * xl
        &&& self.rk_valid.len() == 33 * self.nw
        &&& self.info_valid.len() == 33 * self.nw
        &&& self.rk_c.len() == 33 * xl
        &&& self.info_c.len() == 33 * xl
        &&& self.col_c.len() == 33 * xl
        &&& self.row_c.len() == 33 * xl
        &&& self.hres@.len() == d + 1
        &&& self.hrest@.len() == d + 1
        &&& forall|lv: int| 0 <= lv <= d ==> #[trigger] self.hres@[lv].len() == xl && self.hrest@[lv].len() == xl
        &&& forall|x: int| 1 <= x < xl ==> #[trigger] self.lvl[x] <= d
        &&& forall|x: int| 1 <= x < xl ==> #[trigger] self.res[x]@ == self.hres@[self.lvl[x] as int][x]@
        &&& forall|x: int| 1 <= x < xl ==> #[trigger] self.rest[x]@ == self.hrest@[self.lvl[x] as int][x]@
        &&& forall|lv: int, x: int| 0 <= lv <= d && 1 <= x < xl ==> #[trigger] self.rk_ok(lv, x)
        &&& forall|lv: int, x: int| 0 <= lv <= d && 1 <= x < xl ==> #[trigger] self.inf_ok(lv, x)
    }

    /// cache_ok without the relation between the residuals and the snapshots.
    pub open spec fn cache_base(&self) -> bool {
        let xl = self.tg.xl as int;
        let d = self.dep@;
        &&& 0 <= d <= 32
        &&& 1 <= self.nw <= 8
        &&& xl <= 64 * self.nw
        &&& self.lvl.len() == xl
        &&& self.prev.len() == 33 * xl
        &&& self.rk_valid.len() == 33 * self.nw
        &&& self.info_valid.len() == 33 * self.nw
        &&& self.rk_c.len() == 33 * xl
        &&& self.info_c.len() == 33 * xl
        &&& self.col_c.len() == 33 * xl
        &&& self.row_c.len() == 33 * xl
        &&& self.hres@.len() == d + 1
        &&& self.hrest@.len() == d + 1
        &&& forall|lv: int| 0 <= lv <= d ==> #[trigger] self.hres@[lv].len() == xl && self.hrest@[lv].len() == xl
        &&& forall|lv: int, x: int| 0 <= lv <= d && 1 <= x < xl ==> #[trigger] self.rk_ok(lv, x)
        &&& forall|lv: int, x: int| 0 <= lv <= d && 1 <= x < xl ==> #[trigger] self.inf_ok(lv, x)
    }

    /// Term l reaches the functional x.
    pub open spec fn touched(&self, l: int, x: int) -> bool {
        1 <= x < self.tg.xl && dot(self.a@[l], x as u16)
    }

    /// Everything but the cache contents, the node count, the flags and the killers is equal.
    pub open spec fn same_core(&self, other: &Kern) -> bool {
        &&& self.tg == other.tg
        &&& self.r == other.r
        &&& self.a@ == other.a@
        &&& self.res@ == other.res@
        &&& self.rest@ == other.rest@
        &&& self.u@ == other.u@
        &&& self.assigned == other.assigned
        &&& self.bsel@ == other.bsel@
        &&& self.csel@ == other.csel@
        &&& self.grp@ == other.grp@
        &&& self.gsz@ == other.gsz@
        &&& self.killer.len() == other.killer.len()
        &&& self.lvl@ == other.lvl@
        &&& self.prev@ == other.prev@
        &&& self.nw == other.nw
        &&& self.dep@ == other.dep@
        &&& self.hres@ == other.hres@
        &&& self.hrest@ == other.hrest@
    }

    /// The cache entries depend only on the caches, the valid sets and the snapshots.
    pub proof fn lemma_entries_same(&self, other: &Kern, d: int)
        requires
            forall|lv: int, x: int| 0 <= lv <= d && 1 <= x < self.tg.xl ==> #[trigger] self.rk_ok(lv, x),
            forall|lv: int, x: int| 0 <= lv <= d && 1 <= x < self.tg.xl ==> #[trigger] self.inf_ok(lv, x),
            self.tg.xl == other.tg.xl,
            self.nw == other.nw,
            self.rk_valid@ == other.rk_valid@,
            self.info_valid@ == other.info_valid@,
            self.rk_c@ == other.rk_c@,
            self.info_c@ == other.info_c@,
            self.col_c@ == other.col_c@,
            self.row_c@ == other.row_c@,
            forall|lv: int| 0 <= lv <= d ==> #[trigger] self.hres@[lv] == other.hres@[lv] && self.hrest@[lv]
                == other.hrest@[lv],
        ensures
            forall|lv: int, x: int| 0 <= lv <= d && 1 <= x < other.tg.xl ==> #[trigger] other.rk_ok(lv, x),
            forall|lv: int, x: int| 0 <= lv <= d && 1 <= x < other.tg.xl ==> #[trigger] other.inf_ok(lv, x),
    {
        assert forall|lv: int, x: int| 0 <= lv <= d && 1 <= x < other.tg.xl implies #[trigger] other.rk_ok(lv, x) by {
            assert(self.rk_ok(lv, x));
            assert(other.slot(lv, x) == self.slot(lv, x));
            assert(self.hres@[lv] == other.hres@[lv]);
            if vbit(other.rk_valid@, other.nw as int, lv, x) {
                let (bas, gk, gr) = choose|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| #[trigger] rank_witness(
                    self.hres@[lv][x]@,
                    bas,
                    gk,
                    gr,
                    self.rk_c[self.slot(lv, x)] as nat,
                );
                assert(rank_witness(other.hres@[lv][x]@, bas, gk, gr, other.rk_c[other.slot(lv, x)] as nat));
            }
        }
        assert forall|lv: int, x: int| 0 <= lv <= d && 1 <= x < other.tg.xl implies #[trigger] other.inf_ok(lv, x) by {
            assert(self.inf_ok(lv, x));
            assert(other.slot(lv, x) == self.slot(lv, x));
            assert(self.hres@[lv] == other.hres@[lv] && self.hrest@[lv] == other.hrest@[lv]);
        }
    }

    /// cache_ok reads only the caches, the levels, the snapshots and the residuals.
    pub proof fn lemma_cache_same(&self, other: &Kern)
        requires
            self.cache_ok(),
            self.same_cache(other),
            self.tg.xl == other.tg.xl,
            self.res@ == other.res@,
            self.rest@ == other.rest@,
        ensures
            other.cache_ok(),
    {
        self.lemma_entries_same(other, self.dep@);
        assert forall|x: int| 1 <= x < other.tg.xl implies #[trigger] other.res[x]@ == other.hres@[other.lvl[x] as int][x]@ by {
            assert(self.res[x]@ == self.hres@[self.lvl[x] as int][x]@);
        }
        assert forall|x: int| 1 <= x < other.tg.xl implies #[trigger] other.rest[x]@ == other.hrest@[other.lvl[x] as int][x]@ by {
            assert(self.rest[x]@ == self.hrest@[self.lvl[x] as int][x]@);
        }
    }
}

/// The residual changes by the contribution of term l when l becomes assigned with (b, c).
pub proof fn lemma_resid32_assign(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, asg: u32, l: int, bb: u16, cc:
    u16, xx: u16, y: int, r: int)
    requires
        0 <= l < r <= 32,
        r <= a.len(),
        r <= b.len(),
        r <= c.len(),
        !abit(asg, l),
    ensures
        resid32(ts, a, b.update(l, bb), c.update(l, cc), asg | (1u32 << (l as u32)), xx, y, r) == resid32(ts, a, b, c, asg,
            xx, y, r) ^ (if dot(a[l], xx) && bit(bb, y) { cc } else { 0u16 }),
{
    let asg2 = asg | (1u32 << (l as u32));
    let tl = l as u32;
    let f = aterm(a, b, c, asg, true, xx, y);
    let g = aterm(a, b.update(l, bb), c.update(l, cc), asg2, true, xx, y);
    let s = if dot(a[l], xx) && bit(bb, y) { cc } else { 0u16 };
    let d = |t: int| if t == l { s } else { 0u16 };
    assert forall|t: int| 0 <= t < r implies #[trigger] g(t) == f(t) ^ d(t) by {
        let tt = t as u32;
        assert(tl < 32 && tt < 32 ==> (((asg | (1u32 << tl)) >> tt) & 1u32 == 1u32) == ((((asg >> tt) & 1u32) == 1u32)
            || tt == tl)) by (bit_vector);
        let v = f(t);
        assert(v ^ 0u16 == v && 0u16 ^ s == s) by (bit_vector);
    }
    lemma_tsum_xor(f, d, g, 0, r);
    lemma_tsum_point(d, l, s, r);
    let p = tsum(f, 0, r);
    let t0 = crate::tensor::tx(ts, xx, y);
    assert(t0 ^ (p ^ s) == (t0 ^ p) ^ s) by (bit_vector);
}

/// The sum of a function that is zero except at l.
pub proof fn lemma_tsum_point(d: spec_fn(int) -> u16, l: int, s: u16, n: int)
    requires
        0 <= l < n,
        d(l) == s,
        forall|t: int| t != l ==> #[trigger] d(t) == 0u16,
    ensures
        tsum(d, 0, n) == s,
    decreases n,
{
    if n - 1 == l {
        lemma_tsum_zero(d, 0, l);
        assert(0u16 ^ s == s) by (bit_vector);
    } else {
        lemma_tsum_point(d, l, s, n - 1);
        assert(s ^ 0u16 == s) by (bit_vector);
    }
}

/// The count of X drops by one when an unassigned term that reaches X becomes assigned.
pub proof fn lemma_ccount_assign(a: Seq<u16>, asg: u32, l: int, xx: u16, n: int)
    requires
        0 <= l < 32,
        0 <= n <= 32,
        !abit(asg, l),
    ensures
        ccount(reaches(a, asg | (1u32 << (l as u32)), xx), n) + (if l < n && dot(a[l], xx) { 1nat } else { 0nat })
            == ccount(reaches(a, asg, xx), n),
    decreases n,
{
    if n > 0 {
        lemma_ccount_assign(a, asg, l, xx, n - 1);
        let tl = l as u32;
        let tt = (n - 1) as u32;
        assert(tl < 32 && tt < 32 ==> (((asg | (1u32 << tl)) >> tt) & 1u32 == 1u32) == ((((asg >> tt) & 1u32) == 1u32)
            || tt == tl)) by (bit_vector);
    }
}

/// Adding b c^T to the rows and c b^T to the columns keeps them transposed and below 512.
pub proof fn lemma_add_outer_transposed(rows: Seq<u16>, cols: Seq<u16>, bb: u16, cc: u16)
    requires
        transposed(rows, cols),
        forall|j: int| 0 <= j < 9 ==> #[trigger] rows[j] < 512,
        forall|j: int| 0 <= j < 9 ==> #[trigger] cols[j] < 512,
        bb < 512,
        cc < 512,
    ensures
        transposed(add_outer(rows, bb, cc), add_outer(cols, cc, bb)),
        forall|j: int| 0 <= j < 9 ==> #[trigger] add_outer(rows, bb, cc)[j] < 512,
        forall|j: int| 0 <= j < 9 ==> #[trigger] add_outer(cols, cc, bb)[j] < 512,
{
    assert forall|y: int, z: int| 0 <= y < 9 && 0 <= z < 9 implies #[trigger] bit(add_outer(cols, cc, bb)[z], y) == bit(
        add_outer(rows, bb, cc)[y],
        z,
    ) by {
        let p = cols[z];
        let q = rows[y];
        let ty = y as u16;
        let tz = z as u16;
        assert(bit(cols[z], y) == bit(rows[y], z));
        assert(ty < 16 && tz < 16 && (((p >> ty) & 1u16 == 1u16) == ((q >> tz) & 1u16 == 1u16)) ==> ((((p ^ (if (cc
            >> tz) & 1u16 == 1u16 { bb } else { 0u16 })) >> ty) & 1u16 == 1u16) == (((q ^ (if (bb >> ty) & 1u16 == 1u16 {
            cc
        } else {
            0u16
        })) >> tz) & 1u16 == 1u16))) by (bit_vector);
    }
    assert forall|j: int| 0 <= j < 9 implies #[trigger] add_outer(rows, bb, cc)[j] < 512 by {
        let v = rows[j];
        assert(v < 512u16 && cc < 512u16 ==> (v ^ cc) < 512u16 && (v ^ 0u16) < 512u16) by (bit_vector);
    }
    assert forall|j: int| 0 <= j < 9 implies #[trigger] add_outer(cols, cc, bb)[j] < 512 by {
        let v = cols[j];
        assert(v < 512u16 && bb < 512u16 ==> (v ^ bb) < 512u16 && (v ^ 0u16) < 512u16) by (bit_vector);
    }
}

/// u[x] - 1 for every x in xs (the count update of ckern's apply), in a loop that reads xs through a reference of
/// its own.  Change: a function of its own (the compiler keeps the list's address in registers).
fn sub_term(u: &mut Vec<i16>, xs: &Vec<u16>, xl: usize)
    requires
        old(u).len() == xl,
        forall|i: int| 0 <= i < xs.len() ==> 1 <= #[trigger] xs[i] < xl,
        forall|i: int, j: int| 0 <= i < j < xs.len() ==> #[trigger] xs[i] < #[trigger] xs[j],
        forall|x: int| 1 <= x < xl ==> 0 <= #[trigger] old(u)[x] <= 32,
    ensures
        final(u).len() == xl,
        forall|x: int| 0 <= x < xl ==> #[trigger] final(u)[x] == (if among(xs@, xs.len() as int, x) {
            old(u)[x] - 1
        } else {
            old(u)[x] as int
        }),
{
    let ghost u0 = u@;
    let n = xs.len();
    let mut i: usize = 0;
    while i < n
        invariant
            n == xs.len(),
            i <= n,
            u.len() == xl,
            u0.len() == xl,
            forall|i2: int| 0 <= i2 < xs.len() ==> 1 <= #[trigger] xs[i2] < xl,
            forall|i2: int, j: int| 0 <= i2 < j < xs.len() ==> #[trigger] xs[i2] < #[trigger] xs[j],
            forall|x: int| 1 <= x < xl ==> 0 <= #[trigger] u0[x] <= 32,
            forall|x: int| 0 <= x < xl ==> #[trigger] u[x] == (if among(xs@, i as int, x) {
                u0[x] - 1
            } else {
                u0[x] as int
            }),
        decreases n - i,
    {
        let x = xs[i] as usize;
        proof {
            assert(1 <= xs[i as int] < xl);
            assert(!among(xs@, i as int, x as int)) by {
                if among(xs@, i as int, x as int) {
                    let j = choose|j: int| 0 <= j < i && xs@[j] as int == x as int;
                    assert(xs[j] < xs[i as int]);
                }
            }
        }
        let ux = u[x];
        u.set(x, ux - 1);
        proof {
            assert forall|y: int| 0 <= y < xl implies #[trigger] u[y] == (if among(xs@, (i + 1) as int, y) {
                u0[y] - 1
            } else {
                u0[y] as int
            }) by {
                if y != x as int {
                    if among(xs@, (i + 1) as int, y) {
                        let j = choose|j: int| 0 <= j < i + 1 && xs@[j] as int == y;
                        assert(j != i);
                    }
                } else {
                    assert(xs@[i as int] as int == y);
                }
            }
        }
        i = i + 1;
    }
}

/// u[x] + 1 for every x in xs (the count update of ckern's unapply); see sub_term.
fn add_back(u: &mut Vec<i16>, xs: &Vec<u16>, xl: usize)
    requires
        old(u).len() == xl,
        forall|i: int| 0 <= i < xs.len() ==> 1 <= #[trigger] xs[i] < xl,
        forall|i: int, j: int| 0 <= i < j < xs.len() ==> #[trigger] xs[i] < #[trigger] xs[j],
        forall|x: int| 1 <= x < xl ==> 0 <= #[trigger] old(u)[x] <= 32,
    ensures
        final(u).len() == xl,
        forall|x: int| 0 <= x < xl ==> #[trigger] final(u)[x] == (if among(xs@, xs.len() as int, x) {
            old(u)[x] + 1
        } else {
            old(u)[x] as int
        }),
{
    let ghost u0 = u@;
    let n = xs.len();
    let mut i: usize = 0;
    while i < n
        invariant
            n == xs.len(),
            i <= n,
            u.len() == xl,
            u0.len() == xl,
            forall|i2: int| 0 <= i2 < xs.len() ==> 1 <= #[trigger] xs[i2] < xl,
            forall|i2: int, j: int| 0 <= i2 < j < xs.len() ==> #[trigger] xs[i2] < #[trigger] xs[j],
            forall|x: int| 1 <= x < xl ==> 0 <= #[trigger] u0[x] <= 32,
            forall|x: int| 0 <= x < xl ==> #[trigger] u[x] == (if among(xs@, i as int, x) {
                u0[x] + 1
            } else {
                u0[x] as int
            }),
        decreases n - i,
    {
        let x = xs[i] as usize;
        proof {
            assert(1 <= xs[i as int] < xl);
            assert(!among(xs@, i as int, x as int)) by {
                if among(xs@, i as int, x as int) {
                    let j = choose|j: int| 0 <= j < i && xs@[j] as int == x as int;
                    assert(xs[j] < xs[i as int]);
                }
            }
        }
        let ux = u[x];
        u.set(x, ux + 1);
        proof {
            assert forall|y: int| 0 <= y < xl implies #[trigger] u[y] == (if among(xs@, (i + 1) as int, y) {
                u0[y] + 1
            } else {
                u0[y] as int
            }) by {
                if y != x as int {
                    if among(xs@, (i + 1) as int, y) {
                        let j = choose|j: int| 0 <= j < i + 1 && xs@[j] as int == y;
                        assert(j != i);
                    }
                } else {
                    assert(xs@[i as int] as int == y);
                }
            }
        }
        i = i + 1;
    }
}

/// The functionals in xs move to level child, with their old level in prev at child * xl + x (the level update of
/// ckern's apply), in a loop that reads xs through a reference of its own.
fn enter_levels(lvl: &mut Vec<u8>, prev: &mut Vec<u8>, xs: &Vec<u16>, child: usize, xl: usize)
    requires
        old(lvl).len() == xl,
        old(prev).len() == 33 * xl,
        child <= 32,
        forall|i: int| 0 <= i < xs.len() ==> 1 <= #[trigger] xs[i] < xl,
        forall|i: int, j: int| 0 <= i < j < xs.len() ==> #[trigger] xs[i] < #[trigger] xs[j],
    ensures
        final(lvl).len() == xl,
        final(prev).len() == 33 * xl,
        forall|x: int| 0 <= x < xl ==> #[trigger] final(lvl)[x] == (if among(xs@, xs.len() as int, x) {
            child as u8
        } else {
            old(lvl)[x]
        }),
        forall|x: int| 0 <= x < xl && among(xs@, xs.len() as int, x) ==> #[trigger] final(prev)[child * xl + x] == old(
            lvl)[x],
        forall|j: int| 0 <= j < 33 * xl && !(child * xl <= j < child * xl + xl) ==> #[trigger] final(prev)[j] == old(
            prev)[j],
{
    let ghost lvl0 = lvl@;
    let ghost prev0 = prev@;
    let n = xs.len();
    let mut i: usize = 0;
    while i < n
        invariant
            n == xs.len(),
            i <= n,
            child <= 32,
            lvl.len() == xl,
            prev.len() == 33 * xl,
            lvl0.len() == xl,
            prev0.len() == 33 * xl,
            forall|i2: int| 0 <= i2 < xs.len() ==> 1 <= #[trigger] xs[i2] < xl,
            forall|i2: int, j: int| 0 <= i2 < j < xs.len() ==> #[trigger] xs[i2] < #[trigger] xs[j],
            forall|x: int| 0 <= x < xl ==> #[trigger] lvl[x] == (if among(xs@, i as int, x) {
                child as u8
            } else {
                lvl0[x]
            }),
            forall|x: int| 0 <= x < xl && among(xs@, i as int, x) ==> #[trigger] prev[child * xl + x] == lvl0[x],
            forall|j: int| 0 <= j < 33 * xl && !(child * xl <= j < child * xl + xl) ==> #[trigger] prev[j] == prev0[j],
        decreases n - i,
    {
        let x = xs[i] as usize;
        proof {
            assert(1 <= x < xl);
            assert(!among(xs@, i as int, x as int)) by {
                if among(xs@, i as int, x as int) {
                    let j = choose|j: int| 0 <= j < i && xs@[j] as int == x as int;
                    assert(xs[j] < xs[i as int]);
                }
            }
            crate::kload::lemma_slot_div(child as int, x as int, xl as int, 33);
        }
        let p = lvl[x];
        let ghost pr = prev@;
        prev.set(child * xl + x, p);
        lvl.set(x, child as u8);
        proof {
            assert forall|y: int| 0 <= y < xl && among(xs@, (i + 1) as int, y) implies #[trigger] prev[child * xl + y]
                == lvl0[y] by {
                crate::kload::lemma_slot_div(child as int, y, xl as int, 33);
                if y != x as int {
                    let j = choose|j: int| 0 <= j < i + 1 && xs@[j] as int == y;
                    assert(j != i);
                    assert(among(xs@, i as int, y));
                    if child * xl + y == child * xl + x {
                    }
                    assert(pr[child * xl + y] == lvl0[y]);
                }
            }
            assert forall|y: int| 0 <= y < xl implies #[trigger] lvl[y] == (if among(xs@, (i + 1) as int, y) {
                child as u8
            } else {
                lvl0[y]
            }) by {
                if y != x as int && among(xs@, (i + 1) as int, y) {
                    let j = choose|j: int| 0 <= j < i + 1 && xs@[j] as int == y;
                    assert(j != i);
                }
                if y == x as int {
                    assert(xs@[i as int] as int == y);
                }
            }
        }
        i = i + 1;
    }
}

/// The functionals in xs go back to their level in prev (the level update of ckern's unapply), in a loop that reads
/// xs through a reference of its own.
fn leave_levels(lvl: &mut Vec<u8>, prev: &Vec<u8>, xs: &Vec<u16>, child: usize, xl: usize)
    requires
        old(lvl).len() == xl,
        prev.len() == 33 * xl,
        child <= 32,
        forall|i: int| 0 <= i < xs.len() ==> 1 <= #[trigger] xs[i] < xl,
        forall|i: int, j: int| 0 <= i < j < xs.len() ==> #[trigger] xs[i] < #[trigger] xs[j],
    ensures
        final(lvl).len() == xl,
        forall|x: int| 0 <= x < xl ==> #[trigger] final(lvl)[x] == (if among(xs@, xs.len() as int, x) {
            prev[child * xl + x]
        } else {
            old(lvl)[x]
        }),
{
    let ghost lvl0 = lvl@;
    let n = xs.len();
    let mut i: usize = 0;
    while i < n
        invariant
            n == xs.len(),
            i <= n,
            child <= 32,
            lvl.len() == xl,
            prev.len() == 33 * xl,
            lvl0.len() == xl,
            forall|i2: int| 0 <= i2 < xs.len() ==> 1 <= #[trigger] xs[i2] < xl,
            forall|i2: int, j: int| 0 <= i2 < j < xs.len() ==> #[trigger] xs[i2] < #[trigger] xs[j],
            forall|x: int| 0 <= x < xl ==> #[trigger] lvl[x] == (if among(xs@, i as int, x) {
                prev[child * xl + x]
            } else {
                lvl0[x]
            }),
        decreases n - i,
    {
        let x = xs[i] as usize;
        proof {
            assert(1 <= x < xl);
            assert(!among(xs@, i as int, x as int)) by {
                if among(xs@, i as int, x as int) {
                    let j = choose|j: int| 0 <= j < i && xs@[j] as int == x as int;
                    assert(xs[j] < xs[i as int]);
                }
            }
            crate::kload::lemma_slot_div(child as int, x as int, xl as int, 33);
        }
        let p = prev[child * xl + x];
        lvl.set(x, p);
        proof {
            assert forall|y: int| 0 <= y < xl implies #[trigger] lvl[y] == (if among(xs@, (i + 1) as int, y) {
                prev[child * xl + y]
            } else {
                lvl0[y]
            }) by {
                if y != x as int && among(xs@, (i + 1) as int, y) {
                    let j = choose|j: int| 0 <= j < i + 1 && xs@[j] as int == y;
                    assert(j != i);
                }
                if y == x as int {
                    assert(xs@[i as int] as int == y);
                }
            }
        }
        i = i + 1;
    }
}

impl Kern {
    /// Assign the unassigned term l the pair (b, c) (ckern's apply, with the bit of l in assigned set here).
    #[verifier::loop_isolation(false)]
    pub fn apply(&mut self, l: usize, bb: u16, cc: u16)
        requires
            old(self).state_ok(),
            l < old(self).r,
            !abit(old(self).assigned, l as int),
            1 <= bb < 512,
            1 <= cc < 512,
        ensures
            final(self).state_ok(),
            final(self).same_tables(old(self)),
            final(self).assigned == old(self).assigned | (1u32 << (l as u32)),
            final(self).bsel@ == old(self).bsel@.update(l as int, bb),
            final(self).csel@ == old(self).csel@.update(l as int, cc),
            flipped(old(self).res@, final(self).res@, old(self).tg.xs_of[old(self).a[l as int] as int]@, bb, cc),
            flipped(old(self).rest@, final(self).rest@, old(self).tg.xs_of[old(self).a[l as int] as int]@, cc, bb),
    {
        let ghost old_self = *self;
        let v = self.a[l] as usize;
        proof {
            assert(1 <= self.a[l as int] < self.tg.xl);
        }
        crate::resid::flip(&mut self.res, &mut self.rest, &self.tg.xs_of[v], bb, cc);
        let n = self.tg.xs_of[v].len();
        let ghost u0 = self.u@;
        proof {
            assert forall|x: int| 1 <= x < self.tg.xl implies u0[x] as int == ccount(reaches(self.a@, self.assigned,
                x as u16), self.r as int) by {
                assert(old_self.x_ok(x));
            }
        }
        proof {
            assert forall|i: int| 0 <= i < self.tg.xs_of[v as int].len() implies 1 <= #[trigger] self.tg.xs_of[v as
                int][i] < self.tg.xl by {
            }
            assert forall|i: int, j: int| 0 <= i < j < self.tg.xs_of[v as int].len() implies #[trigger] self.tg.xs_of[v as
                int][i] < #[trigger] self.tg.xs_of[v as int][j] by {
            }
            assert forall|x: int| 1 <= x < self.tg.xl implies 0 <= #[trigger] u0[x] <= 32 by {
                lemma_ccount_le32(reaches(self.a@, self.assigned, x as u16), self.r as int);
            }
        }
        sub_term(&mut self.u, &self.tg.xs_of[v], self.tg.xl);

        let ghost asg0 = self.assigned;
        self.assigned = self.assigned | (1u32 << (l as u32));
        self.bsel.set(l, bb);
        self.csel.set(l, cc);
        proof {
            let lt = l as int;
            let tl = l as u32;
            assert forall|t: int| self.r <= t < 32 implies !#[trigger] abit(self.assigned, t) by {
                let tt = t as u32;
                assert(!abit(asg0, t));
                assert(tl < 32 && tt < 32 && tt != tl ==> (((asg0 | (1u32 << tl)) >> tt) & 1u32 == 1u32) == (((asg0 >> tt)
                    & 1u32) == 1u32)) by (bit_vector);
            }
            assert forall|t: int| 0 <= t < self.r && #[trigger] abit(self.assigned, t) implies 1 <= self.bsel[t] < 512
                && 1 <= self.csel[t] < 512 by {
                let tt = t as u32;
                assert(tl < 32 && tt < 32 && tt != tl ==> (((asg0 | (1u32 << tl)) >> tt) & 1u32 == 1u32) == (((asg0 >> tt)
                    & 1u32) == 1u32)) by (bit_vector);
                if t != lt {
                    assert(abit(asg0, t));
                }
            }
            assert forall|x: int| 1 <= x < self.tg.xl implies #[trigger] self.x_ok(x) by {
                assert(old_self.x_ok(x));
                let xx = x as u16;
                assert(crate::resid::among(self.tg.xs_of[v as int]@, n as int, x) == dot(v as u16, xx)) by {
                    if crate::resid::among(self.tg.xs_of[v as int]@, n as int, x) {
                        let j = choose|j: int| 0 <= j < n && self.tg.xs_of[v as int]@[j] as int == x;
                        assert(dot(v as u16, self.tg.xs_of[v as int][j]));
                    }
                }
                assert(self.a@[lt] == v as u16);
                lemma_add_outer_transposed(old_self.res[x]@, old_self.rest[x]@, bb, cc);
                assert forall|y: int| 0 <= y < 9 implies #[trigger] self.res[x]@[y] == resid32(self.tg.ts@, self.a@,
                    self.bsel@, self.csel@, self.assigned, xx, y, self.r as int) by {
                    lemma_resid32_assign(self.tg.ts@, self.a@, old_self.bsel@, old_self.csel@, asg0, lt, bb, cc, xx, y,
                        self.r as int);
                    let w = old_self.res[x]@[y];
                    assert(w ^ 0u16 == w) by (bit_vector);
                }
                lemma_ccount_assign(self.a@, asg0, lt, xx, self.r as int);
            }
        }
    }
}

impl Kern {
    /// Undo the assignment of term l (ckern's unapply, clearing the bit of l in assigned here).
    #[verifier::loop_isolation(false)]
    pub fn unapply(&mut self, l: usize, bb: u16, cc: u16)
        requires
            old(self).state_ok(),
            l < old(self).r,
            abit(old(self).assigned, l as int),
            old(self).bsel[l as int] == bb,
            old(self).csel[l as int] == cc,
        ensures
            final(self).state_ok(),
            final(self).same_tables(old(self)),
            final(self).assigned == old(self).assigned & !(1u32 << (l as u32)),
            final(self).bsel@ == old(self).bsel@,
            final(self).csel@ == old(self).csel@,
            flipped(old(self).res@, final(self).res@, old(self).tg.xs_of[old(self).a[l as int] as int]@, bb, cc),
            flipped(old(self).rest@, final(self).rest@, old(self).tg.xs_of[old(self).a[l as int] as int]@, cc, bb),
    {
        let ghost old_self = *self;
        let v = self.a[l] as usize;
        proof {
            assert(1 <= self.a[l as int] < self.tg.xl);
            assert(1 <= bb < 512 && 1 <= cc < 512);
        }
        crate::resid::flip(&mut self.res, &mut self.rest, &self.tg.xs_of[v], bb, cc);
        let n = self.tg.xs_of[v].len();
        let ghost u0 = self.u@;
        let ghost asg = self.assigned;
        let tl = l as u32;
        let ghost asg2 = asg & !(1u32 << tl);
        proof {
            assert(asg2 | (1u32 << tl) == asg && !abit(asg2, l as int)) by {
                assert(tl < 32 && (asg >> tl) & 1u32 == 1u32 ==> ((asg & !(1u32 << tl)) | (1u32 << tl)) == asg && !(((asg
                    & !(1u32 << tl)) >> tl) & 1u32 == 1u32)) by (bit_vector);
            }
            assert forall|x: int| 1 <= x < self.tg.xl implies u0[x] as int == ccount(reaches(self.a@, asg, x as u16),
                self.r as int) by {
                assert(old_self.x_ok(x));
            }
        }
        proof {
            assert forall|i: int| 0 <= i < self.tg.xs_of[v as int].len() implies 1 <= #[trigger] self.tg.xs_of[v as
                int][i] < self.tg.xl by {
            }
            assert forall|i: int, j: int| 0 <= i < j < self.tg.xs_of[v as int].len() implies #[trigger] self.tg.xs_of[v as
                int][i] < #[trigger] self.tg.xs_of[v as int][j] by {
            }
            assert forall|x: int| 1 <= x < self.tg.xl implies 0 <= #[trigger] u0[x] <= 32 by {
                lemma_ccount_le32(reaches(self.a@, asg, x as u16), self.r as int);
            }
        }
        add_back(&mut self.u, &self.tg.xs_of[v], self.tg.xl);

        self.assigned = self.assigned & !(1u32 << tl);
        proof {
            let lt = l as int;
            assert(self.assigned == asg2);
            assert forall|t: int| self.r <= t < 32 implies !#[trigger] abit(self.assigned, t) by {
                let tt = t as u32;
                assert(!abit(asg, t));
                assert(tt < 32 && !(((asg >> tt) & 1u32) == 1u32) ==> !((((asg & !(1u32 << tl)) >> tt) & 1u32) == 1u32))
                    by (bit_vector);
            }
            assert forall|t: int| 0 <= t < self.r && #[trigger] abit(self.assigned, t) implies 1 <= self.bsel[t] < 512
                && 1 <= self.csel[t] < 512 by {
                let tt = t as u32;
                assert(tt < 32 && ((((asg & !(1u32 << tl)) >> tt) & 1u32) == 1u32) ==> (((asg >> tt) & 1u32) == 1u32))
                    by (bit_vector);
                assert(abit(asg, t));
            }
            assert(self.bsel@.update(lt, bb) == self.bsel@);
            assert(self.csel@.update(lt, cc) == self.csel@);
            assert forall|x: int| 1 <= x < self.tg.xl implies #[trigger] self.x_ok(x) by {
                assert(old_self.x_ok(x));
                let xx = x as u16;
                assert(crate::resid::among(self.tg.xs_of[v as int]@, n as int, x) == dot(v as u16, xx)) by {
                    if crate::resid::among(self.tg.xs_of[v as int]@, n as int, x) {
                        let j = choose|j: int| 0 <= j < n && self.tg.xs_of[v as int]@[j] as int == x;
                        assert(dot(v as u16, self.tg.xs_of[v as int][j]));
                    }
                }
                assert(self.a@[lt] == v as u16);
                lemma_add_outer_transposed(old_self.res[x]@, old_self.rest[x]@, bb, cc);
                assert forall|y: int| 0 <= y < 9 implies #[trigger] self.res[x]@[y] == resid32(self.tg.ts@, self.a@,
                    self.bsel@, self.csel@, self.assigned, xx, y, self.r as int) by {
                    lemma_resid32_assign(self.tg.ts@, self.a@, self.bsel@, self.csel@, asg2, lt, bb, cc, xx, y,
                        self.r as int);
                    let w = old_self.res[x]@[y];
                    let s0 = if dot(self.a@[lt], xx) && bit(bb, y) { cc } else { 0u16 };
                    let p = resid32(self.tg.ts@, self.a@, self.bsel@, self.csel@, asg2, xx, y, self.r as int);
                    assert(asg2 | (1u32 << (lt as u32)) == asg);
                    assert(w == p ^ s0);
                    assert((p ^ s0) ^ s0 == p && (p ^ 0u16) == p && w ^ 0u16 == w) by (bit_vector);
                }
                lemma_ccount_assign(self.a@, asg2, lt, xx, self.r as int);
            }
        }
    }
}

proof fn lemma_ccount_le32(p: spec_fn(int) -> bool, n: int)
    requires
        0 <= n <= 32,
    ensures
        ccount(p, n) <= 32,
{
    lemma_ccount_bound(p, n);
}

impl Kern {
    /// ckern's level bookkeeping in apply: the functionals that term l reaches move to level child, with their old
    /// level in prev; the valid bits of level child are cleared; the snapshot of level child is the residual.  Change:
    /// a loop of its own (ckern: in the loop of apply).
    #[verifier::loop_isolation(false)]
    pub fn enter(&mut self, l: usize, child: usize)
        requires
            old(self).state_ok(),
            old(self).cache_base(),
            child == old(self).dep@ + 1,
            child <= 32,
            l < old(self).r,
            forall|x: int| 1 <= x < old(self).tg.xl ==> #[trigger] old(self).lvl[x] < child,
            forall|x: int| 1 <= x < old(self).tg.xl && !old(self).touched(l as int, x) ==> #[trigger] old(self).res[x]@
                == old(self).hres@[old(self).lvl[x] as int][x]@ && old(self).rest[x]@ == old(self).hrest@[old(
                self).lvl[x] as int][x]@,
        ensures
            final(self).cache_ok(),
            final(self).dep@ == child,
            final(self).hres@ == old(self).hres@.push(old(self).res@),
            final(self).hrest@ == old(self).hrest@.push(old(self).rest@),
            forall|x: int| 0 <= x < old(self).tg.xl ==> #[trigger] final(self).lvl[x] == (if old(self).touched(l as int, x) {
                child as u8
            } else {
                old(self).lvl[x]
            }),
            forall|x: int| 1 <= x < old(self).tg.xl && old(self).touched(l as int, x) ==> #[trigger] final(self).prev[child
                * old(self).tg.xl + x] == old(self).lvl[x],
            forall|j: int| 0 <= j < child * old(self).tg.xl ==> #[trigger] final(self).prev[j] == old(self).prev[j],
            final(self).prev.len() == old(self).prev.len(),
            final(self).lvl.len() == old(self).lvl.len(),
            final(self).tg == old(self).tg,
            final(self).r == old(self).r,
            final(self).a@ == old(self).a@,
            final(self).res@ == old(self).res@,
            final(self).rest@ == old(self).rest@,
            final(self).u@ == old(self).u@,
            final(self).assigned == old(self).assigned,
            final(self).bsel@ == old(self).bsel@,
            final(self).csel@ == old(self).csel@,
            final(self).grp@ == old(self).grp@,
            final(self).gsz@ == old(self).gsz@,
            final(self).killer@ == old(self).killer@,
            final(self).nodes == old(self).nodes,
            final(self).maxnodes == old(self).maxnodes,
            final(self).found == old(self).found,
            final(self).sol_b@ == old(self).sol_b@,
            final(self).sol_c@ == old(self).sol_c@,
            final(self).aborted == old(self).aborted,
            final(self).fast_dead == old(self).fast_dead,
            final(self).nw == old(self).nw,
            final(self).rk_c@ == old(self).rk_c@,
            final(self).info_c@ == old(self).info_c@,
            final(self).col_c@ == old(self).col_c@,
            final(self).row_c@ == old(self).row_c@,
    {
        let ghost s0 = *self;
        let xl = self.tg.xl;
        let v = self.a[l] as usize;
        proof {
            assert(1 <= self.a[l as int] < xl);
        }
        let n = self.tg.xs_of[v].len();
        proof {
            assert forall|i: int| 0 <= i < self.tg.xs_of[v as int].len() implies 1 <= #[trigger] self.tg.xs_of[v as
                int][i] < self.tg.xl by {
            }
            assert forall|i: int, j: int| 0 <= i < j < self.tg.xs_of[v as int].len() implies #[trigger] self.tg.xs_of[v as
                int][i] < #[trigger] self.tg.xs_of[v as int][j] by {
            }
        }
        enter_levels(&mut self.lvl, &mut self.prev, &self.tg.xs_of[v], child, xl);

        let nw = self.nw;
        proof {
            crate::kload::lemma_slot_div(child as int, 0, nw as int, 33);
            assert(child * nw + nw <= 33 * nw) by (nonlinear_arith)
                requires
                    child <= 32,
                    nw >= 1,
            ;
        }
        let mut w: usize = 0;
        while w < nw
            invariant
                w <= nw,
                nw == self.nw,
                1 <= nw <= 8,
                child * nw + nw <= 33 * nw,
                self.rk_valid.len() == 33 * nw,
                self.info_valid.len() == 33 * nw,
                forall|j: int| 0 <= j < w ==> #[trigger] self.rk_valid[child * nw + j] == 0,
                forall|j: int| 0 <= j < w ==> #[trigger] self.info_valid[child * nw + j] == 0,
                forall|j: int| 0 <= j < 33 * nw && !(child * nw <= j < child * nw + w) ==> #[trigger] self.rk_valid[j]
                    == s0.rk_valid[j],
                forall|j: int| 0 <= j < 33 * nw && !(child * nw <= j < child * nw + w) ==> #[trigger] self.info_valid[j]
                    == s0.info_valid[j],
            decreases nw - w,
        {
            self.rk_valid.set(child * nw + w, 0);
            self.info_valid.set(child * nw + w, 0);
            w = w + 1;
        }
        self.dep = Ghost(child as int);
        self.hres = Ghost(s0.hres@.push(s0.res@));
        self.hrest = Ghost(s0.hrest@.push(s0.rest@));
        proof {
            let d = child as int;
            assert(child * xl <= 33 * xl) by (nonlinear_arith)
                requires
                    child <= 32,
            ;
            assert forall|x: int| 1 <= x < xl implies among(self.tg.xs_of[v as int]@, n as int, x) == s0.touched(l as int, x) by {
                assert(s0.a@[l as int] == (v as int) as u16);
                if among(self.tg.xs_of[v as int]@, n as int, x) {
                    let j = choose|j: int| 0 <= j < n && self.tg.xs_of[v as int]@[j] as int == x;
                    assert(dot(v as u16, self.tg.xs_of[v as int][j]));
                }
                if s0.touched(l as int, x) {
                    assert(dot((v as int) as u16, x as u16));
                }
            }
            assert forall|lv: int| 0 <= lv <= d implies #[trigger] self.hres@[lv].len() == xl && self.hrest@[lv].len() == xl by {
            }
            assert forall|x: int| 1 <= x < xl implies #[trigger] self.lvl[x] <= d by {
            }
            assert forall|x: int| 1 <= x < xl implies #[trigger] self.res[x]@ == self.hres@[self.lvl[x] as int][x]@ && self.rest[x]@
                == self.hrest@[self.lvl[x] as int][x]@ by {
                if !s0.touched(l as int, x) {
                    assert(s0.res[x]@ == s0.hres@[s0.lvl[x] as int][x]@);
                }
            }
            assert forall|x: int| 1 <= x < xl implies #[trigger] self.rest[x]@ == self.hrest@[self.lvl[x] as int][x]@ by {
                assert(self.res[x]@ == self.hres@[self.lvl[x] as int][x]@);
            }
            // the entries of the levels below child are those of s0; level child has no valid entry
            assert forall|lv: int, x: int| 0 <= lv <= d && 1 <= x < xl implies #[trigger] self.rk_ok(lv, x) && self.inf_ok(lv, x) by {
                crate::kload::lemma_slot_div(lv, x / 64, nw as int, 33);
                if lv < d {
                    assert(s0.rk_ok(lv, x) && s0.inf_ok(lv, x));
                    assert(lv * nw + x / 64 < child * nw) by (nonlinear_arith)
                        requires
                            lv < child,
                            0 <= x / 64 < nw,
                    ;
                    assert(self.rk_valid[lv * nw + x / 64] == s0.rk_valid[lv * nw + x / 64]);
                    assert(self.info_valid[lv * nw + x / 64] == s0.info_valid[lv * nw + x / 64]);
                    assert(self.slot(lv, x) == s0.slot(lv, x));
                    assert(self.hres@[lv] == s0.hres@[lv] && self.hrest@[lv] == s0.hrest@[lv]);
                    if vbit(self.rk_valid@, nw as int, lv, x) {
                        let (bas, gk, gr) = choose|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| #[trigger] rank_witness(
                            s0.hres@[lv][x]@,
                            bas,
                            gk,
                            gr,
                            s0.rk_c[s0.slot(lv, x)] as nat,
                        );
                        assert(rank_witness(self.hres@[lv][x]@, bas, gk, gr, self.rk_c[self.slot(lv, x)] as nat));
                    }
                } else {
                    assert(self.rk_valid[child * nw + x / 64] == 0 && self.info_valid[child * nw + x / 64] == 0);
                    let sx = (x % 64) as u64;
                    assert((0u64 >> sx) & 1u64 == 0u64) by (bit_vector);
                }
            }
            assert(self.hres@.len() == d + 1 && self.hrest@.len() == d + 1);
            assert(self.hres@[d] == self.res@);
            assert(self.res.len() == xl && self.rest.len() == xl);
            assert(self.lvl.len() == xl);
            assert(self.prev.len() == 33 * xl);
            assert(self.rk_valid.len() == 33 * self.nw && self.info_valid.len() == 33 * self.nw);
            assert(self.rk_c.len() == 33 * xl && self.info_c.len() == 33 * xl);
            assert(self.col_c.len() == 33 * xl && self.row_c.len() == 33 * xl);
            assert(1 <= self.nw <= 8 && xl <= 64 * self.nw);
            assert forall|lv: int, x: int| 0 <= lv <= d && 1 <= x < xl implies #[trigger] self.rk_ok(lv, x) by {
                assert(self.rk_ok(lv, x) && self.inf_ok(lv, x));
            }
            assert forall|lv: int, x: int| 0 <= lv <= d && 1 <= x < xl implies #[trigger] self.inf_ok(lv, x) by {
                assert(self.rk_ok(lv, x) && self.inf_ok(lv, x));
            }
        }
    }

    /// ckern's level bookkeeping in unapply: the functionals that term l reaches go back to their level in prev; the
    /// snapshot of level child is dropped.  Change: a loop of its own (ckern: in the loop of unapply).
    #[verifier::loop_isolation(false)]
    pub fn leave(&mut self, l: usize, child: usize)
        requires
            old(self).state_ok(),
            old(self).cache_base(),
            old(self).dep@ == child,
            1 <= child <= 32,
            l < old(self).r,
            forall|x: int| 1 <= x < old(self).tg.xl && old(self).touched(l as int, x) ==> #[trigger] old(self).prev[child
                * old(self).tg.xl + x] < child && old(self).res[x]@ == old(self).hres@[old(self).prev[child * old(
                self).tg.xl + x] as int][x]@ && old(self).rest[x]@ == old(self).hrest@[old(self).prev[child * old(
                self).tg.xl + x] as int][x]@,
            forall|x: int| 1 <= x < old(self).tg.xl && !old(self).touched(l as int, x) ==> #[trigger] old(self).lvl[x] < child
                && old(self).res[x]@ == old(self).hres@[old(self).lvl[x] as int][x]@ && old(self).rest[x]@ == old(
                self).hrest@[old(self).lvl[x] as int][x]@,
        ensures
            final(self).cache_ok(),
            final(self).dep@ == child - 1,
            final(self).hres@ == old(self).hres@.subrange(0, child as int),
            final(self).hrest@ == old(self).hrest@.subrange(0, child as int),
            forall|x: int| 0 <= x < old(self).tg.xl ==> #[trigger] final(self).lvl[x] == (if old(self).touched(l as int, x) {
                old(self).prev[child * old(self).tg.xl + x]
            } else {
                old(self).lvl[x]
            }),
            final(self).lvl.len() == old(self).lvl.len(),
            final(self).prev@ == old(self).prev@,
            final(self).tg == old(self).tg,
            final(self).r == old(self).r,
            final(self).a@ == old(self).a@,
            final(self).res@ == old(self).res@,
            final(self).rest@ == old(self).rest@,
            final(self).u@ == old(self).u@,
            final(self).assigned == old(self).assigned,
            final(self).bsel@ == old(self).bsel@,
            final(self).csel@ == old(self).csel@,
            final(self).grp@ == old(self).grp@,
            final(self).gsz@ == old(self).gsz@,
            final(self).killer@ == old(self).killer@,
            final(self).nodes == old(self).nodes,
            final(self).maxnodes == old(self).maxnodes,
            final(self).found == old(self).found,
            final(self).sol_b@ == old(self).sol_b@,
            final(self).sol_c@ == old(self).sol_c@,
            final(self).aborted == old(self).aborted,
            final(self).fast_dead == old(self).fast_dead,
            final(self).nw == old(self).nw,
            final(self).rk_valid@ == old(self).rk_valid@,
            final(self).info_valid@ == old(self).info_valid@,
            final(self).rk_c@ == old(self).rk_c@,
            final(self).info_c@ == old(self).info_c@,
            final(self).col_c@ == old(self).col_c@,
            final(self).row_c@ == old(self).row_c@,
    {
        let ghost s0 = *self;
        let xl = self.tg.xl;
        let v = self.a[l] as usize;
        proof {
            assert(1 <= self.a[l as int] < xl);
        }
        let n = self.tg.xs_of[v].len();
        proof {
            assert forall|i: int| 0 <= i < self.tg.xs_of[v as int].len() implies 1 <= #[trigger] self.tg.xs_of[v as
                int][i] < self.tg.xl by {
            }
            assert forall|i: int, j: int| 0 <= i < j < self.tg.xs_of[v as int].len() implies #[trigger] self.tg.xs_of[v as
                int][i] < #[trigger] self.tg.xs_of[v as int][j] by {
            }
        }
        leave_levels(&mut self.lvl, &self.prev, &self.tg.xs_of[v], child, xl);

        self.dep = Ghost(child as int - 1);
        self.hres = Ghost(s0.hres@.subrange(0, child as int));
        self.hrest = Ghost(s0.hrest@.subrange(0, child as int));
        proof {
            let d = child as int - 1;
            assert forall|x: int| 1 <= x < xl implies among(self.tg.xs_of[v as int]@, n as int, x) == s0.touched(l as int, x) by {
                assert(s0.a@[l as int] == (v as int) as u16);
                if among(self.tg.xs_of[v as int]@, n as int, x) {
                    let j = choose|j: int| 0 <= j < n && self.tg.xs_of[v as int]@[j] as int == x;
                    assert(dot(v as u16, self.tg.xs_of[v as int][j]));
                }
                if s0.touched(l as int, x) {
                    assert(dot((v as int) as u16, x as u16));
                }
            }
            assert forall|lv: int| 0 <= lv <= d implies #[trigger] self.hres@[lv].len() == xl && self.hrest@[lv].len() == xl by {
            }
            assert forall|x: int| 1 <= x < xl implies #[trigger] self.lvl[x] <= d by {
                if s0.touched(l as int, x) {
                    assert(s0.prev[child * xl + x] < child);
                } else {
                    assert(s0.lvl[x] < child);
                }
            }
            assert forall|x: int| 1 <= x < xl implies #[trigger] self.res[x]@ == self.hres@[self.lvl[x] as int][x]@ && self.rest[x]@
                == self.hrest@[self.lvl[x] as int][x]@ by {
                if s0.touched(l as int, x) {
                    assert(s0.prev[child * xl + x] < child);
                } else {
                    assert(s0.lvl[x] < child);
                }
            }
            assert forall|x: int| 1 <= x < xl implies #[trigger] self.rest[x]@ == self.hrest@[self.lvl[x] as int][x]@ by {
                assert(self.res[x]@ == self.hres@[self.lvl[x] as int][x]@);
            }
            assert forall|lv: int| 0 <= lv <= d implies #[trigger] s0.hres@[lv] == self.hres@[lv] && s0.hrest@[lv]
                == self.hrest@[lv] by {
            }
            s0.lemma_entries_same(self, d);
        }
    }
}

} // verus!
