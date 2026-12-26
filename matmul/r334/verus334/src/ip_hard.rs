//! One hard leaf on all threads (2026-12-25).
//!
//! A leaf that the first completion search does not refute within its node limit is a hard leaf.  Its completion
//! search is cut into pieces (kpiece.rs): the root is expanded to depth `D0` on this thread, and then the pieces run
//! in rounds, one thread for each `nt`.  A thread takes the next piece until none is left: it searches the piece
//! with the node limit `budget`; a piece over the limit is expanded, and its children are pieces of the next round.
//! What a round proves: when a piece of the round has something to look for, a piece of the next round has.  The
//! root piece has something to look for when the leaf has a completion.  So when a round gives no piece back, the
//! leaf has none.  A completion found by a piece ends the work with false (the leaf is not refuted), as does a step
//! of a path that cannot be taken.

use vstd::prelude::*;
use vstd::thread::*;
use vstd::atomic_ghost::*;
use std::sync::Arc;
use crate::ip_dfs::copy_set;
use crate::kleaf::*;
use crate::kpiece::*;
use crate::kstate::Opt;
use crate::ksym::Gl4;
#[cfg(verus_keep_ghost)]
use crate::top::has_completion;
#[cfg(verus_keep_ghost)]
use crate::gauge::short_free;

verus! {

/// Some piece of the list has something to look for.
pub open spec fn some_has(ts: Seq<u16>, xl: int, gauge: bool, inst: Seq<u16>, list: Seq<Vec<Step>>) -> bool {
    exists|i: int| 0 <= i < list.len() && #[trigger] piece_has(ts, xl, gauge, inst, list[i]@)
}

/// A list that holds the pieces of another list in its entries from `off` on has what that list has.
pub proof fn lemma_some_has_in(ts: Seq<u16>, xl: int, gauge: bool, inst: Seq<u16>, a: Seq<Vec<Step>>, b: Seq<Vec<Step>>, off: int)
    requires
        0 <= off,
        off + a.len() <= b.len(),
        forall|i: int| 0 <= i < a.len() ==> #[trigger] b[off + i]@ == a[i]@,
        some_has(ts, xl, gauge, inst, a),
    ensures
        some_has(ts, xl, gauge, inst, b),
{
    let i = choose|i: int| 0 <= i < a.len() && #[trigger] piece_has(ts, xl, gauge, inst, a[i]@);
    assert(b[off + i]@ == a[i]@);
    assert(piece_has(ts, xl, gauge, inst, b[off + i]@));
}

/// What the threads of one round share.
pub struct PShared {
    pub trows: Vec<u16>,
    pub xl: usize,
    pub opt: Opt,
    pub budget: u64,
    pub inst: Vec<u16>,
    pub pieces: Vec<Vec<Step>>,
    /// A thread takes no new piece after it has searched `limit` nodes in the round (then it fails).
    pub limit: u64,
}

impl PShared {
    pub open spec fn ok(&self) -> bool {
        &&& self.trows.len() == 108
        &&& forall|i: int| 0 <= i < 108 ==> #[trigger] self.trows[i] < 4096
        &&& 2 <= self.xl <= 512
    }

    /// When piece i has something to look for, a piece of out has.
    pub open spec fn passes(&self, i: int, out: Seq<Vec<Step>>) -> bool {
        piece_has(self.trows@, self.xl as int, self.opt.gauge, self.inst@, self.pieces[i]@) ==> some_has(
            self.trows@,
            self.xl as int,
            self.opt.gauge,
            self.inst@,
            out,
        )
    }
}

/// The predicate of the shared piece counter: any value.
pub struct AnyIdx;

impl AtomicInvariantPredicate<(), usize, ()> for AnyIdx {
    open spec fn atomic_inv(k: (), v: usize, g: ()) -> bool {
        true
    }
}

/// What a thread returns: whether every piece that it took is passed on, whether it found a completion, the pieces
/// that it ran, the pieces that it gave back, and its counts (nodes; pieces searched; pieces expanded).
pub struct PieceOut {
    pub ok: bool,
    pub sat: bool,
    pub ran: Vec<usize>,
    pub out: Vec<Vec<Step>>,
    pub nodes: u64,
    pub nsearch: u64,
    pub nexpand: u64,
}

fn piece_fail(sat: bool, nodes: u64, nsearch: u64, nexpand: u64) -> (out: PieceOut)
    ensures
        !out.ok,
{
    PieceOut { ok: false, sat, ran: Vec::new(), out: Vec::new(), nodes, nsearch, nexpand }
}

/// A copy of a path.
pub fn copy_path(p: &Vec<Step>) -> (c: Vec<Step>)
    ensures
        c@ == p@,
{
    let mut c: Vec<Step> = Vec::new();
    let mut t: usize = 0;
    while t < p.len()
        invariant
            t <= p.len(),
            c@ == p@.subrange(0, t as int),
        decreases p.len() - t,
    {
        c.push(p[t]);
        proof {
            assert(c@ =~= p@.subrange(0, t + 1));
        }
        t = t + 1;
    }
    proof {
        assert(p@.subrange(0, p.len() as int) =~= p@);
    }
    c
}

/// **The work of a thread in a round**: the next piece until none is left.
#[verifier::loop_isolation(false)]
pub fn piece_worker(ps: &PShared, sy: Arc<Gl4>, next: &AtomicUsize<(), (), AnyIdx>) -> (res: PieceOut)
    requires
        ps.ok(),
        sy.wf(),
        next.well_formed(),
    ensures
        res.ok ==> forall|k: int| 0 <= k < res.ran.len() ==> (#[trigger] res.ran[k] as int) < ps.pieces.len() && ps.passes(
            res.ran[k] as int,
            res.out@,
        ),
{
    let empty: Vec<u16> = Vec::new();
    let nl = no_lift_in();
    let mut ks = match KernSink::new(&ps.trows, ps.xl, &empty, sy, ps.opt, ps.budget, 0, &nl) {
        Some(k) => k,
        None => {
            return piece_fail(false, 0, 0, 0);
        },
    };
    let ghost ts = ps.trows@;
    let ghost xl = ps.xl as int;
    let ghost gauge = ps.opt.gauge;
    let ghost inst = ps.inst@;
    let n = ps.pieces.len();
    let mut ran: Vec<usize> = Vec::new();
    let mut out: Vec<Vec<Step>> = Vec::new();
    let mut kids: Vec<Step> = Vec::new();
    let mut nodes: u64 = 0;
    let mut nsearch: u64 = 0;
    let mut nexpand: u64 = 0;
    let mut fuel = n;
    while fuel > 0
        invariant
            ps.ok(),
            next.well_formed(),
            n == ps.pieces.len(),
            ks.wf(),
            !ks.kern.lift.on,
            ks.kern.tb.ts@ == ts,
            ks.kern.tb.xl as int == xl,
            ks.kern.opt == ps.opt,
            forall|k: int| 0 <= k < ran.len() ==> (#[trigger] ran[k] as int) < n && ps.passes(ran[k] as int, out@),
        decreases fuel,
    {
        fuel = fuel - 1;
        if nodes >= ps.limit {
            return piece_fail(false, nodes, nsearch, nexpand);
        }
        let j = atomic_with_ghost!(next => fetch_add_wrapping(1); ghost g => { });
        if j >= n {
            break;
        }
        let ghost out0 = out@;
        let ghost ran0 = ran@;
        let v = ks.kern.solve_piece(&ks.sy, &ks.rt, &ps.inst, &ps.pieces[j], false, &mut kids);
        nodes = nodes.wrapping_add(ks.kern.nodes);
        nsearch = nsearch.wrapping_add(1);
        if v == 0 {
            proof {
                assert(!piece_has(ts, xl, gauge, inst, ps.pieces[j as int]@));
            }
        } else if v == 2 {
            // over the node limit: the children of the piece are pieces of the next round
            let v2 = ks.kern.solve_piece(&ks.sy, &ks.rt, &ps.inst, &ps.pieces[j], true, &mut kids);
            nexpand = nexpand.wrapping_add(1);
            if v2 != 0 {
                if v2 == 1 {
                    // a completion: the other threads take no new piece
                    atomic_with_ghost!(next => store(n); ghost g => { });
                }
                return piece_fail(v2 == 1, nodes, nsearch, nexpand);
            }
            let ghost p = ps.pieces[j as int]@;
            let n0 = out.len();
            let mut i: usize = 0;
            while i < kids.len()
                invariant
                    i <= kids.len(),
                    n0 == out0.len(),
                    out.len() == n0 + i,
                    p == ps.pieces[j as int]@,
                    forall|i2: int| 0 <= i2 < n0 ==> #[trigger] out@[i2] == out0[i2],
                    forall|i2: int| 0 <= i2 < i ==> #[trigger] out@[n0 + i2]@ == p.push(kids@[i2]),
                decreases kids.len() - i,
            {
                let mut q = copy_path(&ps.pieces[j]);
                q.push(kids[i]);
                out.push(q);
                proof {
                    assert(out@[n0 + i]@ == p.push(kids@[i as int]));
                }
                i = i + 1;
            }
            proof {
                if piece_has(ts, xl, gauge, inst, p) {
                    let j2 = choose|j2: int| 0 <= j2 < kids.len() && #[trigger] piece_has(ts, xl, gauge, inst, p.push(kids@[j2]));
                    assert(out@[n0 + j2]@ == p.push(kids@[j2]));
                    assert(piece_has(ts, xl, gauge, inst, out@[n0 + j2]@));
                }
            }
        } else {
            if v == 1 {
                // a completion: the other threads take no new piece
                atomic_with_ghost!(next => store(n); ghost g => { });
            }
            return piece_fail(v == 1, nodes, nsearch, nexpand);
        }
        ran.push(j);
        proof {
            assert forall|k: int| 0 <= k < ran.len() implies (#[trigger] ran[k] as int) < n && ps.passes(ran[k] as int, out@) by {
                if k < ran0.len() {
                    assert(ran[k] == ran0[k]);
                    if piece_has(ts, xl, gauge, inst, ps.pieces[ran[k] as int]@) {
                        assert(ps.passes(ran[k] as int, out0));
                        assert(some_has(ts, xl, gauge, inst, out0));
                        assert forall|i: int| 0 <= i < out0.len() implies #[trigger] out@[0 + i]@ == out0[i]@ by {
                            assert(out@[i] == out0[i]);
                        }
                        lemma_some_has_in(ts, xl, gauge, inst, out0, out@, 0);
                    }
                }
            }
        }
    }
    PieceOut { ok: true, sat: false, ran, out, nodes, nsearch, nexpand }
}

/// The counts of the work on one leaf: rounds, pieces searched, pieces expanded, nodes; whether a completion was
/// found.
pub struct PieceStats {
    pub rounds: u64,
    pub nsearch: u64,
    pub nexpand: u64,
    pub nodes: u64,
    pub sat: bool,
}

/// The depth to which the root of a hard leaf is expanded before the rounds.
pub const D0: usize = 1;

/// The most rounds for one leaf.
pub const MAXPR: u64 = 0x100_0000;

/// **One hard leaf on all threads.**  True: the instance has no completion on the target trows (under the premise
/// of the rule for equal first factors when it is on).  With `limit` (a raise passes none): no round starts after the
/// pieces have searched `limit` nodes in all, and in a round a thread takes no new piece after it has searched what
/// is left of the limit; then false.
#[verifier::loop_isolation(false)]
pub fn refute_leaf_par(trows: &Vec<u16>, xl: usize, opt: Opt, budget: u64, inst: &Vec<u16>, sy: Arc<Gl4>, nt: usize, limit: u64) -> (res: (
    bool,
    PieceStats,
))
    requires
        trows.len() == 108,
        forall|i: int| 0 <= i < 108 ==> #[trigger] trows[i] < 4096,
        2 <= xl <= 512,
        sy.wf(),
    ensures
        res.0 ==> ((opt.gauge ==> short_free(trows@, xl as int, inst.len() as int)) ==> !has_completion(trows@, inst@)),
{
    let mut st = PieceStats { rounds: 0, nsearch: 0, nexpand: 0, nodes: 0, sat: false };
    let ghost ts = trows@;
    let ghost gx = xl as int;
    let ghost gauge = opt.gauge;
    let ghost gi = inst@;
    // the instance, as the search checks it
    if inst.len() > 32 {
        return (false, st);
    }
    let mut t: usize = 0;
    while t < inst.len()
        invariant
            t <= inst.len(),
            forall|t2: int| 0 <= t2 < t ==> 1 <= #[trigger] inst[t2] < xl,
        decreases inst.len() - t,
    {
        if inst[t] == 0 || inst[t] as usize >= xl {
            return (false, st);
        }
        t = t + 1;
    }
    // the root piece, expanded to depth D0 on this thread
    let empty: Vec<u16> = Vec::new();
    let nl = no_lift_in();
    let mut ks = match KernSink::new(trows, xl, &empty, sy.clone(), opt, budget, 0, &nl) {
        Some(k) => k,
        None => {
            return (false, st);
        },
    };
    let mut cur: Vec<Vec<Step>> = Vec::new();
    cur.push(Vec::new());
    proof {
        assert(cur@[0]@ == Seq::<Step>::empty());
        if piece_has(ts, gx, gauge, gi, Seq::<Step>::empty()) {
            assert(piece_has(ts, gx, gauge, gi, cur@[0]@));
        }
    }
    let mut kids: Vec<Step> = Vec::new();
    let mut lev: usize = 0;
    while lev < D0
        invariant
            ks.wf(),
            !ks.kern.lift.on,
            ks.kern.tb.ts@ == ts,
            ks.kern.tb.xl as int == gx,
            ks.kern.opt == opt,
            piece_has(ts, gx, gauge, gi, Seq::<Step>::empty()) ==> some_has(ts, gx, gauge, gi, cur@),
        decreases D0 - lev,
    {
        let mut nxt: Vec<Vec<Step>> = Vec::new();
        let mut i: usize = 0;
        while i < cur.len()
            invariant
                i <= cur.len(),
                ks.wf(),
                !ks.kern.lift.on,
                ks.kern.tb.ts@ == ts,
                ks.kern.tb.xl as int == gx,
                ks.kern.opt == opt,
                forall|i2: int| 0 <= i2 < i && #[trigger] piece_has(ts, gx, gauge, gi, cur@[i2]@) ==> some_has(ts, gx, gauge, gi, nxt@),
            decreases cur.len() - i,
        {
            let v = ks.kern.solve_piece(&ks.sy, &ks.rt, inst, &cur[i], true, &mut kids);
            st.nexpand = st.nexpand.wrapping_add(1);
            if v != 0 {
                st.sat = v == 1;
                return (false, st);
            }
            let ghost p = cur@[i as int]@;
            let ghost nx0 = nxt@;
            let n0 = nxt.len();
            let mut k: usize = 0;
            while k < kids.len()
                invariant
                    k <= kids.len(),
                    n0 == nx0.len(),
                    nxt.len() == n0 + k,
                    p == cur@[i as int]@,
                    forall|i2: int| 0 <= i2 < n0 ==> #[trigger] nxt@[i2] == nx0[i2],
                    forall|i2: int| 0 <= i2 < k ==> #[trigger] nxt@[n0 + i2]@ == p.push(kids@[i2]),
                decreases kids.len() - k,
            {
                let mut q = copy_path(&cur[i]);
                q.push(kids[k]);
                nxt.push(q);
                proof {
                    assert(nxt@[n0 + k]@ == p.push(kids@[k as int]));
                }
                k = k + 1;
            }
            proof {
                assert forall|i2: int| 0 <= i2 < i + 1 && #[trigger] piece_has(ts, gx, gauge, gi, cur@[i2]@) implies some_has(
                    ts,
                    gx,
                    gauge,
                    gi,
                    nxt@,
                ) by {
                    if i2 < i {
                        assert(some_has(ts, gx, gauge, gi, nx0));
                        assert forall|i3: int| 0 <= i3 < nx0.len() implies #[trigger] nxt@[0 + i3]@ == nx0[i3]@ by {
                            assert(nxt@[i3] == nx0[i3]);
                        }
                        lemma_some_has_in(ts, gx, gauge, gi, nx0, nxt@, 0);
                    } else {
                        let j2 = choose|j2: int| 0 <= j2 < kids.len() && #[trigger] piece_has(ts, gx, gauge, gi, p.push(kids@[j2]));
                        assert(nxt@[n0 + j2]@ == p.push(kids@[j2]));
                        assert(piece_has(ts, gx, gauge, gi, nxt@[n0 + j2]@));
                    }
                }
            }
            i = i + 1;
        }
        proof {
            if piece_has(ts, gx, gauge, gi, Seq::<Step>::empty()) {
                let i2 = choose|i2: int| 0 <= i2 < cur@.len() && #[trigger] piece_has(ts, gx, gauge, gi, cur@[i2]@);
            }
        }
        cur = nxt;
        lev = lev + 1;
    }
    // the rounds
    let nth = if nt == 0 { 1 } else { nt };
    while cur.len() > 0 && st.rounds < MAXPR
        invariant
            trows.len() == 108,
            forall|i: int| 0 <= i < 108 ==> #[trigger] trows[i] < 4096,
            2 <= xl <= 512,
            sy.wf(),
            trows@ == ts,
            xl as int == gx,
            opt.gauge == gauge,
            inst@ == gi,
            piece_has(ts, gx, gauge, gi, Seq::<Step>::empty()) ==> some_has(ts, gx, gauge, gi, cur@),
        decreases MAXPR - st.rounds,
    {
        if st.nodes >= limit {
            return (false, st);
        }
        let ghost gc = cur@;
        let ncur = cur.len();
        let ps = PShared { trows: copy_set(trows), xl, opt, budget, inst: copy_set(inst), pieces: cur, limit: limit - st.nodes };
        let ghost gps = ps;
        let ps_a = Arc::new(ps);
        let counter: AtomicUsize<(), (), AnyIdx> = AtomicUsize::new(Ghost(()), 0, Tracked(()));
        let next_a = Arc::new(counter);
        let mut handles: Vec<JoinHandle<PieceOut>> = Vec::new();
        let mut w: usize = 0;
        while w < nth
            invariant
                *ps_a == gps,
                gps.ok(),
                (*next_a).well_formed(),
                sy.wf(),
                forall|t2: int, r: PieceOut|
                    0 <= t2 < handles.len() && #[trigger] handles[t2].predicate(r) ==> (r.ok ==> forall|k: int|
                        0 <= k < r.ran.len() ==> (#[trigger] r.ran[k] as int) < gps.pieces.len() && gps.passes(r.ran[k] as int, r.out@)),
            decreases nth - w,
        {
            let p2 = ps_a.clone();
            let n2 = next_a.clone();
            let y2 = sy.clone();
            let gq: Ghost<PShared> = Ghost(gps);
            let h = spawn(
                move || -> (r: PieceOut)
                    requires
                        *p2 == gq@,
                        gq@.ok(),
                        y2.wf(),
                        (*n2).well_formed(),
                    ensures
                        r.ok ==> forall|k: int|
                            0 <= k < r.ran.len() ==> (#[trigger] r.ran[k] as int) < gq@.pieces.len() && gq@.passes(r.ran[k] as int, r.out@),
                    {
                        let pr: &PShared = &p2;
                        let nr: &AtomicUsize<(), (), AnyIdx> = &n2;
                        piece_worker(pr, y2, nr)
                    },
            );
            handles.push(h);
            w = w + 1;
        }
        // the joins
        let mut done: Vec<bool> = Vec::new();
        for j in 0..ncur
            invariant
                done.len() == j,
                forall|j2: int| 0 <= j2 < j ==> !#[trigger] done[j2],
        {
            done.push(false);
        }
        let mut nxt: Vec<Vec<Step>> = Vec::new();
        let mut all_ok = true;
        while handles.len() > 0
            invariant
                done.len() == ncur,
                ncur == gps.pieces.len(),
                gps.pieces@ == gc,
                gps.trows@ == ts,
                gps.xl as int == gx,
                gps.opt.gauge == gauge,
                gps.inst@ == gi,
                forall|t2: int, r: PieceOut|
                    0 <= t2 < handles.len() && #[trigger] handles[t2].predicate(r) ==> (r.ok ==> forall|k: int|
                        0 <= k < r.ran.len() ==> (#[trigger] r.ran[k] as int) < gps.pieces.len() && gps.passes(r.ran[k] as int, r.out@)),
                forall|j: int| 0 <= j < ncur && #[trigger] done[j] ==> gps.passes(j, nxt@),
            decreases handles.len(),
        {
            let ghost hs = handles@;
            let h = handles.pop().unwrap();
            proof {
                assert(h == hs[hs.len() - 1]);
            }
            match h.join() {
                Result::Ok(r) => {
                    st.nodes = st.nodes.wrapping_add(r.nodes);
                    st.nsearch = st.nsearch.wrapping_add(r.nsearch);
                    st.nexpand = st.nexpand.wrapping_add(r.nexpand);
                    if r.sat {
                        st.sat = true;
                    }
                    let PieceOut { ok, sat: _, ran, out, nodes: _, nsearch: _, nexpand: _ } = r;
                    if ok {
                        let ghost n0 = nxt@;
                        let ghost ro = out@;
                        let mut ov = out;
                        nxt.append(&mut ov);
                        proof {
                            assert(nxt@ == n0 + ro);
                            assert forall|j: int| 0 <= j < ncur && #[trigger] done[j] implies gps.passes(j, nxt@) by {
                                if piece_has(ts, gx, gauge, gi, gps.pieces[j]@) {
                                    assert forall|i: int| 0 <= i < n0.len() implies #[trigger] nxt@[0 + i]@ == n0[i]@ by {
                                        assert(nxt@[i] == n0[i]);
                                    }
                                    lemma_some_has_in(ts, gx, gauge, gi, n0, nxt@, 0);
                                }
                            }
                        }
                        for k in 0..ran.len()
                            invariant
                                done.len() == ncur,
                                ncur == gps.pieces.len(),
                                forall|k2: int|
                                    0 <= k2 < ran.len() ==> (#[trigger] ran[k2] as int) < gps.pieces.len() && gps.passes(ran[k2] as int, ro),
                                nxt@ == n0 + ro,
                                forall|j: int| 0 <= j < ncur && #[trigger] done[j] ==> gps.passes(j, nxt@),
                        {
                            let j = ran[k];
                            if j < ncur {
                                proof {
                                    if piece_has(ts, gx, gauge, gi, gps.pieces[j as int]@) {
                                        assert(gps.passes(j as int, ro));
                                        assert forall|i: int| 0 <= i < ro.len() implies #[trigger] nxt@[n0.len() + i]@ == ro[i]@ by {
                                            assert(nxt@[n0.len() + i] == ro[i]);
                                        }
                                        lemma_some_has_in(ts, gx, gauge, gi, ro, nxt@, n0.len() as int);
                                    }
                                }
                                done.set(j, true);
                            }
                        }
                    } else {
                        all_ok = false;
                    }
                },
                Result::Err(_) => {
                    all_ok = false;
                },
            }
        }
        st.rounds = st.rounds + 1;
        if !all_ok {
            return (false, st);
        }
        for j in 0..ncur
            invariant
                done.len() == ncur,
                forall|j2: int| 0 <= j2 < j ==> #[trigger] done[j2],
        {
            if !done[j] {
                return (false, st);
            }
        }
        proof {
            if piece_has(ts, gx, gauge, gi, Seq::<Step>::empty()) {
                let i = choose|i: int| 0 <= i < gc.len() && #[trigger] piece_has(ts, gx, gauge, gi, gc[i]@);
                assert(done[i]);
                assert(gps.passes(i, nxt@));
            }
        }
        cur = nxt;
    }
    if cur.len() > 0 {
        return (false, st);
    }
    proof {
        assert(!some_has(ts, gx, gauge, gi, cur@));
        if (gauge ==> short_free(ts, gx, gi.len() as int)) && has_completion(ts, gi) {
            lemma_leaf_piece(ts, gx, gauge, gi);
        }
    }
    (true, st)
}

} // verus!
