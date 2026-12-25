// A test for one question: does plain Rust, in the shape that Verus can verify (no unsafe, no intrinsics, indexing
// with bounds checks), compile to code as fast as hand-written NEON?  The loop is add() of lp/lineenum9vrf.cc: the
// counts of all rows of an IP, 16 rows at a time, plus the 0/1 vector of a label; a row of the label whose count
// reaches its cap takes its labels out of `allowed` (rare).  Then undo(): the counts minus the vector.
use std::time::Instant;

// ---- plain Rust: the rows in blocks of 16 (a Vec of arrays), loops with a fixed number of steps
#[inline(never)]
fn add_plain(cn: &mut Vec<[u8; 16]>, iv: &Vec<[u8; 16]>, cp: &Vec<[u8; 16]>, masks: &Vec<[u64; 16]>, allowed: &mut u64) {
    let n = cn.len();
    if iv.len() != n || cp.len() != n || masks.len() != n { return; }
    let mut b = 0;
    while b < n {
        let v = iv[b];
        let p = cp[b];
        let mut c = cn[b];
        let mut fl = [0u8; 16];
        let mut any = 0u8;
        let mut k = 0;
        while k < 16 {
            let x = c[k].wrapping_add(v[k]);
            c[k] = x;
            let f = if x == p[k] { v[k] } else { 0 };
            fl[k] = f;
            any |= f;
            k += 1;
        }
        cn[b] = c;
        if any != 0 {
            let m = masks[b];
            let mut k = 0;
            while k < 16 {
                if fl[k] != 0 { *allowed &= !m[k]; }
                k += 1;
            }
        }
        b += 1;
    }
}
#[inline(never)]
fn undo_plain(cn: &mut Vec<[u8; 16]>, iv: &Vec<[u8; 16]>) {
    let n = cn.len();
    if iv.len() != n { return; }
    let mut b = 0;
    while b < n {
        let v = iv[b];
        let mut c = cn[b];
        let mut k = 0;
        while k < 16 { c[k] = c[k].wrapping_sub(v[k]); k += 1; }
        cn[b] = c;
        b += 1;
    }
}


// ---- plain Rust, second form: three simple loops a block (add; flag; or), no branch in them
#[inline(never)]
fn add_plain2(cn: &mut Vec<[u8; 16]>, iv: &Vec<[u8; 16]>, cp: &Vec<[u8; 16]>, masks: &Vec<[u64; 16]>, allowed: &mut u64) {
    let n = cn.len();
    if iv.len() != n || cp.len() != n || masks.len() != n { return; }
    let mut b = 0;
    while b < n {
        let v = iv[b];
        let p = cp[b];
        let mut c = cn[b];
        for k in 0..16 { c[k] = c[k].wrapping_add(v[k]); }
        cn[b] = c;
        let mut fl = [0u8; 16];
        for k in 0..16 { fl[k] = ((c[k] == p[k]) as u8) & v[k]; }
        let mut any = 0u8;
        for k in 0..16 { any |= fl[k]; }
        if any != 0 {
            let m = masks[b];
            for k in 0..16 { if fl[k] != 0 { *allowed &= !m[k]; } }
        }
        b += 1;
    }
}
// ---- plain Rust, third form: eight rows in one u64 (a byte a row), the lanes written out by hand in the word:
// counts and caps are below 64, so a byte never carries into the next
const LO: u64 = 0x0101010101010101;
const H7: u64 = 0x7f7f7f7f7f7f7f7f;
#[inline(never)]
fn add_swar(cn: &mut Vec<u64>, iv: &Vec<u64>, cp: &Vec<u64>, masks: &Vec<u64>, allowed: &mut u64) {
    let n = cn.len();
    if iv.len() != n || cp.len() != n || masks.len() != 8 * n { return; }
    let mut w = 0;
    while w < n {
        let v = iv[w];
        let c = cn[w].wrapping_add(v);
        cn[w] = c;
        let z = c ^ cp[w];                                   // a byte is 0 where the count is the cap
        let nz = (z.wrapping_add(H7) >> 7) & LO;             // 1 in the bytes that are not 0 (bytes below 128)
        let f = v & (nz ^ LO);
        if f != 0 {
            let mut g = f;
            while g != 0 { *allowed &= !masks[8 * w + (g.trailing_zeros() as usize >> 3)]; g &= g - 1; }
        }
        w += 1;
    }
}
#[inline(never)]
fn undo_swar(cn: &mut Vec<u64>, iv: &Vec<u64>) {
    let n = cn.len();
    if iv.len() != n { return; }
    let mut w = 0;
    while w < n { cn[w] = cn[w].wrapping_sub(iv[w]); w += 1; }
}

// ---- plain Rust, fourth form: as the third, in blocks of 8 words (64 rows); the loop over a block has no branch
// and keeps the flags, and the rare rows are looked at after it
#[inline(never)]
fn add_swar_blk(cn: &mut Vec<[u64; 8]>, iv: &Vec<[u64; 8]>, cp: &Vec<[u64; 8]>, masks: &Vec<u64>, allowed: &mut u64) {
    let n = cn.len();
    if iv.len() != n || cp.len() != n || masks.len() != 64 * n { return; }
    let mut b = 0;
    while b < n {
        let v = iv[b];
        let p = cp[b];
        let mut c = cn[b];
        let mut fl = [0u64; 8];
        let mut any = 0u64;
        for k in 0..8 {
            let x = c[k].wrapping_add(v[k]);
            c[k] = x;
            let nz = ((x ^ p[k]).wrapping_add(H7) >> 7) & LO;
            let f = v[k] & (nz ^ LO);
            fl[k] = f;
            any |= f;
        }
        cn[b] = c;
        if any != 0 {
            for k in 0..8 {
                let mut g = fl[k];
                while g != 0 { *allowed &= !masks[64 * b + 8 * k + (g.trailing_zeros() as usize >> 3)]; g &= g - 1; }
            }
        }
        b += 1;
    }
}
#[inline(never)]
fn undo_swar_blk(cn: &mut Vec<[u64; 8]>, iv: &Vec<[u64; 8]>) {
    let n = cn.len();
    if iv.len() != n { return; }
    let mut b = 0;
    while b < n {
        let v = iv[b];
        let mut c = cn[b];
        for k in 0..8 { c[k] = c[k].wrapping_sub(v[k]); }
        cn[b] = c;
        b += 1;
    }
}

// ---- hand-written NEON, as in the C++
#[inline(never)]
fn add_neon(cn: &mut [u8], iv: &[u8], cp: &[u8], masks: &[u64], allowed: &mut u64) {
    use std::arch::aarch64::*;
    let n = cn.len();
    assert!(iv.len() == n && cp.len() == n && masks.len() == n && n % 16 == 0);
    let mut i = 0;
    while i < n {
        unsafe {
            let v = vld1q_u8(iv.as_ptr().add(i));
            let c = vaddq_u8(vld1q_u8(cn.as_ptr().add(i)), v);
            vst1q_u8(cn.as_mut_ptr().add(i), c);
            let f = vandq_u8(vceqq_u8(c, vld1q_u8(cp.as_ptr().add(i))), vtstq_u8(v, v));
            if vmaxvq_u8(f) != 0 {
                let mut g0 = vgetq_lane_u64(vreinterpretq_u64_u8(f), 0) & 0x0101010101010101;
                let mut g1 = vgetq_lane_u64(vreinterpretq_u64_u8(f), 1) & 0x0101010101010101;
                while g0 != 0 { *allowed &= !masks[i + (g0.trailing_zeros() as usize >> 3)]; g0 &= g0 - 1; }
                while g1 != 0 { *allowed &= !masks[i + 8 + (g1.trailing_zeros() as usize >> 3)]; g1 &= g1 - 1; }
            }
        }
        i += 16;
    }
}
#[inline(never)]
fn undo_neon(cn: &mut [u8], iv: &[u8]) {
    use std::arch::aarch64::*;
    let n = cn.len();
    assert!(iv.len() == n && n % 16 == 0);
    let mut i = 0;
    while i < n {
        unsafe { vst1q_u8(cn.as_mut_ptr().add(i), vsubq_u8(vld1q_u8(cn.as_ptr().add(i)), vld1q_u8(iv.as_ptr().add(i)))); }
        i += 16;
    }
}

fn main() {
    let nrows = 2816usize;                      // 44 blocks of 64 rows (a plane IP has 2,761 rows)                      // a plane IP has 2,761 rows; 173 blocks of 16
    let nb = nrows / 16;
    let nlab = 63usize;
    let mut s = 0x2545F4914F6CDD1Du64;
    let mut rnd = || { s ^= s << 13; s ^= s >> 7; s ^= s << 17; s };
    // each label lies in about a third of the rows
    let iv_flat: Vec<Vec<u8>> = (0..nlab).map(|_| (0..nrows).map(|_| (rnd() % 3 == 0) as u8).collect()).collect();
    let cp_flat: Vec<u8> = (0..nrows).map(|_| if rnd() % 100 == 0 { 2 } else { 4 + (rnd() % 4) as u8 }).collect();
    let masks_flat: Vec<u64> = (0..nrows).map(|_| 1u64 << (rnd() % 64)).collect();
    let blk = |f: &Vec<u8>| -> Vec<[u8; 16]> { (0..nb).map(|b| { let mut a = [0u8; 16]; a.copy_from_slice(&f[16 * b..16 * b + 16]); a }).collect() };
    let iv_b: Vec<Vec<[u8; 16]>> = iv_flat.iter().map(blk).collect();
    let cp_b = blk(&cp_flat);
    let masks_b: Vec<[u64; 16]> = (0..nb).map(|b| { let mut a = [0u64; 16]; a.copy_from_slice(&masks_flat[16 * b..16 * b + 16]); a }).collect();
    // a walk as a search makes it: add three labels, undo them, with another label each time
    let pack = |f: &Vec<u8>| -> Vec<u64> { (0..nrows / 8).map(|w| { let mut a = [0u8; 8]; a.copy_from_slice(&f[8 * w..8 * w + 8]); u64::from_le_bytes(a) }).collect() };
    let iv_w: Vec<Vec<u64>> = iv_flat.iter().map(pack).collect();
    let cp_w = pack(&cp_flat);
    let blk8 = |f: &Vec<u64>| -> Vec<[u64; 8]> { (0..f.len() / 8).map(|b| { let mut a = [0u64; 8]; a.copy_from_slice(&f[8 * b..8 * b + 8]); a }).collect() };
    let iv_k: Vec<Vec<[u64; 8]>> = iv_w.iter().map(blk8).collect();
    let cp_k = blk8(&cp_w);
    let reps = 60_000usize;
    let mut best = [f64::MAX; 5];
    let mut chk = [0u64; 5];
    let only: usize = std::env::args().nth(1).map(|x| x.parse().unwrap()).unwrap_or(9);
    for _round in 0..5 {
        for which in 0..5 {
            if only != 9 && only != which { continue; }
            let mut cn_b = vec![[0u8; 16]; nb];
            let mut cn_f = vec![0u8; nrows];
            let mut cn_w = vec![0u64; nrows / 8];
            let mut cn_k = vec![[0u64; 8]; nrows / 64];
            let mut acc = 0u64;
            let t = Instant::now();
            for i in 0..reps {
                let (l1, l2, l3) = (i % nlab, (7 * i + 3) % nlab, (13 * i + 5) % nlab);
                let mut allowed = !0u64;
                if which == 0 {
                    add_plain(&mut cn_b, &iv_b[l1], &cp_b, &masks_b, &mut allowed);
                    add_plain(&mut cn_b, &iv_b[l2], &cp_b, &masks_b, &mut allowed);
                    add_plain(&mut cn_b, &iv_b[l3], &cp_b, &masks_b, &mut allowed);
                    undo_plain(&mut cn_b, &iv_b[l3]); undo_plain(&mut cn_b, &iv_b[l2]); undo_plain(&mut cn_b, &iv_b[l1]);
                } else if which == 2 {
                    add_plain2(&mut cn_b, &iv_b[l1], &cp_b, &masks_b, &mut allowed);
                    add_plain2(&mut cn_b, &iv_b[l2], &cp_b, &masks_b, &mut allowed);
                    add_plain2(&mut cn_b, &iv_b[l3], &cp_b, &masks_b, &mut allowed);
                    undo_plain(&mut cn_b, &iv_b[l3]); undo_plain(&mut cn_b, &iv_b[l2]); undo_plain(&mut cn_b, &iv_b[l1]);
                } else if which == 4 {
                    add_swar_blk(&mut cn_k, &iv_k[l1], &cp_k, &masks_flat, &mut allowed);
                    add_swar_blk(&mut cn_k, &iv_k[l2], &cp_k, &masks_flat, &mut allowed);
                    add_swar_blk(&mut cn_k, &iv_k[l3], &cp_k, &masks_flat, &mut allowed);
                    undo_swar_blk(&mut cn_k, &iv_k[l3]); undo_swar_blk(&mut cn_k, &iv_k[l2]); undo_swar_blk(&mut cn_k, &iv_k[l1]);
                } else if which == 3 {
                    add_swar(&mut cn_w, &iv_w[l1], &cp_w, &masks_flat, &mut allowed);
                    add_swar(&mut cn_w, &iv_w[l2], &cp_w, &masks_flat, &mut allowed);
                    add_swar(&mut cn_w, &iv_w[l3], &cp_w, &masks_flat, &mut allowed);
                    undo_swar(&mut cn_w, &iv_w[l3]); undo_swar(&mut cn_w, &iv_w[l2]); undo_swar(&mut cn_w, &iv_w[l1]);
                } else {
                    add_neon(&mut cn_f, &iv_flat[l1], &cp_flat, &masks_flat, &mut allowed);
                    add_neon(&mut cn_f, &iv_flat[l2], &cp_flat, &masks_flat, &mut allowed);
                    add_neon(&mut cn_f, &iv_flat[l3], &cp_flat, &masks_flat, &mut allowed);
                    undo_neon(&mut cn_f, &iv_flat[l3]); undo_neon(&mut cn_f, &iv_flat[l2]); undo_neon(&mut cn_f, &iv_flat[l1]);
                }
                acc = acc.wrapping_mul(0x9E3779B97F4A7C15).wrapping_add(allowed);
            }
            let dt = t.elapsed().as_secs_f64();
            if dt < best[which] { best[which] = dt; }
            chk[which] = acc;
        }
    }
    let per = |x: f64| x / (reps as f64 * 6.0) * 1e9;
    let _ = per;
    println!("variant {}: check value {:016x}", only, chk[if only == 9 { 0 } else { only }]);
}
