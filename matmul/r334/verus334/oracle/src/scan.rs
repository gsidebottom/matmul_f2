//! A simple oracle for tests: the count of every row, and a scan of all rows at every node (rows that are full, a
//! row that ends the node, the row that bounds the next element most; at a full sequence a row that it violates).
//! No LP.  `off`: an oracle that gives no cut.

use mm334_verified::ip_bits::{i_and, MSet, IW};
use mm334_verified::ip_dfs::{CutBuf, IpOracle};

fn pop(m: &MSet) -> u32 {
    m.iter().map(|w| w.count_ones()).sum()
}

pub struct Scan {
    pub rows: Vec<MSet>,
    pub cap: Vec<u8>,
    pub inc: Vec<Vec<u32>>,
    pub cnt: Vec<u32>,
    pub r: usize,
    pub off: bool,
}

impl Scan {
    pub fn new(rows: &[MSet], cap: &[u8], nx: usize, r: usize, off: bool) -> Scan {
        let mut inc: Vec<Vec<u32>> = vec![Vec::new(); nx];
        for (i, m) in rows.iter().enumerate() {
            for e in 0..nx {
                if (m[e >> 6] >> (e & 63)) & 1 == 1 {
                    inc[e].push(i as u32);
                }
            }
        }
        Scan { rows: rows.to_vec(), cap: cap.to_vec(), inc, cnt: vec![0; rows.len()], r, off }
    }
}

impl IpOracle for Scan {
    fn enter(&mut self, _d: usize, u: usize, _pool: &MSet) {
        for &i in self.inc[u].iter() {
            self.cnt[i as usize] += 1;
        }
    }

    fn leave(&mut self, _d: usize, u: usize) {
        for &i in self.inc[u].iter() {
            self.cnt[i as usize] -= 1;
        }
    }

    fn cut(&mut self, set: &Vec<u16>, pool: &MSet, hi: usize, _round: usize, _cb: &mut CutBuf) -> (u8, u32, u32) {
        if self.off {
            return (0, 0, 0);
        }
        let rem = (self.r - set.len()) as i64;
        for i in 0..self.rows.len() {
            if self.cnt[i] >= self.cap[i] as u32 && pop(&i_and(pool, &self.rows[i])) > 0 {
                return (3, i as u32, 0);
            }
        }
        let mut best: (usize, usize) = (hi, usize::MAX);
        for i in 0..self.rows.len() {
            let room = self.cap[i] as i64 - self.cnt[i] as i64;
            let mut out: MSet = [0u64; IW];
            for w in 0..IW {
                out[w] = pool[w] & !self.rows[i][w];
            }
            let o = pop(&out) as i64;
            let need = rem - room;
            if need <= 0 {
                continue;
            }
            if o < need {
                return (1, i as u32, 0);
            }
            // the need-th largest open element outside the row: fewer than need of them lie above it
            let mut k = 0;
            let mut u = usize::MAX;
            'find: for w in (0..IW).rev() {
                let mut bits = out[w];
                while bits != 0 {
                    let t = 63 - bits.leading_zeros() as usize;
                    k += 1;
                    if k == need {
                        u = 64 * w + t;
                        break 'find;
                    }
                    bits &= !(1u64 << t);
                }
            }
            if u + 1 < best.0 {
                best = (u + 1, i);
            }
        }
        if best.1 != usize::MAX {
            return (2, best.1 as u32, (best.0 - 1) as u32);
        }
        (0, 0, 0)
    }

    fn violated(&mut self, _set: &Vec<u16>) -> u32 {
        if self.off {
            return u32::MAX;
        }
        for i in 0..self.rows.len() {
            if self.cnt[i] > self.cap[i] as u32 {
                return i as u32;
            }
        }
        u32::MAX
    }

    fn start(&mut self, _set: &Vec<u16>, _pool: &MSet) {}

    fn spill(&mut self, _d: usize) -> bool {
        false
    }

    fn idle(&mut self) {}

    fn begin(&mut self, _round: usize) {}
}
