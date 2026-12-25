// lcgpu_none.rs: the interface of lcgpu.rs on a system without Apple's Metal (Linux): no GPU.  leafcheck.rs takes this
// file in place of lcgpu.rs when it is not built for macOS (or with --cfg nogpu), and then checks every leaf on the CPU:
// Gpu::new fails with a message, so --gpu and --gputest end with it.
pub const LSTRIDE: usize = 96;
pub const NSTRIDE: usize = 4;

pub struct Gpu {
    pub cap_nodes: usize, pub cap_leaves: usize,
    pub gpu_secs: f64, pub wall_secs: f64, pub dispatches: u64, pub nodes_done: u64,
    pub gauge: bool,
}

impl Gpu {
    pub fn new(_tx: &[[u16; 16]], _txt: &[[u16; 16]], _rank: &[u32], _cap_nodes: usize) -> Result<Gpu, String> {
        Err("this build has no GPU part (the kernel of lcgpu.rs needs Apple's Metal)".to_string())
    }
    pub fn name(&self) -> &str { "none" }
    pub fn run(&mut self, _leaves: &[u8], _nodes: &[u32], _depth: usize, _out: &mut [u8]) -> Result<(), String> {
        Err("no GPU".to_string())
    }
}

pub fn raise_thread_priority() {}
