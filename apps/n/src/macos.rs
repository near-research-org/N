//! macOS 26.6.2 (25G83 / Darwin ARM64_T8132): Sealed Darwin Host Rung Over T8132.
//! - Physical NAND crash-atomicity via fcntl(F_FULLFSYNC) on temp file and parent directory.
//! - O(1) copy-on-write APFS state branching via Darwin clonefile().
//! - Monotonic timing, TTY detection, and pure-Rust SHA-256 frame sealing.

use std::ffi::CString;
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Write};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::io::AsRawFd;
use std::path::{Path, PathBuf};
use std::time::Instant;

use crate::cap::{Capabilities, LinearHandle};
use crate::ftn::{Chu, ChuRefutation, Stage};

/// Darwin fcntl command for physical NVMe flush barrier (F_FULLFSYNC = 51).
#[cfg(target_os = "macos")]
const F_FULLFSYNC: i32 = 51;

#[cfg(target_os = "macos")]
extern "C" {
    fn fcntl(fd: i32, cmd: i32, ...) -> i32;
    fn clonefile(src: *const i8, dst: *const i8, flags: u32) -> i32;
    fn isatty(fd: i32) -> i32;
}

#[cfg(not(target_os = "macos"))]
extern "C" {
    fn isatty(fd: i32) -> i32;
}

/// Returns true if stdin (fd 0) is an interactive terminal.
pub fn stdin_is_tty() -> bool {
    unsafe { isatty(0) != 0 }
}

/// Monotonic nanoseconds elapsed since process start.
pub fn monotonic_ns(origin: Instant) -> u64 {
    origin.elapsed().as_nanos().min(u64::MAX as u128) as u64
}

/// Issue Darwin F_FULLFSYNC physical NAND barrier on an open file descriptor.
pub fn full_fsync_file(file: &File) -> Chu<(), ChuRefutation> {
    #[cfg(target_os = "macos")]
    {
        let rc = unsafe { fcntl(file.as_raw_fd(), F_FULLFSYNC) };
        if rc == 0 {
            Ok(())
        } else {
            // Fallback to sync_all if underlying filesystem (e.g. tmpfs) doesn't support F_FULLFSYNC.
            file.sync_all()
                .map_err(|e| ChuRefutation::HostFault(format!("sync_all failed: {e}")))
        }
    }
    #[cfg(not(target_os = "macos"))]
    {
        file.sync_all()
            .map_err(|e| ChuRefutation::HostFault(format!("sync_all failed: {e}")))
    }
}

/// Issue O(1) APFS copy-on-write clonefile(src, dst, 0) for checkpoint branching.
pub fn apfs_clone(src: &Path, dst: &Path, caps: Capabilities) -> Chu<(), ChuRefutation> {
    if !caps.allow_apfs_clone {
        return Err(ChuRefutation::CapabilityDenied("apfs_clone"));
    }
    if let Some(parent) = dst.parent() {
        fs::create_dir_all(parent)
            .map_err(|e| ChuRefutation::HostFault(format!("create_dir_all failed: {e}")))?;
    }
    if dst.exists() {
        fs::remove_file(dst)
            .map_err(|e| ChuRefutation::HostFault(format!("remove existing clone dst: {e}")))?;
    }
    #[cfg(target_os = "macos")]
    {
        let c_src = CString::new(src.as_os_str().as_bytes())
            .map_err(|e| ChuRefutation::HostFault(format!("invalid src path: {e}")))?;
        let c_dst = CString::new(dst.as_os_str().as_bytes())
            .map_err(|e| ChuRefutation::HostFault(format!("invalid dst path: {e}")))?;
        let rc = unsafe { clonefile(c_src.as_ptr(), c_dst.as_ptr(), 0) };
        if rc == 0 {
            return Ok(());
        }
    }
    fs::copy(src, dst)
        .map(|_| ())
        .map_err(|e| ChuRefutation::HostFault(format!("branch copy failed: {e}")))
}

const FRAME_MAGIC: &[u8; 4] = b"\xF0N4\x01";

/// Crash-atomic ▸-sealed state store anchored to a Darwin path.
#[derive(Debug, Clone)]
pub struct DarwinStateStore {
    pub path: PathBuf,
    pub caps: Capabilities,
}

impl DarwinStateStore {
    pub fn new(path: PathBuf, caps: Capabilities) -> Self {
        Self { path, caps }
    }

    pub fn default_path() -> PathBuf {
        if let Ok(p) = std::env::var("N_STATE_PATH") {
            if !p.trim().is_empty() {
                return PathBuf::from(p);
            }
        }
        let home = std::env::var("HOME").unwrap_or_else(|_| ".".to_string());
        PathBuf::from(home).join(".local").join("share").join("n").join("state.n4")
    }

    /// Load and cryptographically verify the last ▸-sealed frame (stage, hash, payload).
    /// Returns `Ok(None)` if no state file exists yet.
    pub fn load_sealed(&self) -> Chu<Option<(Stage, [u8; 32], Vec<u8>)>, ChuRefutation> {
        if !self.caps.allow_state_store {
            return Err(ChuRefutation::CapabilityDenied("state_store"));
        }
        if !self.path.exists() {
            return Ok(None);
        }
        let mut raw = Vec::new();
        {
            let file = File::open(&self.path)
                .map_err(|e| ChuRefutation::HostFault(format!("open state failed: {e}")))?;
            let mut handle = LinearHandle::acquire(file, |f| drop(f));
            handle
                .get_mut()
                .read_to_end(&mut raw)
                .map_err(|e| ChuRefutation::HostFault(format!("read state failed: {e}")))?;
        }
        // Frame layout: [4 magic][8 stage u64 LE][32 sha256(stage||payload)][payload...]
        if raw.len() < 44 || &raw[0..4] != FRAME_MAGIC {
            return Err(ChuRefutation::HostFault(
                "corrupt state frame header (last valid root refused)".to_string(),
            ));
        }
        let stage = u64::from_le_bytes(raw[4..12].try_into().unwrap());
        let expected_hash: [u8; 32] = raw[12..44].try_into().unwrap();
        let payload = &raw[44..];
        let mut hasher_input = Vec::with_capacity(8 + payload.len());
        hasher_input.extend_from_slice(&raw[4..12]);
        hasher_input.extend_from_slice(payload);
        let actual_hash = sha256(&hasher_input);
        if actual_hash != expected_hash {
            return Err(ChuRefutation::HostFault(
                "SHA-256 integrity mismatch on sealed state frame".to_string(),
            ));
        }
        Ok(Some((Stage(stage), actual_hash, payload.to_vec())))
    }

    /// Atomically seal `new_stage` (strictly greater than `expected_stage`) via:
    /// write temp -> F_FULLFSYNC temp -> rename -> F_FULLFSYNC parent dir.
    pub fn commit_sealed(
        &self,
        expected_stage: Stage,
        new_stage: Stage,
        payload: &[u8],
    ) -> Chu<[u8; 32], ChuRefutation> {
        if !self.caps.allow_state_store {
            return Err(ChuRefutation::CapabilityDenied("state_store"));
        }
        // Enforce strictly forward stage seal (s < t).
        new_stage.certify_earlier(expected_stage)?;

        // Check against stale writer if an on-disk frame already exists.
        if let Some((disk_stage, _, _)) = self.load_sealed()? {
            if disk_stage != expected_stage {
                return Err(ChuRefutation::ConflictCut {
                    key: "stage_root".to_string(),
                    stage: disk_stage.0,
                });
            }
        }

        let parent = self
            .path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        fs::create_dir_all(parent)
            .map_err(|e| ChuRefutation::HostFault(format!("mkdir state dir failed: {e}")))?;

        let stage_bytes = new_stage.0.to_le_bytes();
        let mut hash_buf = Vec::with_capacity(8 + payload.len());
        hash_buf.extend_from_slice(&stage_bytes);
        hash_buf.extend_from_slice(payload);
        let digest = sha256(&hash_buf);

        let tmp_name = format!(
            ".{}.tmp.{}",
            self.path
                .file_name()
                .and_then(|n| n.to_str())
                .unwrap_or("state.n4"),
            std::process::id()
        );
        let tmp_path = parent.join(tmp_name);

        {
            let file = OpenOptions::new()
                .create(true)
                .truncate(true)
                .write(true)
                .open(&tmp_path)
                .map_err(|e| ChuRefutation::HostFault(format!("open temp state failed: {e}")))?;
            let mut handle = LinearHandle::acquire(file, |f| drop(f));
            handle
                .get_mut()
                .write_all(FRAME_MAGIC)
                .and_then(|_| handle.get_mut().write_all(&stage_bytes))
                .and_then(|_| handle.get_mut().write_all(&digest))
                .and_then(|_| handle.get_mut().write_all(payload))
                .map_err(|e| ChuRefutation::HostFault(format!("write temp state failed: {e}")))?;
            full_fsync_file(handle.get())?;
        }

        fs::rename(&tmp_path, &self.path)
            .map_err(|e| ChuRefutation::HostFault(format!("atomic rename failed: {e}")))?;

        if let Ok(dir_file) = File::open(parent) {
            let _ = full_fsync_file(&dir_file);
        }

        Ok(digest)
    }
}

/// Pure-Rust FIPS 180-4 SHA-256 (zero external crate dependencies).
pub fn sha256(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut msg = Vec::with_capacity(((data.len() + 9 + 63) / 64) * 64);
    msg.extend_from_slice(data);
    msg.push(0x80);
    while (msg.len() % 64) != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());

    for chunk in msg.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes(chunk[i * 4..i * 4 + 4].try_into().unwrap());
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }

    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        out[i * 4..i * 4 + 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}
