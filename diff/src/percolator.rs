//! Vectors and state-machine traces of the Percolator-derived engine
//! (`colada-engine/percolator`, crate `colada`). Format: docs/TRACES.md.

#[path = "percolator_i128.rs"]
mod pi128;
#[path = "percolator_pure.rs"]
mod ppure;
#[path = "percolator_trace.rs"]
mod ptrace;

use std::collections::BTreeMap;
use std::fmt::{Debug, Display};
use std::fs;
use std::io::{BufWriter, Write};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::path::{Path, PathBuf};

pub const ENGINE_COMMIT: &str = "5a45cbd";
pub const MAX_ACCOUNTS: usize = colada::MAX_ACCOUNTS;

pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Self {
        Rng(if seed == 0 { 0x9E37_79B9_7F4A_7C15 } else { seed })
    }
    pub fn u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    pub fn u128(&mut self) -> u128 {
        (u128::from(self.u64()) << 64) | u128::from(self.u64())
    }
    pub fn below(&mut self, n: u64) -> u64 {
        if n == 0 {
            0
        } else {
            self.u64() % n
        }
    }
    pub fn below128(&mut self, n: u128) -> u128 {
        if n == 0 {
            0
        } else {
            self.u128() % n
        }
    }
    pub fn bool(&mut self) -> bool {
        self.u64() & 1 == 1
    }
    pub fn pct(&mut self, p: u64) -> bool {
        self.below(100) < p
    }
    pub fn pick<T: Copy>(&mut self, xs: &[T]) -> T {
        xs[self.below(xs.len() as u64) as usize]
    }
    /// Random value with a random bit length (0..=128).
    pub fn bits128(&mut self) -> u128 {
        let n = self.below(129) as u32;
        if n == 0 {
            0
        } else {
            self.u128() >> (128 - n)
        }
    }
    pub fn bits64(&mut self) -> u64 {
        let n = self.below(65) as u32;
        if n == 0 {
            0
        } else {
            self.u64() >> (64 - n)
        }
    }
    /// u128 from the boundary set, a random bit length, or uniform.
    pub fn edge_u128(&mut self) -> u128 {
        const E: [u128; 14] = [
            0,
            1,
            2,
            u128::MAX,
            u128::MAX - 1,
            1 << 63,
            1 << 64,
            (1 << 64) - 1,
            (1 << 64) + 1,
            1 << 127,
            (1 << 127) - 1,
            (1 << 127) + 1,
            u64::MAX as u128,
            i128::MAX as u128,
        ];
        match self.below(10) {
            0..=3 => self.pick(&E),
            4..=7 => self.bits128(),
            _ => self.u128(),
        }
    }
    pub fn edge_i128(&mut self) -> i128 {
        const E: [i128; 16] = [
            0,
            1,
            -1,
            i128::MIN,
            i128::MIN + 1,
            i128::MAX,
            i128::MAX - 1,
            1 << 63,
            -(1 << 63),
            1 << 64,
            -(1 << 64),
            (1 << 64) - 1,
            (1 << 64) + 1,
            -((1 << 64) + 1),
            u64::MAX as i128,
            -(u64::MAX as i128),
        ];
        match self.below(10) {
            0..=3 => self.pick(&E),
            4..=7 => {
                let v = (self.bits128() >> 1) as i128;
                if self.bool() {
                    -v
                } else {
                    v
                }
            }
            _ => self.u128() as i128,
        }
    }
    pub fn edge_u64(&mut self) -> u64 {
        const E: [u64; 8] = [0, 1, 2, u64::MAX, u64::MAX - 1, 1 << 63, (1 << 63) - 1, u32::MAX as u64];
        match self.below(10) {
            0..=3 => self.pick(&E),
            4..=7 => self.bits64(),
            _ => self.u64(),
        }
    }
    pub fn edge_i64(&mut self) -> i64 {
        const E: [i64; 7] = [0, 1, -1, i64::MIN, i64::MAX, i64::MIN + 1, i64::MAX - 1];
        match self.below(10) {
            0..=3 => self.pick(&E),
            4..=7 => {
                let v = (self.bits64() >> 1) as i64;
                if self.bool() {
                    -v
                } else {
                    v
                }
            }
            _ => self.u64() as i64,
        }
    }
}

pub fn fnv1a(text: &str) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325_u64;
    for b in text.bytes() {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0100_0000_01b3);
    }
    h
}

// ---------- JSON ----------

pub fn q(x: impl Display) -> String {
    format!("\"{x}\"")
}
pub fn obj(fields: &[(&str, String)]) -> String {
    let parts: Vec<String> = fields.iter().map(|(k, v)| format!("\"{k}\":{v}")).collect();
    format!("{{{}}}", parts.join(","))
}
pub fn arr(items: &[String]) -> String {
    format!("[{}]", items.join(","))
}
pub fn jstr(s: &str) -> String {
    format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\""))
}
pub fn bytes32(b: &[u8; 32]) -> String {
    let mut s = String::with_capacity(66);
    s.push('"');
    for x in b {
        s.push_str(&format!("{x:02x}"));
    }
    s.push('"');
    s
}

pub fn catch<T>(f: impl FnOnce() -> T) -> Result<T, String> {
    catch_unwind(AssertUnwindSafe(f)).map_err(|p| {
        p.downcast_ref::<&str>()
            .map(|s| s.to_string())
            .or_else(|| p.downcast_ref::<String>().cloned())
            .unwrap_or_else(|| "panic".into())
            .split('.')
            .next()
            .unwrap()
            .to_string()
    })
}

/// Fallible: `{"ok": …}` | `{"err": "Variant"}` | `{"panic": "message"}`, plus the outcome tag.
pub fn res<T, E: Debug>(r: Result<Result<T, E>, String>, enc: impl Fn(&T) -> String) -> (String, String) {
    match r {
        Err(p) => (obj(&[("panic", jstr(&p))]), format!("panic:{p}")),
        Ok(Ok(v)) => (obj(&[("ok", enc(&v))]), "ok".into()),
        Ok(Err(e)) => {
            let n = format!("{e:?}");
            (obj(&[("err", q(&n))]), format!("err:{n}"))
        }
    }
}
/// Infallible: `{"ok": …}` | `{"panic": "message"}`.
pub fn val<T>(r: Result<T, String>, enc: impl Fn(&T) -> String) -> (String, String) {
    match r {
        Err(p) => (obj(&[("panic", jstr(&p))]), format!("panic:{p}")),
        Ok(v) => (obj(&[("ok", enc(&v))]), "ok".into()),
    }
}

pub struct Row {
    pub input: String,
    pub out: String,
    pub tag: String,
}
pub fn row(input: String, (out, tag): (String, String), branch: &str) -> Row {
    let tag = if branch.is_empty() { tag } else { format!("{tag}/{branch}") };
    Row { input, out, tag }
}

pub type GenFn = fn(&mut Rng) -> Row;
pub struct Entry {
    pub name: &'static str,
    pub gen: GenFn,
    pub errors: &'static [&'static str],
}

pub const ALL_RISK_ERRORS: [&str; 10] = [
    "InsufficientBalance",
    "Undercollateralized",
    "Unauthorized",
    "InvalidMatchingEngine",
    "PnlNotWarmedUp",
    "Overflow",
    "AccountNotFound",
    "NotAnLPAccount",
    "PositionSizeMismatch",
    "AccountKindMismatch",
];

pub struct Args {
    pub count: usize,
    pub steps: usize,
    pub out: PathBuf,
    pub sample: Option<PathBuf>,
    pub only: Option<String>,
    pub skip_vectors: bool,
    pub skip_traces: bool,
}

fn parse_args() -> Args {
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let mut a = Args {
        count: 20_000,
        steps: 200_000,
        out: manifest.join("vectors"),
        sample: None,
        only: None,
        skip_vectors: false,
        skip_traces: false,
    };
    let mut it = std::env::args().skip(1);
    while let Some(x) = it.next() {
        match x.as_str() {
            "--count" => a.count = it.next().and_then(|v| v.parse().ok()).expect("--count N"),
            "--steps" => a.steps = it.next().and_then(|v| v.parse().ok()).expect("--steps N"),
            "--out" => a.out = PathBuf::from(it.next().expect("--out DIR")),
            "--sample" => a.sample = Some(PathBuf::from(it.next().expect("--sample DIR"))),
            "--only" => a.only = Some(it.next().expect("--only NAME")),
            "--no-vectors" => a.skip_vectors = true,
            "--no-traces" => a.skip_traces = true,
            other => panic!("unknown argument {other}"),
        }
    }
    a
}

fn write_vectors(args: &Args, entries: Vec<Entry>, report: &mut String) {
    report.push_str("| file | outcomes hit (count) | error variants hit / possible | missing |\n|---|---|---|---|\n");
    for e in entries {
        let file = format!("percolator.{}", e.name);
        if let Some(o) = &args.only {
            if !file.contains(o.as_str()) {
                continue;
            }
        }
        let seed = fnv1a(&file);
        let mut rng = Rng::new(seed);
        let header = format!(
            "{{\"seed\":\"{seed}\",\"function\":\"{file}\",\"engine_commit\":\"{ENGINE_COMMIT}\",\"max_accounts\":\"{MAX_ACCOUNTS}\",\"count\":\"{}\"}}",
            args.count
        );
        let mut w = BufWriter::new(fs::File::create(args.out.join(format!("{file}.jsonl"))).unwrap());
        writeln!(w, "{header}").unwrap();
        let mut tags: BTreeMap<String, u64> = BTreeMap::new();
        let mut first_of_tag: Vec<String> = Vec::new();
        let mut others: Vec<String> = Vec::new();
        for _ in 0..args.count {
            let r = (e.gen)(&mut rng);
            let line = format!("{{\"in\":{},\"out\":{}}}", r.input, r.out);
            writeln!(w, "{line}").unwrap();
            let c = tags.entry(r.tag).or_insert(0);
            if *c == 0 {
                first_of_tag.push(line);
            } else if others.len() < 20 {
                others.push(line);
            }
            *c += 1;
        }
        w.flush().unwrap();
        if let Some(s) = &args.sample {
            let mut lines = vec![header.clone()];
            lines.extend(first_of_tag.iter().take(20).cloned());
            for l in &others {
                if lines.len() > 20 {
                    break;
                }
                lines.push(l.clone());
            }
            fs::write(s.join(format!("{file}.jsonl")), lines.join("\n") + "\n").unwrap();
        }
        let hit: Vec<&str> = e
            .errors
            .iter()
            .copied()
            .filter(|v| tags.keys().any(|t| t.starts_with(&format!("err:{v}"))))
            .collect();
        let missing: Vec<&str> = e.errors.iter().copied().filter(|v| !hit.contains(v)).collect();
        let outs: Vec<String> = tags.iter().map(|(k, v)| format!("`{k}` ({v})")).collect();
        report.push_str(&format!(
            "| {file} | {} | {}/{} | {} |\n",
            outs.join(", "),
            hit.len(),
            e.errors.len(),
            if missing.is_empty() { "-".to_string() } else { missing.join(", ") }
        ));
    }
}

pub fn ensure_dir(p: &Path) {
    fs::create_dir_all(p).unwrap();
}

fn run() {
    let args = parse_args();
    ensure_dir(&args.out);
    if let Some(s) = &args.sample {
        ensure_dir(s);
    }
    let mut report = format!(
        "# Percolator outcome coverage\n\nGenerated by `percolator-vectors` against colada-engine {ENGINE_COMMIT} (`percolator/`), MAX_ACCOUNTS = {MAX_ACCOUNTS}, {} vectors per function, {} trace steps.\n\n## Per-function vectors\n\n",
        args.count, args.steps
    );
    if !args.skip_vectors {
        let mut entries = pi128::entries();
        entries.extend(ppure::entries());
        let n = entries.len();
        write_vectors(&args, entries, &mut report);
        println!("vector_files={n}");
    }
    if !args.skip_traces {
        report.push_str("\n## Traces\n\n");
        ptrace::run(&args, &mut report);
    }
    let cov = args.sample.clone().unwrap_or(args.out.clone()).join("PERCOLATOR_COVERAGE.md");
    fs::write(&cov, &report).unwrap();
    println!("coverage={}", cov.display());
}

fn main() {
    std::panic::set_hook(Box::new(|i| {
        if std::env::var_os("PERCOLATOR_VECTORS_DEBUG").is_some() {
            eprintln!("{i}");
        }
    }));
    // The 4096-account engine is ~1 MB; give the worker a large stack.
    let h = std::thread::Builder::new().stack_size(1 << 30).spawn(run).unwrap();
    h.join().unwrap();
}
