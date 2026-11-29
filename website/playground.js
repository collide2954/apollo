import { runApolloWasm } from "./wasi-runner.js";

export const PRESETS = {
  identity: {
    label: "Identity and Erasure",
    code: `fn id(0 A: Type 0, 1 x: A) -> A {
    x
}

fn const_fn(0 A: Type 0, 0 B: Type 0, 1 x: A, ω y: B) -> A {
    x
}

fn dup(0 A: Type 0, ω x: A) -> Sigma(1 _: A, A) {
    (x, x)
}
`,
  },
  arithmetic: {
    label: "Verified Arithmetic and Erased Proof",
    code: `fn add(1 n: Nat, 1 m: Nat) -> Nat {
    match n {
        zero => m,
        succ(_, acc) => succ(acc),
    }
}

theorem add_zero_right(0 n: Nat) -> Path(_ => Nat, add(n, zero), n) {
    match n as |k| Path(_ => Nat, add(k, zero), k) {
        zero => <i> zero,
        succ(_, ih) => <i> succ(ih @ i),
    }
}

fn double(ω n: Nat) -> Nat {
    add(n, n)
}
`,
  },
  adts: {
    label: "Custom ADTs, Proof Fields, and List",
    code: `enum Option(0 A: Type 0) {
    None,
    Some(1 val: A),
}

struct VerifiedNat {
    1 val: Nat,
    0 ok: Path(_ => Nat, val, val),
}

enum List(0 A: Type 0) {
    Nil,
    Cons(1 head: A, 1 tail: List(A)),
}

fn unwrap_or(0 A: Type 0, 1 o: Option(A), ω d: A) -> A {
    match o {
        Option::None => d,
        Option::Some(v) => v,
    }
}

fn mk_verified(1 n: Nat) -> VerifiedNat {
    VerifiedNat { val: n, ok: <i> n }
}

fn append(0 A: Type 0, 1 xs: List(A), ω ys: List(A)) -> List(A) {
    match xs {
        List::Nil => ys,
        List::Cons(h, _, ih) => List::Cons(h, ih),
    }
}
`,
  },
  linearError: {
    label: "QTT Linear Ownership Error",
    code: `// Linear values (multiplicity 1) cannot duplicate.
// Change "1 x: A" to "ω x: A" to fix this error.
fn bad_dup(0 A: Type 0, 1 x: A) -> Sigma(1 _: A, A) {
    (x, x)
}
`,
  },
  universeGuard: {
    label: "Universe Hierarchy and Erasure",
    code: `// Storing a Type 0 field requires the struct to live in Type 1.
// Try removing ": Type 1" to watch the kernel reject it.
struct BoxedType : Type 1 {
    0 T: Type 0,
    1 count: Nat,
}

fn mk_box(1 n: Nat) -> BoxedType {
    BoxedType { T: Nat, count: n }
}
`,
  },
  univalence: {
    label: "Computational Univalence (V-types and ua)",
    code: `fn not(1 b: Bool) -> Bool {
    match b {
        true => false,
        false => true,
    }
}

theorem not_not(0 b: Bool) -> Path(_ => Bool, not(not(b)), b) {
    match b as |x| Path(_ => Bool, not(not(x)), x) {
        true => <i> true,
        false => <i> false,
    }
}

theorem Equiv(0 A: Type 0, 0 B: Type 0) -> Type 0 {
    Sigma(0 f: (1 _: A) -> B, Sigma(0 g: (1 _: B) -> A, Sigma(0 sec: (0 b: B) -> Path(_ => B, f(g(b)), b), (0 a: A) -> Path(_ => A, g(f(a)), a))))
}

theorem not_equiv() -> Equiv(Bool, Bool) {
    (not, (not, (not_not, not_not)))
}

theorem ua(0 A: Type 0, 0 B: Type 0, 0 e: Equiv(A, B)) -> Path(_ => Type 0, A, B) {
    <i> V(i, A, B, e)
}

theorem bool_flip() -> Path(_ => Type 0, Bool, Bool) {
    ua(Bool, Bool, not_equiv)
}

// Transporting across the Univalence path computes to zero-overhead Rust!
fn flip_via_univalence(1 b: Bool) -> Bool {
    coe(i => bool_flip @ i, 0, 1, b)
}
`,
  },
  hits: {
    label: "Higher Inductive Types (S1 and UPair)",
    code: `// The Circle S1 as a Higher Inductive Type
enum S1 {
    Base,
    Loop(<i>) = S1::Base .. S1::Base,
}

fn not(1 b: Bool) -> Bool {
    match b { true => false, false => true }
}

theorem not_not(0 b: Bool) -> Path(_ => Bool, not(not(b)), b) {
    match b as |x| Path(_ => Bool, not(not(x)), x) {
        true => <i> true,
        false => <i> false,
    }
}

theorem Equiv(0 A: Type 0, 0 B: Type 0) -> Type 0 {
    Sigma(0 f: (1 _: A) -> B, Sigma(0 g: (1 _: B) -> A, Sigma(0 sec: (0 b: B) -> Path(_ => B, f(g(b)), b), (0 a: A) -> Path(_ => A, g(f(a)), a))))
}

theorem not_equiv() -> Equiv(Bool, Bool) {
    (not, (not, (not_not, not_not)))
}

// Double cover of S1 via Univalence: transporting true around Loop yields false!
theorem double_cover(1 x: S1) -> Type 0 {
    match x as |_| Type 0 {
        S1::Base => Bool,
        S1::Loop(i) => V(i, Bool, Bool, not_equiv),
    }
}

theorem loop_flips_true() -> Path(_ => Bool, coe(i => double_cover(S1::Loop(i)), 0, 1, true), false) {
    <i> false
}

// Unordered pair quotient: every match must prove symmetry!
enum UPair(0 A: Type 0) {
    Pair(1 a: A, 1 b: A),
    Swap(1 a: A, 1 b: A, <i>) = UPair::Pair(a, b) .. UPair::Pair(b, a),
}

fn add(1 a: Nat, 1 b: Nat) -> Nat {
    match a { zero => b, succ(_, ih) => succ(ih) }
}

theorem add_zero_right(0 n: Nat) -> Path(_ => Nat, add(n, zero), n) {
    match n as |k| Path(_ => Nat, add(k, zero), k) {
        zero => <i> zero,
        succ(_, ih) => <i> succ(ih @ i),
    }
}

theorem add_succ_right(0 a: Nat, 0 b: Nat) -> Path(_ => Nat, add(a, succ(b)), succ(add(a, b))) {
    match a as |k| Path(_ => Nat, add(k, succ(b)), succ(add(k, b))) {
        zero => <i> succ(b),
        succ(_, ih) => <i> succ(ih @ i),
    }
}

theorem sym(0 A: Type 0, 0 x: A, 0 y: A, 0 p: Path(_ => A, x, y)) -> Path(_ => A, y, x) {
    <i> hcom(A, 0, 1, [i = 0 => <j> p @ j, i = 1 => <j> x], x)
}

theorem trans(0 A: Type 0, 0 x: A, 0 y: A, 0 z: A, 0 p: Path(_ => A, x, y), 0 q: Path(_ => A, y, z)) -> Path(_ => A, x, z) {
    <i> hcom(A, 0, 1, [i = 0 => <j> x, i = 1 => <j> q @ j], p @ i)
}

theorem add_comm(0 a: Nat, 0 b: Nat) -> Path(_ => Nat, add(a, b), add(b, a)) {
    match a as |k| Path(_ => Nat, add(k, b), add(b, k)) {
        zero => sym(Nat, add(b, zero), b, add_zero_right(b)),
        succ(k, ih) => trans(Nat, succ(add(k, b)), succ(add(b, k)), add(b, succ(k)), <i> succ(ih @ i), sym(Nat, add(b, succ(k)), succ(add(b, k)), add_succ_right(b, k))),
    }
}

fn sum_upair(1 p: UPair(Nat)) -> Nat {
    match p {
        UPair::Pair(a, b) => add(a, b),
        UPair::Swap(a, b, i) => add_comm(a, b) @ i,
    }
}
`,
  },
  auto: {
    label: "Proof Automation with auto",
    code: `// auto finds a proof term and the kernel checks it again.
theorem add_comm(0 a: Nat, 0 b: Nat) -> Path(_ => Nat, a + b, b + a) {
    auto
}

theorem add_assoc(0 a: Nat, 0 b: Nat, 0 c: Nat) -> Path(_ => Nat, (a + b) + c, a + (b + c)) {
    auto
}

// Congruence closure uses the Path hypotheses in scope.
theorem rewrite_under_map(
    0 A: Type 0,
    0 f: (ω _: Nat) -> A,
    0 a: Nat,
    0 b: Nat,
    0 p: Path(_ => Nat, a + b, b),
) -> Path(_ => A, f(b + a), f(b)) {
    auto
}

// Quotient extraction with an automatic symmetry proof.
enum UPair(0 A: Type 0) {
    Pair(1 a: A, 1 b: A),
    Swap(1 a: A, 1 b: A, <i>) = UPair::Pair(a, b) .. UPair::Pair(b, a),
}

fn sum_upair(1 p: UPair(Nat)) -> Nat {
    match p {
        UPair::Pair(a, b) => a + b,
        UPair::Swap(a, b, i) => add_comm(a, b) @ i,
    }
}
`,
  },
  holes: {
    label: "Holes and Goals",
    code: `// Write ? or ?name for an unfinished part.
// The Goals tab shows the expected type and the locals of each hole.
fn double(1 n: Nat) -> Nat {
    match n {
        zero => zero,
        succ(k, ih) => ?step,
    }
}

enum Vec(0 A: Type 0) : (0 n: Nat) {
    Nil : Vec(A, zero),
    Cons(0 m: Nat, ω head: A, ω tail: Vec(A, m)) : Vec(A, succ(m)),
}

fn head(0 A: Type 0, 0 n: Nat, ω v: Vec(A, succ(n))) -> A {
    match v {
        Vec::Cons(_, h, t) => ?,
    }
}
`,
  },
  patterns: {
    label: "Nested Patterns",
    code: `// Nested patterns, wildcards, pairs, and alternatives.
// Remove the last arm of minus_two to see the missing pattern.
enum List(0 A: Type 0) {
    Nil,
    Cons(ω head: A, ω tail: List(A)),
}

fn minus_two(ω n: Nat) -> Nat {
    match n {
        succ(succ(k)) => k,
        _ => zero,
    }
}

fn is_small(ω n: Nat) -> Bool {
    match n {
        zero | succ(zero) => true,
        _ => false,
    }
}

fn second_or(0 A: Type 0, ω xs: List(A), ω fallback: A) -> A {
    match xs {
        List::Cons(_, List::Cons(y, _)) => y,
        _ => fallback,
    }
}

fn both(ω p: Sigma(1 _: Bool, Bool)) -> Bool {
    match p {
        (true, true) => true,
        _ => false,
    }
}
`,
  },
  vectors: {
    label: "Length-Indexed Vectors",
    code: `// The index n tracks the length. head and tail need no Nil arm.
enum Vec(0 A: Type 0) : (0 n: Nat) {
    Nil : Vec(A, zero),
    Cons(0 m: Nat, ω head: A, ω tail: Vec(A, m)) : Vec(A, succ(m)),
}

fn head(0 A: Type 0, 0 n: Nat, ω v: Vec(A, succ(n))) -> A {
    match v {
        Vec::Cons(_, h, _) => h,
    }
}

fn tail(0 A: Type 0, 0 n: Nat, ω v: Vec(A, succ(n))) -> Vec(A, n) {
    match v {
        Vec::Cons(_, _, t) => t,
    }
}

// The result length is n + m, and + computes on the first argument.
fn append(0 A: Type 0, 0 n: Nat, 0 m: Nat, 1 xs: Vec(A, n), ω ys: Vec(A, m)) -> Vec(A, n + m) {
    match xs {
        Vec::Nil => ys,
        Vec::Cons(_, h, _, ih) => Vec::Cons(_, h, ih),
    }
}

// Both vectors have length n, so the inner match needs no Nil arm.
fn zip(0 A: Type 0, 0 B: Type 0, 0 n: Nat, ω xs: Vec(A, n), ω ys: Vec(B, n))
    -> Vec(Sigma(1 _: A, B), n) {
    match xs {
        Vec::Nil => Vec::Nil,
        Vec::Cons(_, a, _, ih) => match ys {
            Vec::Cons(_, b, rest) => Vec::Cons(_, (a, b), ih(rest)),
        },
    }
}

fn pair(0 A: Type 0, ω x: A, ω y: A) -> Vec(A, succ(succ(zero))) {
    Vec::Cons(_, x, Vec::Cons(_, y, Vec::Nil))
}
`,
  },
};

function encodeBase64Url(text) {
  const raw = new TextEncoder().encode(text);
  let bin = "";
  for (const b of raw) {
    bin += String.fromCharCode(b);
  }
  return btoa(bin).replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/g, "");
}

function decodeBase64Url(encoded) {
  const padded = encoded.replace(/-/g, "+").replace(/_/g, "/");
  const mod = padded.length % 4;
  const full = mod === 0 ? padded : padded + "=".repeat(4 - mod);
  const bin = atob(full);
  const bytes = new Uint8Array(bin.length);
  for (let i = 0; i < bin.length; i += 1) {
    bytes[i] = bin.charCodeAt(i);
  }
  return new TextDecoder("utf-8").decode(bytes);
}

async function loadWasmModule(url) {
  const response = await fetch(url);
  if (!response.ok) {
    throw new Error(`HTTP ${response.status} while loading ${url}`);
  }
  if (typeof WebAssembly.compileStreaming === "function") {
    try {
      return await WebAssembly.compileStreaming(response.clone());
    } catch {
      // Fallback when local servers serve .wasm without application/wasm MIME type.
    }
  }
  const buffer = await response.arrayBuffer();
  return WebAssembly.compile(buffer);
}

function readInitialSource() {
  const params = new URLSearchParams(window.location.search);
  const codeParam = params.get("code");
  if (codeParam) {
    try {
      return decodeBase64Url(codeParam);
    } catch {
      // Ignore malformed share parameter and fall back to preset.
    }
  }
  const hash = window.location.hash || "";
  if (hash.startsWith("#code=")) {
    try {
      return decodeBase64Url(hash.slice("#code=".length));
    } catch {
      // Ignore malformed hash code and fall back to preset.
    }
  }
  const presetKey = params.get("example");
  if (presetKey && PRESETS[presetKey]) {
    return PRESETS[presetKey].code;
  }
  return PRESETS.arithmetic.code;
}

function element(tag, className, text) {
  const node = document.createElement(tag);
  if (className) {
    node.className = className;
  }
  if (text !== undefined) {
    node.textContent = text;
  }
  return node;
}

function innermost(entries, caret) {
  let best = null;
  for (const entry of entries) {
    if (entry.start <= caret && caret < entry.end) {
      if (!best || entry.end - entry.start < best.end - best.start) {
        best = entry;
      }
    }
  }
  return best;
}

function initPlayground() {
  const shell = document.querySelector(".pg-shell");
  const editor = document.getElementById("pg-source");
  const output = document.getElementById("pg-output");
  const status = document.getElementById("pg-status");
  const meta = document.getElementById("pg-meta");
  const presetSelect = document.getElementById("pg-preset");
  const checkBtn = document.getElementById("pg-check");
  const buildBtn = document.getElementById("pg-build");
  const omegaBtn = document.getElementById("pg-omega");
  const copyBtn = document.getElementById("pg-copy");
  const shareBtn = document.getElementById("pg-share");
  const tabEditor = document.getElementById("pg-tab-editor");
  const tabOutput = document.getElementById("pg-tab-output");
  const tabDot = document.getElementById("pg-tab-dot");
  const panelBody = document.getElementById("pg-panel-body");
  const cursorInfo = document.getElementById("pg-cursor");
  const panelTabs = [...document.querySelectorAll(".pg-panel-tab")];

  if (!editor || !output || !status || !meta || !presetSelect) {
    return;
  }

  function setMobileTab(tabName) {
    if (!shell || !tabEditor || !tabOutput) {
      return;
    }
    shell.dataset.mobileTab = tabName;
    const isEditor = tabName === "editor";
    tabEditor.classList.toggle("active", isEditor);
    tabEditor.setAttribute("aria-selected", String(isEditor));
    tabOutput.classList.toggle("active", !isEditor);
    tabOutput.setAttribute("aria-selected", String(!isEditor));
  }

  if (tabEditor && tabOutput) {
    tabEditor.addEventListener("click", () => setMobileTab("editor"));
    tabOutput.addEventListener("click", () => setMobileTab("output"));
  }

  for (const [key, preset] of Object.entries(PRESETS)) {
    const opt = document.createElement("option");
    opt.value = key;
    opt.textContent = preset.label;
    presetSelect.appendChild(opt);
  }
  const initialPreset = new URLSearchParams(window.location.search).get("example");
  presetSelect.value = initialPreset && PRESETS[initialPreset] ? initialPreset : "arithmetic";
  editor.value = readInitialSource();

  let wasmModule = null;
  let lastRust = "";
  let mode = "build";
  let analysis = null;
  let panel = "problems";
  let timer = null;

  function setStatus(kind, label, detail) {
    status.className = `pg-badge ${kind}`;
    status.textContent = label;
    if (tabDot) {
      tabDot.className = `pg-dot ${kind}`;
    }
    meta.textContent = detail;
  }

  function jump(entry) {
    setMobileTab("editor");
    editor.focus();
    editor.setSelectionRange(entry.start, entry.end);
    showCursor();
  }

  function row(entry, title, detail, kind) {
    const item = element("button", `pg-row ${kind}`);
    item.type = "button";
    item.append(element("span", "pg-row-loc", `${entry.line}:${entry.column}`));
    item.append(element("span", "pg-row-title", title));
    if (detail) {
      item.append(element("span", "pg-row-detail", detail));
    }
    item.addEventListener("click", () => jump(entry));
    return item;
  }

  function renderPanel() {
    if (!panelBody) {
      return;
    }
    panelBody.replaceChildren();
    const data = analysis || { diagnostics: [], goals: [], outline: [] };
    const goals = data.goals.filter((g) => g.origin === "hole");
    const counts = { problems: data.diagnostics.length, goals: goals.length, outline: data.outline.length };
    for (const [key, value] of Object.entries(counts)) {
      const badge = document.getElementById(`pg-count-${key}`);
      if (badge) {
        badge.textContent = String(value);
      }
    }
    let rows = [];
    if (panel === "problems") {
      rows = data.diagnostics.map((d) => row(d, d.message, d.item ? `in ${d.item}` : "", d.severity));
    } else if (panel === "goals") {
      rows = goals.map((g) => {
        const locals = g.locals.map((l) => `${l.mult} ${l.name} : ${l.ty}`).join("   ");
        const name = g.label ? `?${g.label}` : "?";
        return row(g, `${name} : ${g.expected ?? "unknown"}`, locals, "goal");
      });
    } else {
      rows = data.outline.map((o) => row(o, `${o.kind} ${o.name}`, o.signature ?? "", o.status));
    }
    if (rows.length === 0) {
      const empty = { problems: "No problems.", goals: "No holes. Write ? to add one.", outline: "No items." };
      rows = [element("p", "pg-empty", empty[panel])];
    }
    panelBody.append(...rows);
  }

  function showCursor() {
    if (!cursorInfo || !analysis) {
      return;
    }
    const caret = editor.selectionStart ?? 0;
    const goal = innermost(analysis.goals.filter((g) => g.origin === "hole"), caret);
    if (goal) {
      cursorInfo.textContent = `goal ${goal.label ? `?${goal.label}` : "?"} : ${goal.expected ?? "unknown"}`;
      return;
    }
    const ty = innermost(analysis.types, caret);
    if (ty) {
      const text = editor.value.slice(ty.start, ty.end).replace(/\s+/g, " ");
      const short = text.length > 40 ? `${text.slice(0, 37)}...` : text;
      cursorInfo.textContent = `${short} : ${ty.ty}${ty.mult ? `   (multiplicity ${ty.mult})` : ""}`;
    } else {
      cursorInfo.textContent = "No type at the cursor.";
    }
  }

  function render(res, elapsed) {
    analysis = res;
    renderPanel();
    showCursor();
    const t = res.trust;
    const summary = `${t.functions} fns · ${t.theorems} theorems · ${t.data_types} types · ${t.auto_proofs} auto · ${elapsed} ms`;
    const errors = res.diagnostics.filter((d) => d.severity === "error");
    lastRust = res.rust || "";
    if (errors.length > 0) {
      output.textContent = errors.map((d) => `playground.ap:${d.line}:${d.column}: error: ${d.message}`).join("\n");
      setStatus("err", `${errors.length} ERROR${errors.length === 1 ? "" : "S"}`, summary);
    } else if (mode === "build" && res.rust !== null) {
      output.textContent = lastRust;
      setStatus("ok", "BUILT RUST", summary);
    } else if (res.rust === null) {
      output.textContent = `Rust extraction failed:\n${res.rust_error}`;
      setStatus("err", "EXTRACTION", summary);
    } else {
      output.textContent = `Checked with no errors.\n\nClick "Build Rust" to extract #![no_std] Rust code.`;
      setStatus("ok", "CHECKED", summary);
    }
  }

  function execute(nextMode, switchTab = false) {
    mode = nextMode;
    if (!wasmModule) {
      setStatus("loading", "LOADING WASM", "Wait for the Apollo WebAssembly module to finish loading.");
      return;
    }
    const started = performance.now();
    try {
      const res = runApolloWasm(wasmModule, "analyze", editor.value);
      render(res, Math.max(0.1, performance.now() - started).toFixed(1));
    } catch (err) {
      lastRust = "";
      output.textContent = String(err);
      setStatus("err", "RUNTIME ERROR", "WebAssembly execution failed.");
    }
    if (switchTab) {
      setMobileTab("output");
    }
  }

  for (const tab of panelTabs) {
    tab.addEventListener("click", () => {
      panel = tab.dataset.panel;
      for (const other of panelTabs) {
        const active = other === tab;
        other.classList.toggle("active", active);
        other.setAttribute("aria-selected", String(active));
      }
      renderPanel();
    });
  }

  presetSelect.addEventListener("change", () => {
    const chosen = PRESETS[presetSelect.value];
    if (chosen) {
      editor.value = chosen.code;
      execute(presetSelect.value === "holes" ? "check" : "build");
      if (presetSelect.value === "holes") {
        panelTabs.find((t) => t.dataset.panel === "goals")?.click();
      }
    }
  });

  checkBtn.addEventListener("click", () => execute("check", true));
  buildBtn.addEventListener("click", () => execute("build", true));

  editor.addEventListener("input", () => {
    clearTimeout(timer);
    timer = setTimeout(() => execute(mode), 450);
  });
  for (const name of ["click", "keyup", "select"]) {
    editor.addEventListener(name, showCursor);
  }

  omegaBtn.addEventListener("click", () => {
    setMobileTab("editor");
    const start = editor.selectionStart ?? editor.value.length;
    const end = editor.selectionEnd ?? editor.value.length;
    editor.value = `${editor.value.slice(0, start)}ω${editor.value.slice(end)}`;
    editor.focus();
    editor.setSelectionRange(start + 1, start + 1);
    execute(mode);
  });

  copyBtn.addEventListener("click", async () => {
    const text = lastRust || output.textContent || "";
    if (!text || !navigator.clipboard) {
      return;
    }
    try {
      await navigator.clipboard.writeText(text);
      const prev = copyBtn.textContent;
      copyBtn.textContent = "Copied";
      setTimeout(() => {
        copyBtn.textContent = prev;
      }, 1400);
    } catch {
      // Clipboard write unavailable in restricted contexts.
    }
  });

  shareBtn.addEventListener("click", async () => {
    const encoded = encodeBase64Url(editor.value);
    const url = `${window.location.origin}${window.location.pathname}?code=${encoded}#playground`;
    window.history.replaceState(null, "", `?code=${encoded}#playground`);
    if (navigator.clipboard) {
      try {
        await navigator.clipboard.writeText(url);
        const prev = shareBtn.textContent;
        shareBtn.textContent = "Link Copied";
        setTimeout(() => {
          shareBtn.textContent = prev;
        }, 1400);
      } catch {
        // Clipboard write unavailable in restricted contexts.
      }
    }
  });

  editor.addEventListener("keydown", (event) => {
    if ((event.ctrlKey || event.metaKey) && event.key === "Enter") {
      event.preventDefault();
      execute("build", true);
    }
  });

  renderPanel();
  setStatus("loading", "LOADING WASM", "Compiling apollo-wasm.wasm locally in your browser...");
  loadWasmModule("./apollo-wasm.wasm")
    .then((mod) => {
      wasmModule = mod;
      execute(presetSelect.value === "holes" ? "check" : "build");
      if (presetSelect.value === "holes") {
        panelTabs.find((t) => t.dataset.panel === "goals")?.click();
      }
    })
    .catch((err) => {
      output.textContent = `Could not load apollo-wasm.wasm.\nBuild locally with:\n  cargo build --release --target wasm32-wasip1 -p apollo-wasm\n  cp target/wasm32-wasip1/release/apollo-wasm.wasm website/\n\nDetails: ${err}`;
      setStatus("err", "WASM UNAVAILABLE", "Static preview mode without apollo-wasm.wasm.");
    });
}

if (typeof document !== "undefined") {
  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", initPlayground);
  } else {
    initPlayground();
  }
}