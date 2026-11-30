# A 19-State Blank-Tape Goldbach Turing Machine (`goldbach_19_k14_boot`) in Lean 4

[![Verify 19-State Goldbach TM Formal Proof](https://github.com/Teruhashisama/goldbach-19-tm-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/Teruhashisama/goldbach-19-tm-lean/actions/workflows/ci.yml)
[![Lean 4.16.0](https://img.shields.io/badge/Lean-4.16.0_(zero_Mathlib)-blue.svg)](lean4/lean-toolchain)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

**Language:** English | [简体中文](#简体中文说明)

This repository presents a **19-state, 2-symbol** blank-tape Turing machine **`goldbach_19_k14_boot`** that halts if and only if **Goldbach's conjecture is false**, together with a concise human-readable proof and a standalone, **zero-Mathlib, zero-`sorry`, zero-`native_decide`, zero-custom-axiom Lean 4.16.0** formal verification:

$$\text{stdHalts}(\text{goldbach19}) \iff \neg\,\text{GoldbachConjecture}.$$

Compared against prior public records (the 25-state machine [`goldbach_25`](https://github.com/lengyijun/goldbach_tm) and Google DeepMind's 21-state machine [`goldbach_21`](https://github.com/google-deepmind/cryptids/blob/main/artifacts/goldbach_21/README.md)), `goldbach_19_k14_boot` reduces the state count to **19 states** (37 defined transitions + 1 halting transition) while also running **1.36× faster** than `goldbach_21` on the blank-tape benchmark through $n = 300$.

- **Human-readable proofs:** [English Proof (`docs/PROOF_CONCISE_EN.md`)](docs/PROOF_CONCISE_EN.md) | [中文精炼版证明 (`docs/PROOF_CONCISE_ZH.md`)](docs/PROOF_CONCISE_ZH.md)
- **Machine definition:** [`machine.txt`](machine.txt)

> **AI Assistance Disclosure:** This project (including the 19-state machine discovery/analysis workflow and Lean 4 formalization) was developed by `Teruhashisama` with assistance from **Gemini-neon**. All mathematical claims are independently machine-checked by the Lean 4.16.0 kernel (and cross-checked by standalone Node.js and Rust verifiers), so correctness does not rely on trusting any AI output.

---

## 1. The Turing Machine (`goldbach_19_k14_boot`)

Started in state `0` (`A`) on an all-zero doubly infinite tape over $\{0, 1\}$, **`goldbach_19_k14_boot`** has **37 non-halting transitions** and a **unique halting transition** `(2, 0) = ---` (`C0`).

- **Standard TNF format** ([`machine.txt`](machine.txt)):
```text
1LK1LA_0RM0LB_---1RD_0RO0LE_1LS1LN_1RM0LF_1RG0RH_1RI1RH_0LA0LL_1LQ1RC_1RP1RJ_1LF1LL_0RG1LB_0LB0LN_0RE0RJ_0RR1RP_0RD0LK_0LJ1LE_1LI0LQ
```

- **Standard `0`-start format** (SHA-256: `7f37094a397cc65cb93fe920659cb989fdcebe0b6e51c43e93f4530a83918a74`):
```text
0:1L10 1L0, 1:0R12 0L1, 2:--- 1R3, 3:0R14 0L4, 4:1L18 1L13, 5:1R12 0L5, 6:1R6 0R7, 7:1R8 1R7, 8:0L0 0L11, 9:1L16 1R2, 10:1R15 1R9, 11:1L5 1L11, 12:0R6 1L1, 13:0L1 0L13, 14:0R4 0R9, 15:0R17 1R15, 16:0R3 0L10, 17:0L9 1L4, 18:1L8 0L16
```

| State | `0` (`A`) | `1` (`B`) | `2` (`C`) | `3` (`D`) | `4` (`E`) | `5` (`F`) | `6` (`G`) | `7` (`H`) | `8` (`I`) | `9` (`J`) | `10` (`K`) | `11` (`L`) | `12` (`M`) | `13` (`N`) | `14` (`O`) | `15` (`P`) | `16` (`Q`) | `17` (`R`) | `18` (`S`) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Read `0`** | `1L10` | `0R12` | **`---`** | `0R14` | `1L18` | `1R12` | `1R6` | `1R8` | `0L0` | `1L16` | `1R15` | `1L5` | `0R6` | `0L1` | `0R4` | `0R17` | `0R3` | `0L9` | `1L8` |
| **Read `1`** | `1L0` | `0L1` | `1R3` | `0L4` | `1L13` | `0L5` | `0R7` | `1R7` | `0L11` | `1R2` | `1R9` | `1L11` | `1L1` | `0L13` | `0R9` | `1R15` | `0L10` | `1L4` | `0L16` |

---

## 2. Quick Verification (Lean 4.16.0, Zero Dependencies)

No Mathlib or third-party Lean dependencies are required. With [Lean 4 / `elan`](https://lean-lang.org/) installed (`lean-toolchain` pins `leanprover/lean4:v4.16.0`), run:

```bash
cd lean4
lake clean && lake build
```

Expected output (zero errors, zero warnings, zero `sorry`, zero `native_decide`):

```text
✔ [2/7] Built Goldbach19.TM
✔ [3/7] Built Goldbach19.Kernel
✔ [4/7] Built Goldbach19.Outer
✔ [5/7] Built Goldbach19.Main
ℹ [6/7] Built Goldbach19
info: Goldbach19.lean:11:0: 'Goldbach19.goldbach19_tnf_string' does not depend on any axioms
info: Goldbach19.lean:12:0: 'Goldbach19.goldbach19_zero_start_string' does not depend on any axioms
info: Goldbach19.lean:13:0: 'Goldbach19.goldbach19_halts_iff_not_goldbach' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Goldbach19.lean:14:0: 'Goldbach19.goldbach19_halts_iff_goldbach_false' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully.
```

### Independent Non-Lean Verifiers (Optional)

Standalone Node.js and Rust verifiers independently check the TNF string, SHA-256 fingerprint, 50-step blank-tape bootstrap, exhaustive candidate-pair transitions (`[1..40]×[2..40]` in Node.js; `[1..50]×[2..50]` in Rust), and blank-tape natural evolution through $n = 120$ (Node.js) / $n = 302$ (Rust):

```bash
node verify/verify_gb19.mjs
rustc -O verify/verify_gb19.rs -o /tmp/verify_gb19_rs && /tmp/verify_gb19_rs
```

---

## 3. Auditing the Trusted Specification

Because every intermediate lemma—including stream-to-`Int → Bool` bisimulation (`steps_toStd`), determinism (`stdSteps_le_of_halted`), finite-window reflection (`winRun_sound`), the 14-state primality kernel, and the 5-state outer controller—is checked by the Lean 4 kernel using only `[propext, Classical.choice, Quot.sound]`, a reviewer only needs to audit the top-level definitions and theorem statements:

| Component | File & Line Range | What to Verify |
| :--- | :--- | :--- |
| Machine table, TNF & `0`-start strings | [`lean4/Goldbach19/TM.lean#L16-L115`](lean4/Goldbach19/TM.lean#L16-L115) | 19 states `q0..q18`, 2 symbols `{false, true}`, `goldbach19`, and `rfl` proofs `goldbach19_tnf_string` / `goldbach19_zero_start_string` |
| Textbook `Int → Bool` semantics | [`lean4/Goldbach19/TM.lean#L119-L145`](lean4/Goldbach19/TM.lean#L119-L145) | `StdCfg`, `stdBlank`, `stdStep`, `StdSteps`, and `stdHalts` |
| Primality definition | [`lean4/Goldbach19/Kernel.lean#L23-L24`](lean4/Goldbach19/Kernel.lean#L23-L24) | Textbook `IsPrime n := 2 ≤ n ∧ ∀ d, 2 ≤ d → d < n → ¬ (d ∣ n)` |
| Goldbach's conjecture & headline theorems | [`lean4/Goldbach19/Main.lean#L17-L22`](lean4/Goldbach19/Main.lean#L17-L22), [`#L169-L196`](lean4/Goldbach19/Main.lean#L169-L196) | `GoldbachAt`, `GoldbachConjecture`, `goldbach19_halts_iff_not_goldbach`, and `goldbach19_halts_iff_goldbach_false` |

---

## 4. Architecture & Benchmark Comparison

1. **50-Step Blank-Tape Bootstrap:** From all `0`s in state `0`, the machine initializes `1110111` (`pairCfg(2, 2)`, corresponding to $n = 4$) in exactly 50 steps.
2. **14-State Single-Zero-Safe Primality Kernel (`0..13`):** Requires only a single separating `0` on each side of a unary block `1^(p+1)`, performing trial division `d = 2, ..., p - 1` via a split divisor counter and modulo-subtraction inner loop without disturbing external tape regions.
3. **5-State Unified Outer Controller (`14..18`):** Unifies left-block composite recovery (`pC`), right-block composite recovery (`qC`), and double-prime merging (`p+q → (p+q, 2)`) around a single **3-step lossless net-left-shift loop** (`16(1)→0L10 → 10(1)→1R9 → 9(0)→1L16`), a **6-step separator hop**, and an **8-step automatic left-boundary bounce**.

| Machine | States / Defined Edges | Boot to $n = 4$ | Finish $n = 40$ ($\to 42$) | Finish $n = 100$ ($\to 102$) | Finish $n = 200$ ($\to 202$) | Finish $n = 300$ ($\to 302$) | Speedup vs. `goldbach_21` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| [`goldbach_25`](https://github.com/lengyijun/goldbach_tm) | 25 / 49 | 49 | 170,966 | 6,714,104 | 110,942,882 | 554,548,898 | 1.485× |
| [`goldbach_21`](https://github.com/google-deepmind/cryptids/blob/main/artifacts/goldbach_21/README.md) | 21 / 41 | 125 | 339,411 | 11,580,401 | 173,537,165 | 823,300,953 | 1.000× |
| **`goldbach_19_k14_boot`** | **19 / 37** | **50** | **180,247** | **7,681,657** | **125,165,716** | **605,527,702** | **1.360×** |

### Equivalent 19-State Variants Discovered in the Same Family

Alongside the formalized baseline `M0` (`goldbach_19_k14_boot`), three closely related 19-state variants were identified and verified on $n = 4..120$ and `[1..35]×[2..35]`:
- `goldbach_19_v1` (`14(0): 0R4 → 1R4`, SHA-256 `5e8b81e1baa8edf10834f4de92d36ba6cbc877f03a0fadb8e5fc9b239436a21d`)
- `goldbach_19_v2` (`3(1): 0L4 → 0L17, 4(1): 1L13 → 0L13`, SHA-256 `b8d02cd00d0a450c3b4480e7be4640cdc5dec5c9a740cfe38f4de4fac19069f4`)
- `M1_wave2_1` (`3(1): 0L4 → 0L17, 4(1): 1L13 → 0L13, 17(0): 0L9 → 1L16`, SHA-256 `1b876c2be37540aff86ac669a01cc9481526bc721e9a1cdd4beb13d247319811`)

---

## Acknowledgments

- **AI Assistance:** Developed by `Teruhashisama` with assistance from **Gemini-neon**. All formal theorems are kernel-checked by Lean 4.16.0.
- **Prior Work:** Inspired by and benchmarked against the Busy Beaver / `bbchallenge` Cryptids community, including Yijun Leng's 25-state machine ([`lengyijun/goldbach_tm`](https://github.com/lengyijun/goldbach_tm)) and Google DeepMind's 21-state machine ([`google-deepmind/cryptids`](https://github.com/google-deepmind/cryptids)).

---

<a id="简体中文说明"></a>
## 简体中文说明

本仓库发布了 **19 状态、2 符号、全 `0` 空白纸带启动** 的哥德巴赫图灵机 **`goldbach_19_k14_boot`**，并提供完整的人工可读证明与 **零 Mathlib、零 `sorry`、零 `native_decide`、零自定义公理的 Lean 4.16.0 端到端形式化证明**，严格证明其在教科书 `Int → Bool` 空白纸带语义下停机当且仅当哥德巴赫猜想不成立：

$$\text{stdHalts}(\text{goldbach19}) \iff \neg\,\text{GoldbachConjecture}.$$

相比既有公开纪录（Yijun Leng 的 25 态机 [`goldbach_25`](https://github.com/lengyijun/goldbach_tm) 与 Google DeepMind 的 21 态机 [`goldbach_21`](https://github.com/google-deepmind/cryptids/blob/main/artifacts/goldbach_21/README.md)），`goldbach_19_k14_boot` 将状态数降至 **19 态**（37 条非停机转移 + 唯一停机转移 `(2,0)=---`），同时在空白纸带演化至 $n = 300$ 的 6.055 亿步基准上比 `goldbach_21` 快 **1.360 倍**。

- **完整精炼版证明：** [中文精炼版证明 (`docs/PROOF_CONCISE_ZH.md`)](docs/PROOF_CONCISE_ZH.md) | [English Proof (`docs/PROOF_CONCISE_EN.md`)](docs/PROOF_CONCISE_EN.md)

### 1. 一键验证（Lean 4.16.0，零外部依赖）

无需安装 Mathlib 或任何第三方 Lean 包。安装 [Lean 4 / `elan`](https://lean-lang.org/) 后（`lean-toolchain` 已锁定 `leanprover/lean4:v4.16.0`），执行：

```bash
cd lean4
lake clean && lake build
```

预期全部 5 个模块零错误、零警告、零 `sorry`、零 `native_decide` 编译通过，且顶层主定理仅依赖 Lean 4 的三条标准公理 `[propext, Classical.choice, Quot.sound]`。

如需同时运行独立的 Node.js 与 Rust 交叉验证脚本（分别核验 50 步空白带自举、`[1..40]×[2..40]` / `[1..50]×[2..50]` 全配对宏转移，以及 $n = 4..120$ 与 $n = 4..302$ 空白纸带演化）：

```bash
node verify/verify_gb19.mjs
rustc -O verify/verify_gb19.rs -o /tmp/verify_gb19_rs && /tmp/verify_gb19_rs
```

### 2. 核心设计亮点

1. **50 步零代价空白纸带自举：** 从全 `0` 空白纸带、状态 `0` 出发，仅需 50 步即可构造 `1110111`（`pairCfg(2, 2)`，对应 $n = 4$）。
2. **14 态单零安全素性核（状态 `0..13`）：** 仅需待测一元块 `1^(p+1)` 左右各 1 个分隔零即可安全完成试除与模减循环，不破坏外部任意纸带内容；素数退出将磁头精准衔接至下一块入口，合数退出无损恢复 `1^(p+1)` 并转入状态 `15`。
3. **5 态统一外层控制器（状态 `14..18`）：** 围绕单一 **3 步无损净左移环**（`16(1)→0L10 → 10(1)→1R9 → 9(0)→1L16`）、**6 步跨分隔零跳** 与 **8 步左边界自动反弹**，将左合数回溯、右合数回溯与双素数合并推进压缩至 5 个状态。

### 3. 致谢与 AI 辅助声明

- **AI 辅助完成声明：** 本项目（包括 19 态图灵机的构造分析与 Lean 4 形式化验证）由 `Teruhashisama` 在 **Gemini-neon** 辅助下完成。仓库内全部数学证明均独立经由 Lean 4.16.0 内核验证通过（并辅以独立 Node.js 与 Rust 脚本交叉核验），任何结论均不依赖对 AI 输出的信任。
- **前人工作致谢：** 本研究承接 Busy Beaver 及 `bbchallenge` Cryptids 社区围绕小型哥德巴赫图灵机的探索成果，致谢 Yijun Leng 的 25 态基准 [`goldbach_25`](https://github.com/lengyijun/goldbach_tm) 与 Google DeepMind 的 21 态基准 [`goldbach_21`](https://github.com/google-deepmind/cryptids)。

本仓库以 [MIT License](LICENSE) 开源发布。
