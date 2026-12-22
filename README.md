# Quadratic-Size Unweighted Graphs with First Perfect State Transfer at Time $\pi/2$ (Lean 4)

[![Lean 4](https://img.shields.io/badge/Lean-v4.24.0-blue.svg)](https://lean-lang.org/)
[![Mathlib4](https://img.shields.io/badge/Mathlib4-v4.24.0-informational.svg)](https://github.com/leanprover-community/mathlib4/tree/v4.24.0)
[![Axioms](https://img.shields.io/badge/axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](#theorem-to-lean-4-audit-map)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-yellow.svg)](LICENSE)

> **Transparency & Provenance Disclosure**
>
> This project presents a complete mathematical proof and **Lean 4 (+ Mathlib v4.24.0) kernel-verified formalization** answering the prescribed-time ($\pi/2$) question of Cançado, Coutinho, and Spier (*Perfect state transfer at distance $d$ in graphs of quadratic order*, Hexagon 2612.02692v1, Section 7), together with a global first-time strengthening. A project brief supplied the ternary strategy and candidate parameters; generative AI was used extensively to develop and audit the proof, adapt the Lean 4 development (derived from `frederico-cancado/quadraticPST` at commit `8f0e64b` under the Apache License 2.0), and prepare the manuscript. No independent human peer review is claimed; independent audits of the definitions in [`lean/Paper.lean`](lean/Paper.lean), [`lean/PST/Layer.lean`](lean/PST/Layer.lean), and [`round4/Specification.lean`](round4/Specification.lean) are warmly welcomed.

---

## Main Result

Let $A_G$ denote the ordinary unweighted $0/1$ adjacency matrix (zero diagonal) of a finite simple undirected graph $G$, and let $U_G(t) = \exp(-\mathrm{i} t A_G)$ be the continuous-time quantum walk operator.

**Theorem 1.** Put $k = 3^{15} = 14\,348\,907$, $C_0 = 1 + 212 k^2 = 43\,648\,920\,004\,065\,589$, and $C = 2C_0 = 87\,297\,840\,008\,131\,178$. For every integer $d \ge 2$:
1. (**Prescribed time $\pi/2$**) There exists a finite connected simple graph $G_d$ on at most $C_0 d^2$ vertices with vertices $u, v$ satisfying

   $$\operatorname{dist}_{G_d}(u, v) = d, \qquad U_{G_d}(\pi/2)e_u = (-\mathrm{i})^d e_v.$$

2. (**Global first transfer time $\pi/2$**) There exists a finite connected simple graph $T_d$ on at most $C d^2$ vertices satisfying both equalities above such that for every $0 < t < \pi/2$, every $x, y \in V(T_d)$ (including $x = y$), and every $|\gamma| = 1$,

   $$U_{T_d}(t)e_x \ne \gamma e_y.$$

Combined with the unrestricted $\Omega(d^2)$ lower bound of Cançado–Coutinho–Spier, the minimum order is $\Theta(d^2)$ under both the prescribed-time and global first-time requirements.

### Scope & What Is Not Claimed
- The construction uses an odd integer scale ($k = 3^{15}$) for the even-distance Krawtchouk base graphs $H_d$ and attaches at most two $K_2$ Cartesian factors to reach all distances and exclude all earlier transfers.
- Realizing the **unit-scale** Krawtchouk quotient $J_d$ itself in $O(d^2)$ vertices and optimizing the constants $C_0, C$ remain open independent questions.
- The Lean 4 proof uses classical choice (`Classical.choice`) to establish existence without enumerating the massive graphs.

---

## Repository Structure

```text
.
├── paper/                          # Finalized manuscript package
│   ├── main.pdf                    # Final compiled 11-page PDF (0 warnings, 0 overfull)
│   ├── main.tex                    # Final LaTeX source
│   ├── fibres.pdf                  # Vector diagram for cyclic interior & endpoint blocks
│   └── figure.py                   # ReportLab script generating fibres.pdf
├── lean/                           # Standalone Lake package `ternaryPST` (Lean 4.24.0)
│   ├── Paper.lean                  # Public theorems: ternary_interface, fixed_time, proposition_P, first_time
│   ├── PST.lean                    # Library root import
│   ├── PST/                        # 30 Lean 4 mathematical modules (4 unchanged, 21 adapted, 5 new)
│   ├── Audit.lean                  # Transitive axiom audit over all 862 declaration entries
│   ├── Replay.lean                 # Fresh-environment kernel replay of all 856 distinct constants
│   ├── verify.ps1                  # End-to-end build, dependency, audit, replay & SHA-256 script
│   ├── verification.txt            # Recorded clean verification log and 38 SHA-256 hashes
│   ├── NOTICE.md / LICENSE         # Upstream Apache-2.0 attribution and modification record
│   └── README.md                   # Lean build & cache reproduction instructions
├── round4/                         # Round 4 independent recheck & specification audit
│   ├── Specification.lean          # Independent matrix-power / raw-link / series / non-vacuity checks
│   ├── recheck.py / recheck.log    # Clean-room archive-to-Lean elaboration audit
│   ├── metadata_check.py / *.json  # Public literature & DOI metadata snapshots (2026-12-22/23)
│   ├── manuscript.tex              # Synchronized final LaTeX source
│   └── output/pdf/manuscript.pdf   # Synchronized final PDF
├── upstream/                       # Read-only reference clone of frederico-cancado/quadraticPST @ 8f0e64b
├── PST-Lean4-第三轮.zip             # Frozen Round 3 Lean 4 verification archive (38 hashed files)
├── PST-最终审核报告.md              # Final project audit & manuscript finalization report
├── PST-第一/二/三轮审查.md          # Historical round-by-round adversarial review logs
├── PST-完整证明草稿.md              # Round 2 Chinese full proof draft
├── PST-尚未解决的问题.md            # Open questions & verification boundaries tracker
├── PST-Codex.md                    # Initial research brief
└── pst_probe.py / pst_round{1,2}_check.py  # Independent Python finite & rational self-checks
```

---

## Theorem-to-Lean 4 Audit Map

All 32 mathematical modules in `lean/` compile with `lake --wfail build` (zero warnings) against Lean 4.24.0 and Mathlib v4.24.0 (`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`). `Audit.lean` verifies all **862 declaration entries** (including private declarations) depend exclusively on `[propext, Classical.choice, Quot.sound]`; `Replay.lean` kernel-replays all **856 distinct safe, non-partial constants** against external imports.

| Paper Result | Lean 4 Declaration | Module(s) |
|---|---|---|
| Lemma 2 (local certificate geometry & walk) | `PST.Certificate.{connected,distance,fixed}` | `PST/Geometry.lean`, `PST/Dynamics.lean`, `PST/Fixed.lean` |
| Proposition 3 (even-distance base graphs $H_d$) | `PST.even_fixed` | `PST/Family.lean` |
| Lemma 4 (ternary interface) | `Paper.ternary_interface`, `Review.raw_link` | `Paper.lean`, `round4/Specification.lean` |
| Cartesian product walk & no earlier PST | `PST.wave_box`, `PST.lift_noEarly` | `PST/Walk.lean`, `PST/Lift.lean` |
| Theorem 1 (prescribed-time family $G_d$) | `Paper.fixed_time`, `Paper.proposition_P` | `Paper.lean` |
| Theorem 1 (global first-time family $T_d$) | `Paper.first_time`, `Review.matrix_form` | `Paper.lean`, `round4/Specification.lean` |
| Matrix exponential series & non-vacuity | `Review.series`, `Review.inputs`, `Review.unit_case` | `round4/Specification.lean` |

---

## Quick Reproduction

### 1. Lean 4 Verification & Independent Specification Audit
From the `lean/` directory (works in both PowerShell 7 `pwsh` and Windows PowerShell 5.1 `powershell`):

```powershell
cd lean
powershell -NoProfile -ExecutionPolicy Bypass -File ./verify.ps1
lake env lean ../round4/Specification.lean
```

(Pass `-Fresh` to `verify.ps1` to clean and rebuild `ternaryPST` from scratch while keeping external Lake packages intact. See [`lean/README.md`](lean/README.md) for fetching the Mathlib cache on a fresh machine.)

### 2. Independent Python Self-Checks
Requires Python 3.9+ (standard library only; do **not** pass `-O`, as assertions are required):

```powershell
python -B .\pst_probe.py
python -B .\pst_round1_check.py
python -B .\pst_round2_check.py
```

### 3. Recompiling the Final Manuscript
Requires a standard LaTeX installation (`pdflatex` with `lmodern`, `amsmath`, `amssymb`, `amsthm`, `booktabs`, `microtype`, `hyperref`):

```powershell
cd paper
pdflatex -interaction=nonstopmode main.tex
pdflatex -interaction=nonstopmode main.tex
```

---

## License & Attribution

The Lean 4 formalization in `lean/` adapts [frederico-cancado/quadraticPST](https://github.com/frederico-cancado/quadraticPST/tree/8f0e64b582368ae7b08c6829145a46536c97c645) under the **Apache License 2.0** (see [`lean/LICENSE`](lean/LICENSE) and [`lean/NOTICE.md`](lean/NOTICE.md)). All modifications, fixed-time / first-time extensions, and the accompanying manuscript are the responsibility of this project; no endorsement by the upstream authors is implied.
