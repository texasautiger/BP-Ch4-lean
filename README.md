# Bohner–Peterson, Chapter 4: Self-Adjoint Equations — Lean 4 formalization

Lean 4 / Mathlib formalization of Chapter 4 of

> M. Bohner, A. Peterson, *Dynamic Equations on Time Scales: An Introduction with Applications*,
> Birkhäuser, Boston, 2001.

It builds on [`timescales-lean/TimeScales`](https://github.com/timescales-lean/TimeScales)
(Chapters 1–2) and [`BP-Ch3-lean`](https://github.com/texasautiger/BP-Ch3-lean) (Chapter 3).

| File | Book | Contents |
| --- | --- | --- |
| `BPCh4/Basic.lean` | §4.1 | `𝔻`, `Lx = (p x^Δ)^Δ + q x^σ`, solutions, Exercise 4.1 |
| `BPCh4/Picard.lean` | §4.1 | Auxiliary: the first order system for `(x, p x^Δ)`, Picard iteration |
| `BPCh4/Existence.lean` | §4.1 | Theorem 4.5 (existence and uniqueness for IVPs) |
| `BPCh4/SelfAdjointForm.lean` | §4.1 | Theorems 4.12, 4.17 |
| `BPCh4/Prufer.lean` | §4.1 | Prüfer transformation, Theorem 4.19 |
| `BPCh4/Lagrange.lean` | §4.1, §4.5 | Wronskian, Lagrange identity, Abel (4.27–4.32), Green's theorem 4.94 |
| `BPCh4/Cauchy.lean` | §4.1 | Cauchy function, Theorems 4.24, 4.26, 4.33, Example 4.22, Exercise 4.34 |
| `BPCh4/Riccati.lean` | §4.2 | Generalized zeros, disconjugacy, Riccati equation (4.35–4.43) |
| `BPCh4/Oscillation.lean` | §4.2 | Oscillation criteria (4.44–4.51) |
| `BPCh4/Disconjugacy.lean` | §4.3 | Theorems 4.53–4.57, Exercise 4.58 |
| `BPCh4/Factorization.lean` | §4.3 | Pólya and Trench factorizations, recessive solutions, Leighton–Wintner (4.59–4.64) |
| `BPCh4/BVP.lean` | §4.4 | Two point BVPs and Green's functions (4.67–4.86) |
| `BPCh4/Periodic.lean` | §4.4 | Periodic BVPs (4.87–4.89) |
| `BPCh4/Eigenvalue/Basic.lean` | §4.5 | Sturm–Liouville problems (4.92–4.100) |
| `BPCh4/Eigenvalue/Picone.lean` | §4.5 | Picone identities (4.101, 4.102) |
| `BPCh4/Eigenvalue/Oscillation.lean` | §4.5 | Oscillation, comparison, Rayleigh (4.103, 4.104, 4.106–4.108) |
| `BPCh4/Eigenvalue/Count.lean` | §4.5 | The number of eigenvalues (4.105) |

**Status:** every statement is written in Lean and proved; there is no `sorry`.
Departures from the printed text are listed in [`FORMALIZATION_NOTES.md`](FORMALIZATION_NOTES.md).

## Build

```bash
lake exe cache get
lake build
lake env lean scripts/audit_axioms.lean
```

Lean code: Apache-2.0. Blueprint prose: CC-BY-4.0.
