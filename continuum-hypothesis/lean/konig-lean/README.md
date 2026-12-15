# König: the continuum is not ℵ_ω (Lean)

Lean-coverage target 3 of [LEAN-COVERAGE.md](../LEAN-COVERAGE.md) (§5).
Written and built 2026-12-10 by Claude (an AI model).

## What is proved

[KonigContinuum.lean](KonigContinuum.lean), 102 lines, 11 theorems, Lean 4.32.2 + Mathlib
(commit `905b958`, the same Mathlib that `rayo-lean-boolos` gets through Foundation).

| Theorem | Statement |
|---|---|
| `konig` | ℵ₀ ≤ κ → κ < κ^cf(κ) (Mathlib's `lt_power_cof_ord`, König's theorem) |
| `lt_cof_two_power` | ℵ₀ ≤ κ → κ < cf(2^κ) (reproved from `konig`; agrees with Mathlib's `lt_cof_ord_power`) |
| `two_power_ne_of_cof_le` | ℵ₀ ≤ κ, cf(μ) ≤ κ → 2^κ ≠ μ |
| `aleph0_lt_cof_continuum` | ℵ₀ < cf(𝔠) |
| `continuum_ne_of_cof_eq_aleph0` | cf(μ) = ℵ₀ → 𝔠 ≠ μ |
| `cof_aleph_omega` | cf(ℵ_ω) = ℵ₀ |
| **`continuum_ne_aleph_omega`** | **𝔠 ≠ ℵ_ω** |
| `mk_real_ne_aleph_omega` | \|ℝ\| ≠ ℵ_ω |
| `continuum_ne_aleph_of_cof` | o a limit with cf(o) = ω → 𝔠 ≠ ℵ_o (ℵ_{ω·2}, ℵ_{ω²}, ℵ_{ω_ω}, ...) |
| `aleph_omega_lt_power_aleph0` | ℵ_ω < ℵ_ω^ℵ₀ |
| `aleph_omega_succ_le_power_aleph0` | ℵ_{ω+1} ≤ ℵ_ω^ℵ₀ (the "no new ω-sequences, so μ^ω unchanged" step in the ℵ_ω / ℵ_{ω+1} notes needs this inequality) |

Here cf(μ) is Mathlib's `μ.ord.cof`, 𝔠 is `Cardinal.continuum` (= 2^ℵ₀ by
`two_power_aleph0`), and the theorems are universe-polymorphic. König's theorem
itself (Σ κ_i < Π λ_i) is Mathlib's `Cardinal.sum_lt_prod`; this file does not
reprove it.

## Build receipt

```
cd large-numbers/konig-lean
<lean-4.32.2>/bin/lake build        # plain build, no `lake update`, no cache
# Build completed successfully (1686 jobs).   (Mathlib import closure from source, about 25 min on 4 cores)
<lean-4.32.2>/bin/lake env <lean-4.32.2>/bin/lean AuditKonig.lean
```

The axiom audit ([AuditKonig.lean](AuditKonig.lean), the 2026-12-09 audit
metaprogram pointed at this module; output in
[AuditKonig.out.txt](AuditKonig.out.txt)): 11 public constants, all depend on
exactly `propext`, `Classical.choice`, `Quot.sound`; 0 non-standard; no `sorry`.

Note on the first build: the very first `lake build` (the one that clones
Mathlib) runs Mathlib's cache hook and fails on `leantar`; a second plain
`lake build` then builds from source normally.
