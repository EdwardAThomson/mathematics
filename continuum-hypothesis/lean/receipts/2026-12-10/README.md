# Lean receipt, 2026-12-10: `RayoBoolos.CHStar`

For [CH-STAR-LEAN.md](../../reports/CH-STAR-LEAN.md).

- Base revision: main `ac922dd` plus this PR's changes.
- Toolchain: `leanprover/lean4:v4.32.2` release tarball from GitHub, its own
  `bin/lake`; committed `lake-manifest.json`, no `lake update`, no cache.
- `cd large-numbers/rayo-lean-boolos && lake build` from a fresh `.lake`
  (dependencies and Mathlib built from source): **Build completed
  successfully (1339 jobs)**, 26 modules, 0 warnings.
- `CHStar.lean` sha256 `33eaef954a18b7ff94e049ac3a9f30667130c072b31eabbd59503e7ad41da5e6`,
  751 lines; no `sorry`, `admit`, `axiom`, `native_decide`.
- `lake env lean ../reviews/lean-receipts/2026-12-10/AuditCHStar.lean`
  (output in `AuditCHStar.out.txt`): 76 public constants, 54 theorems
  (including generated equation lemmas), **0 non-standard axioms**.
  `sat_CHstar_iff`, `sat_nameF_iff`, `sat_CHstar_univ`, `sat_CHstar_Vωω`,
  `chain_union_le` use `propext`, `Classical.choice`, `Quot.sound`;
  `size_CHstar`, `size_nameF` use none.
