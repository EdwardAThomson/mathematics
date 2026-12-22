/-
`Rayo.Counts` — kernel-checked symbol counts for the K-table and the
reuse program.

## Why this file exists

The K-files (`K0.lean`–`K6.lean`, `K6Chain.lean`) prove that `phi0`…`phi6`
and `phi6chain` name `0`…`6`, and their docstrings give hand counts of a
*convention string* for each formula (10, 30, 128, 403, 1228, 3703, 11128;
388). Those counts were not a function of the Lean term: `Formula` has no
`∃` constructor, so `∃v φ` is stored as `¬∀v¬φ`, and the same shape also
arises when a `∀`-formula is negated (`¬φ₀(c)` with `φ₀(c) = ∀u¬(u∈c)`).
A convention counter must decide, at each `¬∀¬` node, whether it is one
primitive `∃` (`+4`) or a negated `∀` around a negation (`+10`). The
docstrings made that choice by hand; an AST counter that always collapses
gets 122/385/… instead of 128/403/….

## What this file does

* `CFormula` is `Formula` plus an explicit `ex` constructor: a *tagged*
  convention formula. `CFormula.erase` sends `ex n φ` to `¬∀n¬φ` and is the
  identity on every other constructor. `CFormula.cost` is the convention
  count (atom 3, `¬` `+3`, `∧` `+3`, `∀`/`∃` `+4`), now a function of the
  tagged term.
* For every helper and every `phiK`, a tagged twin `…T` with the `∃`s
  placed where the docstring's convention form puts them, a theorem
  `(…T).erase = …` proved by `rfl` (so the tagged term *is* the formula
  whose meaning the K-files prove), and a theorem `(phiKT).cost = n_k`
  proved by `decide`.
* The untagged collapse count (`collapseCost`, every `¬∀¬` read as `∃`) is
  also machine-checked: 10, 30, 122, 385, 1174, 3541, 10642, 388. Because
  `∃v φ` and `¬∀v¬φ` are interchangeable in the convention, this is an
  equally valid (and smaller) upper bound for the same Lean formulas. The
  docstring numbers are the counts of one particular rendering, not
  minima.
* `sixProgram.cost = 550` and `sixProgram.marginalCost = 148` by `decide`.
  In `sixProgram` every `¬∀¬` node is a deliberate `∃` (each negated
  sub-formula is a `ref`, never a `∀`), so `costF'`'s collapse rule is the
  docstring's rendering there; the six definition bodies are also checked
  individually (10, 30, 56, 79, 102, 125).

Everything is proved by `rfl` or `decide` (kernel reduction). There is no
`native_decide`. The tagged counts and the `erase` equations use no axioms at
all; the collapse counts and the program counts use `propext` only (from the
equation compiler for overlapping patterns).

What is machine-checked is that the tagged string has this length and erases
to the Lean formula whose meaning is proved. That these are *upper bounds* on
the shortest naming formula is immediate; nothing here bounds the minimum
from below.
-/

import Rayo.K6
import Rayo.K6Chain
import Rayo.ReuseSix

namespace Rayo

/-- A convention formula with `∃` as an explicit, tagged constructor. -/
inductive CFormula where
  | mem  : Nat → Nat → CFormula
  | eq   : Nat → Nat → CFormula
  | neg  : CFormula → CFormula
  | conj : CFormula → CFormula → CFormula
  | all  : Nat → CFormula → CFormula
  | ex   : Nat → CFormula → CFormula
  deriving Repr, DecidableEq

namespace CFormula

/-- Erase tags: `∃n φ` becomes the mechanization `¬∀n¬φ` used by `Formula`. -/
def erase : CFormula → Formula
  | .mem i j  => .mem i j
  | .eq i j   => .eq i j
  | .neg f    => .neg f.erase
  | .conj f g => .conj f.erase g.erase
  | .all n f  => .all n f.erase
  | .ex n f   => .neg (.all n (.neg f.erase))

/-- The convention symbol count (`convention-notes.md` §2/§4): atom 3,
`¬φ` is `|φ|+3`, `(φ ∧ ψ)` is `|φ|+|ψ|+3`, `∀v(φ)` and `∃v(φ)` are
`|φ|+4`. -/
def cost : CFormula → Nat
  | .mem _ _  => 3
  | .eq _ _   => 3
  | .neg f    => f.cost + 3
  | .conj f g => f.cost + g.cost + 3
  | .all _ f  => f.cost + 4
  | .ex _ f   => f.cost + 4

end CFormula

/-- The count an untagged AST walker gives: every `¬∀¬` is read as one
`∃`. Equal to `costF'` on the image of `Formula` in `Formula'`. -/
def collapseCost : Formula → Nat
  | .neg (.all _ (.neg f)) => collapseCost f + 4
  | .mem _ _  => 3
  | .eq _ _   => 3
  | .neg f    => collapseCost f + 3
  | .conj f g => collapseCost f + collapseCost g + 3
  | .all _ f  => collapseCost f + 4

open CFormula

/-! ## Tagged helpers, each erasing to the K-file helper by `rfl` -/

/-- `φ₀(t) = ∀u ¬(u ∈ t)`: no `∃`. -/
def zT (t inner : Nat) : CFormula := .all inner (.neg (.mem inner t))
theorem zT_erase (t inner : Nat) : (zT t inner).erase = zF t inner := rfl

/-- `φ₁(t) = (∃u (u ∈ t)) ∧ ∀u ∀v ¬((u ∈ t) ∧ (v ∈ u))`. -/
def oneT (t u v : Nat) : CFormula :=
  .conj
    (.ex u (.mem u t))
    (.all u (.all v (.neg (.conj (.mem u t) (.mem v u)))))
theorem oneT_erase (t u v : Nat) : (oneT t u v).erase = oneF t u v := rfl

def twoT (t a b c z1 o1 o2 cz co1 co2 : Nat) : CFormula :=
  .conj
    (.ex a (.conj (.mem a t) (zT a z1)))
    (.conj
      (.ex b (.conj (.mem b t) (oneT b o1 o2)))
      (.all c (.neg (.conj (.mem c t)
        (.conj (.neg (zT c cz)) (.neg (oneT c co1 co2)))))))
theorem twoT_erase (t a b c z1 o1 o2 cz co1 co2 : Nat) :
    (twoT t a b c z1 o1 o2 cz co1 co2).erase = twoF t a b c z1 o1 o2 cz co1 co2 := rfl

def threeT (t : Nat) : CFormula :=
  .conj
    (.ex 6 (.conj (.mem 6 t) (zT 6 10)))
    (.conj
      (.ex 7 (.conj (.mem 7 t) (oneT 7 11 12)))
      (.conj
        (.ex 8 (.conj (.mem 8 t) (twoT 8 13 14 15 16 17 18 19 20 21)))
        (.all 9 (.neg (.conj (.mem 9 t)
          (.conj (.neg (zT 9 22))
            (.conj (.neg (oneT 9 23 24))
              (.neg (twoT 9 25 26 27 28 29 30 31 32 33)))))))))
theorem threeT_erase (t : Nat) : (threeT t).erase = threeF t := rfl

def threeGT (t : Nat) : CFormula :=
  .conj
    (.ex 7 (.conj (.mem 7 t) (zT 7 11)))
    (.conj
      (.ex 8 (.conj (.mem 8 t) (oneT 8 12 13)))
      (.conj
        (.ex 9 (.conj (.mem 9 t) (twoT 9 14 15 16 17 18 19 20 21 22)))
        (.all 10 (.neg (.conj (.mem 10 t)
          (.conj (.neg (zT 10 23))
            (.conj (.neg (oneT 10 24 25))
              (.neg (twoT 10 26 27 28 29 30 31 32 33 34)))))))))
theorem threeGT_erase (t : Nat) : (threeGT t).erase = threeG t := rfl

def fourT (t : Nat) : CFormula :=
  .conj
    (.ex 35 (.conj (.mem 35 t) (zT 35 36)))
    (.conj
      (.ex 37 (.conj (.mem 37 t) (oneT 37 38 39)))
      (.conj
        (.ex 40 (.conj (.mem 40 t) (twoT 40 41 42 43 44 45 46 47 48 49)))
        (.conj
          (.ex 3 (.conj (.mem 3 t) (threeGT 3)))
          (.all 4 (.neg (.conj (.mem 4 t)
            (.conj (.neg (zT 4 50))
              (.conj (.neg (oneT 4 51 52))
                (.conj (.neg (twoT 4 53 54 55 56 57 58 59 60 61))
                  (.neg (threeGT 4)))))))))))
theorem fourT_erase (t : Nat) : (fourT t).erase = fourF t := rfl

def fiveT (t : Nat) : CFormula :=
  .conj
    (.ex 100 (.conj (.mem 100 t) (zT 100 101)))
    (.conj
      (.ex 102 (.conj (.mem 102 t) (oneT 102 103 104)))
      (.conj
        (.ex 105 (.conj (.mem 105 t) (twoT 105 106 107 108 109 110 111 112 113 114)))
        (.conj
          (.ex 5 (.conj (.mem 5 t) (threeGT 5)))
          (.conj
            (.ex 115 (.conj (.mem 115 t) (fourT 115)))
            (.all 2 (.neg (.conj (.mem 2 t)
              (.conj (.neg (zT 2 116))
                (.conj (.neg (oneT 2 117 118))
                  (.conj (.neg (twoT 2 119 120 121 122 123 124 125 126 127))
                    (.conj (.neg (threeGT 2))
                      (.neg (fourT 2)))))))))))))
theorem fiveT_erase (t : Nat) : (fiveT t).erase = fiveF t := rfl

/-! ## Tagged `φ₀`…`φ₆` -/

def phi0T : CFormula := .all 1 (.neg (.mem 1 0))
theorem phi0T_erase : phi0T.erase = phi0 := rfl

def phi1T : CFormula :=
  .conj
    (.ex 1 (.mem 1 0))
    (.all 2 (.all 3 (.neg (.conj (.mem 2 0) (.mem 3 2)))))
theorem phi1T_erase : phi1T.erase = phi1 := rfl

def phi2T : CFormula :=
  .conj
    (.ex 1 (.conj (.mem 1 0) (zT 1 4)))
    (.conj
      (.ex 2 (.conj (.mem 2 0) (oneT 2 5 6)))
      (.all 3 (.neg (.conj (.mem 3 0)
        (.conj (.neg (zT 3 7)) (.neg (oneT 3 8 9)))))))
theorem phi2T_erase : phi2T.erase = phi2 := rfl

def phi3T : CFormula :=
  .conj
    (.ex 1 (.conj (.mem 1 0) (zT 1 5)))
    (.conj
      (.ex 2 (.conj (.mem 2 0) (oneT 2 6 7)))
      (.conj
        (.ex 3 (.conj (.mem 3 0) (twoT 3 8 9 10 11 12 13 14 15 16)))
        (.all 4 (.neg (.conj (.mem 4 0)
          (.conj (.neg (zT 4 17))
            (.conj (.neg (oneT 4 18 19))
              (.neg (twoT 4 20 21 22 23 24 25 26 27 28)))))))))
theorem phi3T_erase : phi3T.erase = phi3 := rfl

def phi4T : CFormula :=
  .conj
    (.ex 1 (.conj (.mem 1 0) (zT 1 34)))
    (.conj
      (.ex 2 (.conj (.mem 2 0) (oneT 2 35 36)))
      (.conj
        (.ex 3 (.conj (.mem 3 0) (twoT 3 37 38 39 40 41 42 43 44 45)))
        (.conj
          (.ex 4 (.conj (.mem 4 0) (threeT 4)))
          (.all 5 (.neg (.conj (.mem 5 0)
            (.conj (.neg (zT 5 46))
              (.conj (.neg (oneT 5 47 48))
                (.conj (.neg (twoT 5 49 50 51 52 53 54 55 56 57))
                  (.neg (threeT 5)))))))))))
theorem phi4T_erase : phi4T.erase = phi4 := rfl

def phi5T : CFormula :=
  .conj
    (.ex 1 (.conj (.mem 1 0) (zT 1 62)))
    (.conj
      (.ex 2 (.conj (.mem 2 0) (oneT 2 63 64)))
      (.conj
        (.ex 3 (.conj (.mem 3 0) (twoT 3 65 66 67 68 69 70 71 72 73)))
        (.conj
          (.ex 4 (.conj (.mem 4 0) (threeGT 4)))
          (.conj
            (.ex 5 (.conj (.mem 5 0) (fourT 5)))
            (.all 6 (.neg (.conj (.mem 6 0)
              (.conj (.neg (zT 6 74))
                (.conj (.neg (oneT 6 75 76))
                  (.conj (.neg (twoT 6 77 78 79 80 81 82 83 84 85))
                    (.conj (.neg (threeGT 6))
                      (.neg (fourT 6)))))))))))))
theorem phi5T_erase : phi5T.erase = phi5 := rfl

def phi6T : CFormula :=
  .conj
    (.ex 1 (.conj (.mem 1 0) (zT 1 62)))
    (.conj
      (.ex 2 (.conj (.mem 2 0) (oneT 2 63 64)))
      (.conj
        (.ex 3 (.conj (.mem 3 0) (twoT 3 65 66 67 68 69 70 71 72 73)))
        (.conj
          (.ex 4 (.conj (.mem 4 0) (threeGT 4)))
          (.conj
            (.ex 5 (.conj (.mem 5 0) (fourT 5)))
            (.conj
              (.ex 7 (.conj (.mem 7 0) (fiveT 7)))
              (.all 6 (.neg (.conj (.mem 6 0)
                (.conj (.neg (zT 6 74))
                  (.conj (.neg (oneT 6 75 76))
                    (.conj (.neg (twoT 6 77 78 79 80 81 82 83 84 85))
                      (.conj (.neg (threeGT 6))
                        (.conj (.neg (fourT 6))
                          (.neg (fiveT 6)))))))))))))))
theorem phi6T_erase : phi6T.erase = phi6 := rfl

/-! ## Tagged `phi6chain` -/

def isEmptyAtT (w : Nat) : CFormula := .all 7 (.neg (.mem 7 w))

def isSuccAtT (a b : Nat) : CFormula :=
  .conj
    (.all 7 (.neg (.conj (.mem 7 a) (.conj (.neg (.mem 7 b)) (.neg (.eq 7 b))))))
    (.conj
      (.all 7 (.neg (.conj (.mem 7 b) (.neg (.mem 7 a)))))
      (.mem b a))

def bigConjChainT : CFormula :=
  .conj (isEmptyAtT 1)
    (.conj (isSuccAtT 2 1)
      (.conj (isSuccAtT 3 2)
        (.conj (isSuccAtT 4 3)
          (.conj (isSuccAtT 5 4)
            (.conj (isSuccAtT 6 5)
              (isSuccAtT 0 6))))))

def phi6chainT : CFormula :=
  .ex 1 (.ex 2 (.ex 3 (.ex 4 (.ex 5 (.ex 6 bigConjChainT)))))
theorem phi6chainT_erase : phi6chainT.erase = phi6chain := rfl

/-! ## The K-table counts, kernel-checked

These are the numbers in the K-file docstrings, `README.md` Part 2 and
`RAYO-EXPLAINER.md`. -/

theorem phi0T_cost : phi0T.cost = 10 := by decide
theorem phi1T_cost : phi1T.cost = 30 := by decide
theorem phi2T_cost : phi2T.cost = 128 := by decide
theorem phi3T_cost : phi3T.cost = 403 := by decide
theorem phi4T_cost : phi4T.cost = 1228 := by decide
theorem phi5T_cost : phi5T.cost = 3703 := by decide
theorem phi6T_cost : phi6T.cost = 11128 := by decide
theorem phi6chainT_cost : phi6chainT.cost = 388 := by decide

/-! ## The collapse counts of the same Lean formulas

Reading every `¬∀¬` as one `∃` is also a legitimate convention rendering of
the same formula, so these are equally valid upper bounds. The difference
from the table above is 6 per `¬φ₀(c)` clause (one in `φ₂`, rising to 81
in `φ₆`). -/

theorem phi0_collapseCost : collapseCost phi0 = 10 := by decide
theorem phi1_collapseCost : collapseCost phi1 = 30 := by decide
theorem phi2_collapseCost : collapseCost phi2 = 122 := by decide
theorem phi3_collapseCost : collapseCost phi3 = 385 := by decide
theorem phi4_collapseCost : collapseCost phi4 = 1174 := by decide
theorem phi5_collapseCost : collapseCost phi5 = 3541 := by decide
theorem phi6_collapseCost : collapseCost phi6 = 10642 := by decide
theorem phi6chain_collapseCost : collapseCost phi6chain = 388 := by decide

/-! ## The reuse program -/

theorem sixDefs_costs :
    sixDefs.map (fun d => costF' (d 0)) = [10, 30, 56, 79, 102, 125] := by decide
theorem sixProgram_marginalCost : sixProgram.marginalCost = 148 := by decide
theorem sixProgram_cost : sixProgram.cost = 550 := by decide

end Rayo
