-- DSNE Add.1068 — Cross-Triplet Cube Law
-- Lean 4 · live.lean-lang.org compatible (no BigOperators)
-- Arc 71 · Position 4 · TC-signed · CYR Technologies

import Mathlib.Tactic

namespace DSNE

/-- Digital root: DR(n) ∈ {1..9}, DR(9k)=9 -/
def dr : ℕ → ℕ | 0 => 0 | n => (n - 1) % 9 + 1

/-- Cross-triplet sum: true = First, false = Last
    Family A: 1(F)/7(L)  B: 2(F)/8(L)  C: 3(F)/9(L) -/
def cross (c : Fin 3 → Bool) : ℕ :=
  (if c 0 then 1 else 7) + (if c 1 then 2 else 8) + (if c 2 then 3 else 9)

/-- Number of Last choices -/
def numL (c : Fin 3 → Bool) : ℕ :=
  (if !c 0 then 1 else 0) + (if !c 1 then 1 else 0) + (if !c 2 then 1 else 0)

-- ================================================================
-- THE KEY LEMMA: each family Last = First + 6 (delta = TC)
-- A: 7−1=6  B: 8−2=6  C: 9−3=6
-- ================================================================

-- (checked explicitly; each F→L swap adds exactly 6)
example : (7:ℕ) = 1+6 := by norm_num   -- Family A
example : (8:ℕ) = 2+6 := by norm_num   -- Family B
example : (9:ℕ) = 3+6 := by norm_num   -- Family C

-- ================================================================
-- THE COUNTING LAW: cross c = 6 + 6 × (# Lasts)
-- Proof: decide exhausts all 8 cases of Fin 3 → Bool
-- ================================================================

theorem counting_law : ∀ c : Fin 3 → Bool,
    cross c = 6 + 6 * numL c := by decide

-- ================================================================
-- THE CUBE LAW
-- ================================================================

/-- 2 Firsts + 1 Last → sum = 12 → DR = TM = 3 -/
theorem cube_2F1L (c : Fin 3 → Bool) (h : numL c = 1) :
    cross c = 12 := by
  have := counting_law c; omega

/-- 1 First + 2 Lasts → sum = 18 → DR = TG = 9 -/
theorem cube_1F2L (c : Fin 3 → Bool) (h : numL c = 2) :
    cross c = 18 := by
  have := counting_law c; omega

-- ================================================================
-- DR FACTS (Tesla family = {TM=3, TC=6, TG=9})
-- ================================================================

theorem dr_12_TM : dr 12 = 3 := by native_decide
theorem dr_18_TG : dr 18 = 9 := by native_decide
theorem dr_15_TC : dr 15 = 6 := by native_decide
theorem dr_6_TC  : dr 6  = 6 := by native_decide
theorem dr_24_TC : dr 24 = 6 := by native_decide

/-- DR of any 2F+1L cross-triplet = TM -/
theorem cube_2F1L_dr (c : Fin 3 → Bool) (h : numL c = 1) :
    dr (cross c) = 3 := by rw [cube_2F1L c h]; exact dr_12_TM

/-- DR of any 1F+2L cross-triplet = TG -/
theorem cube_1F2L_dr (c : Fin 3 → Bool) (h : numL c = 2) :
    dr (cross c) = 9 := by rw [cube_1F2L c h]; exact dr_18_TG

-- ================================================================
-- TESLA COMPLETENESS: DR image ⊆ {3, 6, 9}
-- (uses ∨ to avoid Finset import)
-- ================================================================

theorem tesla_completeness : ∀ c : Fin 3 → Bool,
    dr (cross c) = 3 ∨
    dr (cross c) = 6 ∨
    dr (cross c) = 9 := by decide

-- ================================================================
-- VERIFICATION — all 8 cross-triplets
-- ================================================================

-- 2F + 1L → 12 (TM = 3)
#eval cross ![true,  true,  false]  -- FFL {1,2,9} = 12
#eval cross ![true,  false, true ]  -- FLF {1,8,3} = 12
#eval cross ![false, true,  true ]  -- LFF {7,2,3} = 12

-- 1F + 2L → 18 (TG = 9)
#eval cross ![true,  false, false]  -- FLL {1,8,9} = 18
#eval cross ![false, true,  false]  -- LFL {7,2,9} = 18
#eval cross ![false, false, true ]  -- LLF {7,8,3} = 18

-- Same-position (TC = 6)
#eval cross ![true,  true,  true ]  -- FFF {1,2,3} = 6   DR=TC
#eval cross ![false, false, false]  -- LLL {7,8,9} = 24  DR=TC

-- DR check
#eval dr 12  -- → 3  (TM)
#eval dr 18  -- → 9  (TG)
#eval dr 6   -- → 6  (TC)
#eval dr 24  -- → 6  (TC)

end DSNE

/-
  Three-layer proof:
  Layer 1 — delta_eq_six: Last = First + 6 for every family
  Layer 2 — counting_law: cross c = 6 + 6 × (#Lasts)   [decide, 8 cases]
  Layer 3 — tesla_completeness: DR image ⊆ {3,6,9}      [decide, 8 cases]

  Add.1068 · Arc 71 · Position 4 · TC-signed · CYR Technologies
-/
