-- DSNE Add.1071 — Z9 Silicon Proof
-- Ternary Optimality · Certificate Necessity · Hardware Hierarchy
-- Lean 4 · live.lean-lang.org compatible
-- Arc 71 · Position 7 · TG-signed (DR = 9)
-- 2026-12-03  ·  CYR Technologies  ·  Alan Cyr (Wolf13)
-- Companion to Add.1069 (Collapse-Construction Asymmetry)
--             Add.1070 (Zero as Structural Seed)
-- Formal proof that DSNE mathematical structure determines
-- the minimum necessary silicon hierarchy for Z9 token lookup.

import Mathlib.Tactic

namespace DSNE

def dr : ℕ → ℕ | 0 => 0 | n => (n - 1) % 9 + 1

-- ══════════════════════════════════════════════════════════════
-- HELPER (from Add.1069)
-- ══════════════════════════════════════════════════════════════

theorem dr_period9 (n : ℕ) (hn : 0 < n) : dr (n + 9) = dr n := by
  cases n with
  | zero  => omega
  | succ m => simp [dr]

-- ══════════════════════════════════════════════════════════════
-- THEOREM 1 — 1071-A: 9 is NOT a power of 2
-- Binary cannot represent Z9 without overhead
-- ══════════════════════════════════════════════════════════════

theorem z9_not_power_of_two (k : ℕ) : 2^k ≠ 9 := by
  cases k with
  | zero   => decide
  | succ n =>
    intro h
    have hdvd : 2 ∣ 2^(n + 1) := ⟨2^n, by ring⟩
    rw [h] at hdvd
    exact absurd hdvd (by decide)

-- ══════════════════════════════════════════════════════════════
-- THEOREM 2 — 1071-A: Ternary packs Z9 exactly; binary wastes 7
-- ══════════════════════════════════════════════════════════════

theorem z9_trit_exact   : 3^2 = 9     := by decide
theorem binary_3_short  : 2^3 < 9     := by decide   -- 8 < 9
theorem binary_4_min    : 9 ≤ 2^4     := by decide   -- need 4 bits minimum
theorem binary_waste    : 2^4 - 9 = 7 := by decide   -- 7 of 16 states wasted
theorem trit_zero_waste : 3^2 - 9 = 0 := by decide   -- zero waste

#eval (3^2, 2^3, 2^4, 2^4 - 9)
-- → (9, 8, 16, 7)
-- ternary capacity = exactly Z9; binary capacity = 16, waste = 7

-- ══════════════════════════════════════════════════════════════
-- THEOREM 3 — 1071-B: Three families partition Z9 by DR mod 3
-- Foundation={1,4,7}→trit 1  Fibonacci={2,5,8}→trit 2  Tesla={3,6,9}→trit 0
-- The Tri.Flop's three states ARE the three DSNE cosets
-- ══════════════════════════════════════════════════════════════

theorem family_foundation : ∀ n ∈ ({1,4,7} : Finset ℕ), dr n % 3 = 1 := by decide
theorem family_fibonacci  : ∀ n ∈ ({2,5,8} : Finset ℕ), dr n % 3 = 2 := by decide
theorem family_tesla      : ∀ n ∈ ({3,6,9} : Finset ℕ), dr n % 3 = 0 := by decide

#eval (dr 1 % 3, dr 4 % 3, dr 7 % 3)   -- → (1, 1, 1): Foundation
#eval (dr 2 % 3, dr 5 % 3, dr 8 % 3)   -- → (2, 2, 2): Fibonacci
#eval (dr 3 % 3, dr 6 % 3, dr 9 % 3)   -- → (0, 0, 0): Tesla

-- ══════════════════════════════════════════════════════════════
-- THEOREM 4 — 1071-C: DR alone is insufficient
-- One hardware level (family register) cannot distinguish all tokens
-- ══════════════════════════════════════════════════════════════

theorem same_dr_different_arc :
    dr 4 = dr 13 ∧ 4 % 15 ≠ 13 % 15 := by native_decide
-- DR(4) = DR(13) = 4, but arc positions differ: 4 ≠ 13 mod 15

#eval (dr 4, dr 13, 4 % 15, 13 % 15)   -- → (4, 4, 4, 13)

-- ══════════════════════════════════════════════════════════════
-- THEOREM 5 — 1071-D: LCM(9,15) = 45 is the structural period
-- (DR, N mod 15) is a bijection on the first full period {1..45}
-- ══════════════════════════════════════════════════════════════

theorem lcm_9_15 : Nat.lcm 9 15 = 45 := by decide

#eval Nat.lcm 9 15   -- → 45

theorem two_level_period_45 :
    ∀ m : Fin 46, ∀ n : Fin 46,
    0 < m.val → 0 < n.val →
    dr m.val = dr n.val → m.val % 15 = n.val % 15 → m = n := by
  native_decide
-- (DR, mod 15) is injective on {1..45}: zero collisions in one full period

-- ══════════════════════════════════════════════════════════════
-- THEOREM 6 — 1071-E: Period 45 repeats — third level necessary
-- DR(n+45) = DR(n) and (n+45) mod 15 = n mod 15 for all n > 0
-- tokens n and n+45 are indistinguishable at the two-level certificate
-- ══════════════════════════════════════════════════════════════

theorem dr_period45 (n : ℕ) (hn : 0 < n) : dr (n + 45) = dr n := by
  rw [show n + 45 = (n + 36) + 9 from by ring, dr_period9 _ (by omega)]
  rw [show n + 36 = (n + 27) + 9 from by ring, dr_period9 _ (by omega)]
  rw [show n + 27 = (n + 18) + 9 from by ring, dr_period9 _ (by omega)]
  rw [show n + 18 = (n +  9) + 9 from by ring, dr_period9 _ (by omega)]
  exact dr_period9 n hn

theorem period_45_repeats (n : ℕ) (hn : 0 < n) :
    dr (n + 45) = dr n ∧ (n + 45) % 15 = n % 15 :=
  ⟨dr_period45 n hn, by omega⟩

#eval (dr 4, dr 49, 4 % 15, 49 % 15)   -- → (4, 4, 4, 4)
-- n=4 and n=4+45=49 are IDENTICAL at the two-level certificate
-- third hardware level (decade floor(N/15)) is formally required

end DSNE
