-- DSNE Add.1070 — Zero as Structural Seed
-- Lean 4 · live.lean-lang.org compatible
-- Arc 71 · Position 6 · RK-signed (DR = 8)
-- 2026-12-03  ·  CYR Technologies  ·  Alan Cyr (Wolf13)

import Mathlib.Tactic

namespace DSNE

/-
  ZERO IS THE DECADE ANCHOR, NOT THE CYCLE MEMBER

  The number line in full:  0 1 2 3 4 5 6 7 8 9 | 10 11 12 13 14 15 16 17 18 19 | 20 ...
  Zero appears twice:
    (1) At the absolute ground: n=0, DR(0)=0 — the unique pre-DR value
    (2) "In place" at every decade: 10, 20, 30, 40, 50, 60, 70, 80, 90, 100 ...

  In both roles, zero is TRANSPARENT TO DR:
    — DR(0) = 0 (the only n with DR(n) ∉ {1..9})
    — DR(10·k) = DR(k) for all k > 0 (the zero digit adds nothing)

  The algebraic reason: 10 ≡ 1 (mod 9)
  Multiplying by 10 is multiplying by 1 in DR arithmetic.
  Zero "in place" leaves the structural address unchanged.

  The 10-digit decade:  0 1 2 3 4 5 6 7 8 9  — 10 elements, not 9
  The 9-value DR range:   1 2 3 4 5 6 7 8 9  — 9 elements, {1..9}
  Zero is the boundary: it is the missing 10th that completes the decade
  but sits outside the DR codomain, anchoring it from below.
-/

/-- Digital root (from Add.1068, Add.1069) -/
def dr : ℕ → ℕ | 0 => 0 | n => (n - 1) % 9 + 1

-- ================================================================
-- THEOREM 1: DR(0) = 0 — THE UNIQUE PRE-DR ANCHOR
-- Zero is the only natural number with DR value outside {1..9}
-- ================================================================

theorem dr_zero : dr 0 = 0 := rfl

-- ================================================================
-- THEOREM 2: DR(n) = 0 IFF n = 0
-- Zero is the unique null point of DR — the boundary of the codomain
-- Proof: for n = succ m, dr(n) = m%9+1 ≥ 1 — never zero
-- ================================================================

theorem dr_zero_iff (n : ℕ) : dr n = 0 ↔ n = 0 := by
  cases n with
  | zero  => simp [dr]
  | succ m => simp [dr]

-- ================================================================
-- THEOREM 3: 10 ≡ 1 (mod 9) — THE ALGEBRAIC GROUND
-- Multiplying by 10 is multiplying by 1 in mod-9 arithmetic.
-- This is WHY zero "in place" is transparent to DR.
-- ================================================================

theorem ten_mod_nine : 10 % 9 = 1 := by decide

-- ================================================================
-- THEOREM 4: DR(10·k) = DR(k) — DECADE TRANSPARENCY
-- The zero "in place" in 10, 20, 30 ... leaves DR unchanged.
-- Adding a zero digit to a number does not change its structural address.
-- Proof: (10(m+1)-1)%9 = (10m+9)%9 = m%9; since 10m+9 = 9(m+1)+m → omega
-- ================================================================

theorem dr_decade_transparent (k : ℕ) (hk : 0 < k) : dr (10 * k) = dr k := by
  cases k with
  | zero  => omega
  | succ m => simp [dr]; omega

-- ================================================================
-- THE DECADE TABLE — DR of decades = DR of decade-count
-- DR(10)=1  DR(20)=2  DR(30)=3  DR(40)=4  DR(50)=5
-- DR(60)=6  DR(70)=7  DR(80)=8  DR(90)=9  DR(100)=1
-- Zero is "in place" and transparent in every case
-- ================================================================

#eval (dr 10, dr 1)   -- → (1, 1)  the zero in 10 is transparent
#eval (dr 20, dr 2)   -- → (2, 2)
#eval (dr 30, dr 3)   -- → (3, 3)
#eval (dr 40, dr 4)   -- → (4, 4)
#eval (dr 50, dr 5)   -- → (5, 5)
#eval (dr 60, dr 6)   -- → (6, 6)
#eval (dr 70, dr 7)   -- → (7, 7)
#eval (dr 80, dr 8)   -- → (8, 8)
#eval (dr 90, dr 9)   -- → (9, 9)
#eval (dr 100, dr 1)  -- → (1, 1)  two zeros, still transparent

-- ================================================================
-- THEOREM 5: THE ZERO COROLLARY — DECADE CHAIN
-- DR(10^n · k) = DR(k) for all n, k > 0
-- Any number of zeros appended leaves DR unchanged
-- ================================================================

theorem dr_decade_chain (k : ℕ) (hk : 0 < k) :
    ∀ n : ℕ, dr (10 ^ n * k) = dr k := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, show 10 ^ n * 10 * k = 10 * (10 ^ n * k) from by ring]
    have hpos : 0 < 10 ^ n * k := by positivity
    rw [dr_decade_transparent _ hpos, ih]

-- ================================================================
-- THEOREM 6: THE 10-DIGIT BOUNDARY
-- {0, 1, 2, ..., 9} has 10 elements — the decade count includes zero
-- {1, 2, ..., 9}   has  9 elements — the DR codomain excludes zero
-- Zero is the missing element that bridges decade count to DR range
-- ================================================================

-- The decade 0..9 has 10 elements (Fin 10 cardinality = 10)
#eval Finset.card (Finset.range 10)   -- → 10

-- The DR codomain {1..9} has 9 elements (Fin 9 cardinality = 9)
#eval Finset.card (Finset.range 9)    -- → 9

-- Zero is the unique boundary: it is IN the decade count but NOT in DR's range
-- (DR(0)=0 is the only DR value that equals 0 — the unique null point, Theorem 2)

end DSNE

/-
  ZERO — STRUCTURAL SUMMARY

  Role 1: Absolute ground
    n = 0, DR(0) = 0
    Unique pre-DR value: not in {1..9}
    The boundary below Seed(1)

  Role 2: Positional anchor ("in place")
    Appears as the units digit in 10, 20, 30, 40 ... 100, 200 ...
    Transparent to DR in every case: DR(10k) = DR(k)
    Reason: 10 ≡ 1 (mod 9) → appending zero is multiplying by 1 in DR

  The 10-digit decade: 0 1 2 3 4 5 6 7 8 9
  10 elements, not 9. Zero completes the set.
  The 9-element DR range {1..9} is the decade minus its anchor.

  Zero is not part of the DR cycle — it precedes it and anchors it.
  Every decade begins by passing through zero before reaching Seed(1) again.

  Add.1070 · Arc 71 · Position 6 · RK-signed (DR = 8)
  CYR Technologies · Wolf13 · 2026-12-03
-/
