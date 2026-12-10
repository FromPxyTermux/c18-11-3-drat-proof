import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

/-!
# Soundness of Class-Wise Double-Lex Symmetry Breaking (Step 4)

For any fixed top-half configuration `top : Fin 17 → ℕ` (the 17 column masks of blocks `B₀..B₄`),
the bottom `4 × 17` incidence matrix `Y : Fin 4 → Fin 17 → Bool` (blocks `B₅..B₈` on `V \ {p₀}`)
is invariant under the symmetry group

  `G_top = S_4 × { π ∈ S_17 | ∀ c, top (π c) = top c }`

which permutes the 4 bottom rows arbitrarily and permutes columns within identical top-column
classes.

We prove **`exists_doubleLex_rep`**: every `G_top`-orbit of `Y` contains a representative `Y'`
(obtained by maximizing the 68-bit row-major integer `Φ(Y')`) that simultaneously satisfies:
1. **Row-lex**: `rowVal Y' 0 ≥ rowVal Y' 1 ≥ rowVal Y' 2 ≥ rowVal Y' 3`,
2. **Class-wise col-lex**: whenever `top c = top (c + 1)`, `colVal Y' c ≥ colVal Y' (c + 1)`.

No `sorry`, no `native_decide`, no extra axioms.
-/

namespace CoveringDesign.DoubleLex

open Finset

/-- 17-bit integer value of row `r` (column 0 is MSB, column 16 is LSB). -/
def rowVal (Y : Fin 4 → Fin 17 → Bool) (r : Fin 4) : ℕ :=
  ∑ c : Fin 17, if Y r c then 2 ^ (16 - c.val) else 0

/-- 4-bit integer value of column `c` (row 0 is MSB, row 3 is LSB). -/
def colVal (Y : Fin 4 → Fin 17 → Bool) (c : Fin 17) : ℕ :=
  ∑ r : Fin 4, if Y r c then 2 ^ (3 - r.val) else 0

/-- 68-bit row-major integer `Φ(Y)` (row 0 in top 17 bits, row 3 in bottom 17 bits). -/
def score (Y : Fin 4 → Fin 17 → Bool) : ℕ :=
  ∑ r : Fin 4, rowVal Y r * 2 ^ (17 * (3 - r.val))

/-- Action of `(ρ, π) ∈ S_4 × S_17` on a `4 × 17` Boolean matrix. -/
def act (ρ : Equiv.Perm (Fin 4)) (π : Equiv.Perm (Fin 17))
    (Y : Fin 4 → Fin 17 → Bool) : Fin 4 → Fin 17 → Bool :=
  fun r c => Y (ρ r) (π c)

/-- Weight-transfer helper for a 4-bit column comparison: base-2 `<` implies base-`2^17` `<`. -/
private theorem bool4_lex_lt (a0 a1 a2 a3 b0 b1 b2 b3 : Bool) :
    (a0.toNat * 8 + a1.toNat * 4 + a2.toNat * 2 + a3.toNat <
     b0.toNat * 8 + b1.toNat * 4 + b2.toNat * 2 + b3.toNat) →
    (a0.toNat * 2 ^ 51 + a1.toNat * 2 ^ 34 + a2.toNat * 2 ^ 17 + a3.toNat <
     b0.toNat * 2 ^ 51 + b1.toNat * 2 ^ 34 + b2.toNat * 2 ^ 17 + b3.toNat) := by
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;>
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem colVal_expand (Y : Fin 4 → Fin 17 → Bool) (c : Fin 17) :
    colVal Y c =
      (Y 0 c).toNat * 8 + (Y 1 c).toNat * 4 + (Y 2 c).toNat * 2 + (Y 3 c).toNat := by
  simp only [colVal, Fin.sum_univ_four]
  cases Y 0 c <;> cases Y 1 c <;> cases Y 2 c <;> cases Y 3 c <;> decide

/-- Swapping two adjacent rows `r.castSucc` and `r.succ` when `rowVal` is strictly increasing
strictly increases `score`. -/
private theorem score_swap_rows_lt (Y : Fin 4 → Fin 17 → Bool) (r : Fin 3)
    (hlt : rowVal Y r.castSucc < rowVal Y r.succ) :
    score Y < score (act (Equiv.swap r.castSucc r.succ) 1 Y) := by
  have hr : ∀ i : Fin 4, rowVal (act (Equiv.swap r.castSucc r.succ) 1 Y) i =
      rowVal Y (Equiv.swap r.castSucc r.succ i) := fun _ => rfl
  simp only [score, Fin.sum_univ_four, hr]
  have hstep : ∀ a b w₁ w₂ : ℕ, a < b → w₂ < w₁ → a * w₁ + b * w₂ < b * w₁ + a * w₂ := by
    intro a b w₁ w₂ hab hw
    have h1 : 0 < (b - a) * (w₁ - w₂) := Nat.mul_pos (Nat.sub_pos_of_lt hab) (Nat.sub_pos_of_lt hw)
    have h2 : a * w₁ + b * w₂ + (b - a) * (w₁ - w₂) = b * w₁ + a * w₂ := by
      have ha : a + (b - a) = b := Nat.add_sub_of_le (Nat.le_of_lt hab)
      have hw' : w₂ + (w₁ - w₂) = w₁ := Nat.add_sub_of_le (Nat.le_of_lt hw)
      calc a * w₁ + b * w₂ + (b - a) * (w₁ - w₂)
          = a * (w₂ + (w₁ - w₂)) + (a + (b - a)) * w₂ + (b - a) * (w₁ - w₂) := by rw [hw', ha]
        _ = (a + (b - a)) * (w₂ + (w₁ - w₂)) + a * w₂ := by
            simp only [Nat.mul_add, Nat.add_mul]; omega
        _ = b * w₁ + a * w₂ := by rw [ha, hw']
    omega
  fin_cases r
  · -- swap 0 and 1
    have hc : (⟨0, by omega⟩ : Fin 3).castSucc = (0 : Fin 4) := rfl
    have hs : (⟨0, by omega⟩ : Fin 3).succ = (1 : Fin 4) := rfl
    rw [hc, hs] at hlt ⊢
    have h0 : Equiv.swap (0 : Fin 4) 1 0 = 1 := by decide
    have h1 : Equiv.swap (0 : Fin 4) 1 1 = 0 := by decide
    have h2 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
    have h3 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
    rw [h0, h1, h2, h3]
    have e0 : 2 ^ (17 * (3 - (0 : Fin 4).val)) = 2 ^ 51 := rfl
    have e1 : 2 ^ (17 * (3 - (1 : Fin 4).val)) = 2 ^ 34 := rfl
    rw [e0, e1]
    have hs' := hstep _ _ (2 ^ 51) (2 ^ 34) hlt (by decide)
    generalize (2 ^ 51 : ℕ) = w0 at hs' ⊢
    generalize (2 ^ 34 : ℕ) = w1 at hs' ⊢
    generalize (2 ^ (17 * (3 - (2 : Fin 4).val)) : ℕ) = w2
    generalize (2 ^ (17 * (3 - (3 : Fin 4).val)) : ℕ) = w3
    omega
  · -- swap 1 and 2
    have hc : (⟨1, by omega⟩ : Fin 3).castSucc = (1 : Fin 4) := rfl
    have hs : (⟨1, by omega⟩ : Fin 3).succ = (2 : Fin 4) := rfl
    rw [hc, hs] at hlt ⊢
    have h0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
    have h1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide
    have h2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := by decide
    have h3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
    rw [h0, h1, h2, h3]
    have e1 : 2 ^ (17 * (3 - (1 : Fin 4).val)) = 2 ^ 34 := rfl
    have e2 : 2 ^ (17 * (3 - (2 : Fin 4).val)) = 2 ^ 17 := rfl
    rw [e1, e2]
    have hs' := hstep _ _ (2 ^ 34) (2 ^ 17) hlt (by decide)
    generalize (2 ^ (17 * (3 - (0 : Fin 4).val)) : ℕ) = w0
    generalize (2 ^ 34 : ℕ) = w1 at hs' ⊢
    generalize (2 ^ 17 : ℕ) = w2 at hs' ⊢
    generalize (2 ^ (17 * (3 - (3 : Fin 4).val)) : ℕ) = w3
    omega
  · -- swap 2 and 3
    have hc : (⟨2, by omega⟩ : Fin 3).castSucc = (2 : Fin 4) := rfl
    have hs : (⟨2, by omega⟩ : Fin 3).succ = (3 : Fin 4) := rfl
    rw [hc, hs] at hlt ⊢
    have h0 : Equiv.swap (2 : Fin 4) 3 0 = 0 := by decide
    have h1 : Equiv.swap (2 : Fin 4) 3 1 = 1 := by decide
    have h2 : Equiv.swap (2 : Fin 4) 3 2 = 3 := by decide
    have h3 : Equiv.swap (2 : Fin 4) 3 3 = 2 := by decide
    rw [h0, h1, h2, h3]
    have e2 : 2 ^ (17 * (3 - (2 : Fin 4).val)) = 2 ^ 17 := rfl
    have e3 : 2 ^ (17 * (3 - (3 : Fin 4).val)) = 1 := rfl
    rw [e2, e3]
    have hs' := hstep _ _ (2 ^ 17) 1 hlt (by decide)
    generalize (2 ^ (17 * (3 - (0 : Fin 4).val)) : ℕ) = w0
    generalize (2 ^ (17 * (3 - (1 : Fin 4).val)) : ℕ) = w1
    generalize (2 ^ 17 : ℕ) = w2 at hs' ⊢
    omega

/-- Uniform identity for how `rowVal` changes when swapping adjacent columns `c.castSucc`
and `c.succ`. -/
private theorem rowVal_swap_cols (Y : Fin 4 → Fin 17 → Bool) (c : Fin 16) (r : Fin 4) :
    rowVal (act 1 (Equiv.swap c.castSucc c.succ) Y) r +
      (Y r c.castSucc).toNat * 2 ^ (15 - c.val) =
    rowVal Y r + (Y r c.succ).toNat * 2 ^ (15 - c.val) := by
  let σ : Equiv.Perm (Fin 17) := Equiv.swap c.castSucc c.succ
  let f : Fin 17 → ℕ := fun j => if Y r j then 2 ^ (16 - j.val) else 0
  let g : Fin 17 → ℕ := fun j => if Y r (σ j) then 2 ^ (16 - j.val) else 0
  change (∑ j : Fin 17, g j) + (Y r c.castSucc).toNat * 2 ^ (15 - c.val) =
    (∑ j : Fin 17, f j) + (Y r c.succ).toNat * 2 ^ (15 - c.val)
  have hne : c.castSucc ≠ c.succ := by
    intro h; have := congrArg Fin.val h; simp at this
  have hrest : ∀ j ∈ (univ.erase c.castSucc).erase c.succ, g j = f j := by
    intro j hj
    simp only [mem_erase, mem_univ, and_true] at hj
    simp only [g, f, σ, Equiv.swap_apply_of_ne_of_ne hj.2 hj.1]
  have hsum_eq : ∑ j ∈ (univ.erase c.castSucc).erase c.succ, g j =
      ∑ j ∈ (univ.erase c.castSucc).erase c.succ, f j :=
    Finset.sum_congr rfl hrest
  have hg_split : ∑ j : Fin 17, g j =
      g c.castSucc + g c.succ + ∑ j ∈ (univ.erase c.castSucc).erase c.succ, g j := by
    rw [← Finset.add_sum_erase _ _ (mem_univ c.castSucc)]
    rw [← Finset.add_sum_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ c.succ⟩)]
    omega
  have hf_split : ∑ j : Fin 17, f j =
      f c.castSucc + f c.succ + ∑ j ∈ (univ.erase c.castSucc).erase c.succ, f j := by
    rw [← Finset.add_sum_erase _ _ (mem_univ c.castSucc)]
    rw [← Finset.add_sum_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ c.succ⟩)]
    omega
  rw [hg_split, hf_split, hsum_eq]
  have hpow : 2 ^ (16 - c.castSucc.val) = 2 * 2 ^ (15 - c.val) := by
    have : 16 - c.castSucc.val = (15 - c.val) + 1 := by simp; omega
    rw [this, pow_succ, mul_comm]
  have hpow' : 2 ^ (16 - c.succ.val) = 2 ^ (15 - c.val) := by
    have : 16 - c.succ.val = 15 - c.val := by simp
    rw [this]
  simp only [g, f, σ, Equiv.swap_apply_left, Equiv.swap_apply_right, hpow, hpow']
  cases Y r c.castSucc <;> cases Y r c.succ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Bool.toNat_true,
      zero_mul, one_mul, add_zero, zero_add] <;> omega

/-- Swapping two adjacent columns `c.castSucc` and `c.succ` when `colVal` is strictly increasing
strictly increases `score`. -/
private theorem score_swap_cols_lt (Y : Fin 4 → Fin 17 → Bool) (c : Fin 16)
    (hlt : colVal Y c.castSucc < colVal Y c.succ) :
    score Y < score (act 1 (Equiv.swap c.castSucc c.succ) Y) := by
  let Y' := act 1 (Equiv.swap c.castSucc c.succ) Y
  have h0 := rowVal_swap_cols Y c 0
  have h1 := rowVal_swap_cols Y c 1
  have h2 := rowVal_swap_cols Y c 2
  have h3 := rowVal_swap_cols Y c 3
  rw [colVal_expand, colVal_expand] at hlt
  have hlex := bool4_lex_lt (Y 0 c.castSucc) (Y 1 c.castSucc) (Y 2 c.castSucc) (Y 3 c.castSucc)
    (Y 0 c.succ) (Y 1 c.succ) (Y 2 c.succ) (Y 3 c.succ) hlt
  have hpos : 0 < 2 ^ (15 - c.val) := Nat.two_pow_pos _
  have hmul := Nat.mul_lt_mul_of_pos_right hlex hpos
  simp only [score, Fin.sum_univ_four]
  have e0 : 17 * (3 - (0 : Fin 4).val) = 51 := rfl
  have e1 : 17 * (3 - (1 : Fin 4).val) = 34 := rfl
  have e2 : 17 * (3 - (2 : Fin 4).val) = 17 := rfl
  have e3 : 17 * (3 - (3 : Fin 4).val) = 0  := rfl
  rw [e0, e1, e2, e3]
  have m0 := congrArg (· * 2 ^ 51) h0
  have m1 := congrArg (· * 2 ^ 34) h1
  have m2 := congrArg (· * 2 ^ 17) h2
  have m3 := congrArg (· * 2 ^ 0)  h3
  have heq :
      (rowVal Y' 0 * 2 ^ 51 + rowVal Y' 1 * 2 ^ 34 + rowVal Y' 2 * 2 ^ 17 + rowVal Y' 3 * 2 ^ 0) +
      ((Y 0 c.castSucc).toNat * 2 ^ 51 + (Y 1 c.castSucc).toNat * 2 ^ 34 +
       (Y 2 c.castSucc).toNat * 2 ^ 17 + (Y 3 c.castSucc).toNat) * 2 ^ (15 - c.val) =
      (rowVal Y 0 * 2 ^ 51 + rowVal Y 1 * 2 ^ 34 + rowVal Y 2 * 2 ^ 17 + rowVal Y 3 * 2 ^ 0) +
      ((Y 0 c.succ).toNat * 2 ^ 51 + (Y 1 c.succ).toNat * 2 ^ 34 +
       (Y 2 c.succ).toNat * 2 ^ 17 + (Y 3 c.succ).toNat) * 2 ^ (15 - c.val) := by
    simp only [Nat.add_mul, pow_zero, mul_one] at m0 m1 m2 m3 ⊢
    have c51 : ∀ x, x * 2 ^ (15 - c.val) * 2 ^ 51 = x * 2 ^ 51 * 2 ^ (15 - c.val) :=
      fun x => Nat.mul_right_comm x _ _
    have c34 : ∀ x, x * 2 ^ (15 - c.val) * 2 ^ 34 = x * 2 ^ 34 * 2 ^ (15 - c.val) :=
      fun x => Nat.mul_right_comm x _ _
    have c17 : ∀ x, x * 2 ^ (15 - c.val) * 2 ^ 17 = x * 2 ^ 17 * 2 ^ (15 - c.val) :=
      fun x => Nat.mul_right_comm x _ _
    rw [c51, c51] at m0; rw [c34, c34] at m1; rw [c17, c17] at m2
    have h4 : ∀ a0 a1 a2 a3 b0 b1 b2 b3 p0 p1 p2 p3 q0 q1 q2 q3 : ℕ,
        a0 + p0 = b0 + q0 → a1 + p1 = b1 + q1 → a2 + p2 = b2 + q2 → a3 + p3 = b3 + q3 →
        (a0 + a1 + a2 + a3) + (p0 + p1 + p2 + p3) =
        (b0 + b1 + b2 + b3) + (q0 + q1 + q2 + q3) := by omega
    exact h4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m0 m1 m2 m3
  have hlt2 := Nat.add_lt_add_left hmul
    (rowVal Y 0 * 2 ^ 51 + rowVal Y 1 * 2 ^ 34 + rowVal Y 2 * 2 ^ 17 + rowVal Y 3 * 2 ^ 0)
  rw [← heq] at hlt2
  exact Nat.lt_of_add_lt_add_right hlt2

/-- **Main Theorem (Class-Wise Double-Lex Soundness)**:
For any bottom `4 × 17` matrix `Y` and any top-column classification `top : Fin 17 → ℕ`,
there exist a row permutation `ρ ∈ S_4` and a top-preserving column permutation `π ∈ S_17`
such that `Y' = act ρ π Y` satisfies both row-lex and class-wise column-lex ordering. -/
theorem exists_doubleLex_rep (top : Fin 17 → ℕ) (Y : Fin 4 → Fin 17 → Bool) :
    ∃ (ρ : Equiv.Perm (Fin 4)) (π : Equiv.Perm (Fin 17)),
      (∀ c, top (π c) = top c) ∧
      (∀ r : Fin 3, rowVal (act ρ π Y) r.succ ≤ rowVal (act ρ π Y) r.castSucc) ∧
      (∀ c : Fin 16, top c.castSucc = top c.succ →
        colVal (act ρ π Y) c.succ ≤ colVal (act ρ π Y) c.castSucc) := by
  classical
  let G := Equiv.Perm (Fin 4) × { π : Equiv.Perm (Fin 17) // ∀ c, top (π c) = top c }
  have hne : (univ : Finset G).Nonempty := ⟨(1, ⟨1, fun _ => rfl⟩), mem_univ _⟩
  obtain ⟨⟨ρ₀, ⟨π₀, hπ₀⟩⟩, _, hmax⟩ :=
    Finset.exists_max_image (univ : Finset G) (fun g => score (act g.1 g.2.1 Y)) hne
  refine ⟨ρ₀, π₀, hπ₀, ?_, ?_⟩
  · intro r
    by_contra hlt
    have hlt' : rowVal (act ρ₀ π₀ Y) r.castSucc < rowVal (act ρ₀ π₀ Y) r.succ := by omega
    have hinc := score_swap_rows_lt (act ρ₀ π₀ Y) r hlt'
    let g' : G := ((Equiv.swap r.castSucc r.succ).trans ρ₀, ⟨π₀, hπ₀⟩)
    have hact : act (Equiv.swap r.castSucc r.succ) 1 (act ρ₀ π₀ Y) = act g'.1 g'.2.1 Y := rfl
    rw [hact] at hinc
    have hle := hmax g' (mem_univ g')
    dsimp only at hle
    omega
  · intro c htop
    by_contra hlt
    have hlt' : colVal (act ρ₀ π₀ Y) c.castSucc < colVal (act ρ₀ π₀ Y) c.succ := by omega
    have hinc := score_swap_cols_lt (act ρ₀ π₀ Y) c hlt'
    let σ : Equiv.Perm (Fin 17) := Equiv.swap c.castSucc c.succ
    have hσ : ∀ x, top (σ x) = top x := by
      intro x
      by_cases hx1 : x = c.castSucc
      · subst hx1; simp [σ, htop]
      · by_cases hx2 : x = c.succ
        · subst hx2; simp [σ, htop]
        · simp [σ, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
    let π' : Equiv.Perm (Fin 17) := σ.trans π₀
    have hπ' : ∀ x, top (π' x) = top x := fun x => by
      show top (π₀ (σ x)) = top x
      rw [hπ₀, hσ]
    let g' : G := (ρ₀, ⟨π', hπ'⟩)
    have hact : act 1 σ (act ρ₀ π₀ Y) = act g'.1 g'.2.1 Y := rfl
    rw [hact] at hinc
    have hle := hmax g' (mem_univ g')
    dsimp only at hle
    omega

#print axioms exists_doubleLex_rep

end CoveringDesign.DoubleLex
