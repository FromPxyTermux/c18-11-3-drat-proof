import CoveringCommon
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Unified Link Classification for Covering Designs

Proves that for every `r ≥ 6` and `m ≥ 1`, any `((2r - 6)m, (2r - 8)m, r - 3)`-covering
with `r` blocks in which every point has degree `≥ r - 2` has a unique structure:
`r - 6` singleton-miss classes of size `2m` and two disjoint triangles (`K₃ ⊔ K₃`) of
edge multiplicity `m` (six pair-miss classes of size `m`).

Special cases:
* `r = 6`: unique `(6m, 4m, 3, 6)` link `K₃ ⊔ K₃ × m` (covers `C(31, 21, 4)` at `m = 5`).
* `r = 7`: unique `(8m, 6m, 4, 7)` link `2m ⊔ K₃ ⊔ K₃ × m` (covers `C(33, 25, 5)` at `m = 4`).
* `r = 8`: unique `(10m, 8m, 5, 8)` link `2m ⊔ 2m ⊔ K₃ ⊔ K₃ × m` (covers `C(21, 17, 6)` at `m = 2`).

Zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, strictly standard Lean axioms.
-/

namespace CoveringDesign.Families

open Finset CoveringDesign

set_option maxHeartbeats 800000 in
/-- Weighted Tutte–Berge-free uniqueness lemma: a symmetric loopless weighted graph on `n ≥ 6`
vertices with `s x + ∑ y, w x y = 2 * m`, `∑ x, s x ≤ (n - 6) * (2 * m)`, and no 3-matching of
positive-weight edges must consist of `n - 6` isolated vertices with `s = 2 * m` and two disjoint
triangles with `s = 0` and every edge weight equal to `m`. -/
theorem weighted_no_three_matching_unique {n m : ℕ} (hn : 6 ≤ n) (hm : 1 ≤ m)
    (s : Fin n → ℕ) (w : Fin n → Fin n → ℕ)
    (hsym : ∀ x y, w x y = w y x)
    (hdiag : ∀ x, w x x = 0)
    (hdeg : ∀ x, s x + ∑ y : Fin n, w x y = 2 * m)
    (hsum_s : ∑ x : Fin n, s x ≤ (n - 6) * (2 * m))
    (hnom : ∀ a b c d e f : Fin n,
      a ≠ b → a ≠ c → a ≠ d → a ≠ e → a ≠ f →
      b ≠ c → b ≠ d → b ≠ e → b ≠ f →
      c ≠ d → c ≠ e → c ≠ f →
      d ≠ e → d ≠ f → e ≠ f →
      0 < w a b → 0 < w c d → 0 < w e f → False) :
    ∃ (t u : Fin 3 → Fin n),
      Function.Injective t ∧ Function.Injective u ∧
      (∀ i j, t i ≠ u j) ∧
      (∀ i, s (t i) = 0 ∧ s (u i) = 0) ∧
      (∀ i j, i ≠ j → w (t i) (t j) = m ∧ w (u i) (u j) = m) ∧
      (∀ i j, w (t i) (u j) = 0) ∧
      (∀ x : Fin n, (∀ i, x ≠ t i) → (∀ i, x ≠ u i) →
        s x = 2 * m ∧ ∀ y, w x y = 0) := by
  classical
  have w_ne : ∀ {x y : Fin n}, 0 < w x y → x ≠ y := by
    intro x y h heq; subst heq; rw [hdiag] at h; omega
  have w_sym_pos : ∀ {x y : Fin n}, 0 < w x y → 0 < w y x := by
    intro x y h; rwa [hsym]
  have hnom' : ∀ (a b c d e f : Fin n), 0 < w a b → 0 < w c d → 0 < w e f →
      (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧
       b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧
       c ≠ d ∧ c ≠ e ∧ c ≠ f ∧
       d ≠ e ∧ d ≠ f ∧ e ≠ f) → False :=
    fun a b c d e f h1 h2 h3 ⟨h01,h02,h03,h04,h05,h12,h13,h14,h15,h23,h24,h25,h34,h35,h45⟩ =>
      hnom a b c d e f h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 h1 h2 h3
  have hw_deg_le : ∀ x : Fin n, ∑ y : Fin n, w x y ≤ 2 * m := by
    intro x; have := hdeg x; omega
  have htot : (∑ x : Fin n, s x) + (∑ x : Fin n, ∑ y : Fin n, w x y) = n * (2 * m) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ x : Fin n, (s x + ∑ y : Fin n, w x y)
        = ∑ _x : Fin n, (2 * m) := Finset.sum_congr rfl fun x _ => hdeg x
      _ = n * (2 * m) := by simp
  have hsplit_n : n * (2 * m) = (n - 6) * (2 * m) + 12 * m := by
    have h1 : (n - 6 + 6) * (2 * m) = n * (2 * m) := by congr 1; omega
    rw [← h1, Nat.add_mul]
    ring
  have hE2 : 12 * m ≤ ∑ x : Fin n, ∑ y : Fin n, w x y := by omega
  -- Helper 1: no 2-vertex cover
  have no_vc2 : ∀ u₁ u₂ : Fin n,
      (∀ x y : Fin n, 0 < w x y → x = u₁ ∨ x = u₂ ∨ y = u₁ ∨ y = u₂) → False := by
    intro u₁ u₂ hvc
    have hpt : ∀ x y : Fin n, w x y ≤
        (if x = u₁ then w u₁ y else 0) + (if x = u₂ then w u₂ y else 0) +
        (if y = u₁ then w u₁ x else 0) + (if y = u₂ then w u₂ x else 0) := by
      intro x y
      by_cases hp : 0 < w x y
      · rcases hvc x y hp with rfl | rfl | rfl | rfl
        · simp only [↓reduceIte]; omega
        · simp only [↓reduceIte]; omega
        · simp only [↓reduceIte, hsym x y]; omega
        · simp only [↓reduceIte, hsym x y]; omega
      · omega
    have hle : ∑ x : Fin n, ∑ y : Fin n, w x y ≤
        (∑ y : Fin n, w u₁ y) + (∑ y : Fin n, w u₂ y) +
        (∑ x : Fin n, w u₁ x) + (∑ x : Fin n, w u₂ x) := by
      calc ∑ x : Fin n, ∑ y : Fin n, w x y
          ≤ ∑ x : Fin n, ∑ y : Fin n,
              ((if x = u₁ then w u₁ y else 0) + (if x = u₂ then w u₂ y else 0) +
               (if y = u₁ then w u₁ x else 0) + (if y = u₂ then w u₂ x else 0)) :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y
        _ = (∑ x : Fin n, ∑ y : Fin n, if x = u₁ then w u₁ y else 0) +
            (∑ x : Fin n, ∑ y : Fin n, if x = u₂ then w u₂ y else 0) +
            (∑ x : Fin n, ∑ y : Fin n, if y = u₁ then w u₁ x else 0) +
            (∑ x : Fin n, ∑ y : Fin n, if y = u₂ then w u₂ x else 0) := by
            simp only [Finset.sum_add_distrib]
        _ = (∑ y : Fin n, w u₁ y) + (∑ y : Fin n, w u₂ y) +
            (∑ x : Fin n, w u₁ x) + (∑ x : Fin n, w u₂ x) := by
            have h1 : ∀ u : Fin n,
                (∑ x : Fin n, ∑ y : Fin n, if x = u then w u y else 0) = ∑ y : Fin n, w u y := by
              intro u
              rw [Finset.sum_eq_single u (fun x _ hne => by simp [hne]) (by simp)]
              simp
            have h2 : ∀ u : Fin n,
                (∑ x : Fin n, ∑ y : Fin n, if y = u then w u x else 0) = ∑ x : Fin n, w u x := by
              intro u
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_eq_single u (fun y _ hne => by simp [hne]) (by simp)]
              simp
            rw [h1 u₁, h1 u₂, h2 u₁, h2 u₂]
    have d1 := hw_deg_le u₁
    have d2 := hw_deg_le u₂
    omega
  -- Helper 2: no isolated set of size ≥ n - 5
  have no_iso_set : ∀ I : Finset (Fin n), n - 5 ≤ I.card →
      (∀ x ∈ I, ∀ y : Fin n, w x y = 0) → False := by
    intro I hI hiso
    have hs_eq : ∑ x ∈ I, s x = I.card * (2 * m) := by
      have : ∀ x ∈ I, s x = 2 * m := by
        intro x hx
        have hz : ∑ y : Fin n, w x y = 0 := Finset.sum_eq_zero fun y _ => hiso x hx y
        have := hdeg x; omega
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
    have hle1 : I.card * (2 * m) ≤ (n - 6) * (2 * m) := by
      calc I.card * (2 * m) = ∑ x ∈ I, s x := hs_eq.symm
        _ ≤ ∑ x : Fin n, s x := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ ≤ (n - 6) * (2 * m) := hsum_s
    have hlt : (n - 6) * (2 * m) < I.card * (2 * m) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  -- Helper 3: no set I of size n - 4 whose only neighbors lie in {d} (d ∉ I)
  have no_star_leaves : ∀ (I : Finset (Fin n)) (d : Fin n),
      I.card = n - 4 → d ∉ I →
      (∀ x ∈ I, ∀ y : Fin n, 0 < w x y → y = d) → False := by
    intro I d hI _ hstar
    have hsum_w : ∑ x ∈ I, ∑ y : Fin n, w x y ≤ 2 * m := by
      have hinner : ∀ x ∈ I, ∑ y : Fin n, w x y = w d x := by
        intro x hx
        rw [Finset.sum_eq_single d (fun y _ hne => by
          by_contra hnz; exact hne (hstar x hx y (Nat.pos_of_ne_zero hnz))) (by simp)]
        exact hsym x d
      calc ∑ x ∈ I, ∑ y : Fin n, w x y
          = ∑ x ∈ I, w d x := Finset.sum_congr rfl hinner
        _ ≤ ∑ x : Fin n, w d x := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ ≤ 2 * m := hw_deg_le d
    have hsum_I : (∑ x ∈ I, s x) + (∑ x ∈ I, ∑ y : Fin n, w x y) = I.card * (2 * m) := by
      rw [← Finset.sum_add_distrib]
      calc ∑ x ∈ I, (s x + ∑ y : Fin n, w x y)
          = ∑ _x ∈ I, (2 * m) := Finset.sum_congr rfl fun x _ => hdeg x
        _ = I.card * (2 * m) := by simp
    have hle_s : ∑ x ∈ I, s x ≤ (n - 6) * (2 * m) :=
      (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans hsum_s
    have hsplit : I.card * (2 * m) = (n - 6) * (2 * m) + 4 * m := by
      rw [hI]
      have h1 : (n - 6 + 2) * (2 * m) = (n - 4) * (2 * m) := by congr 1; omega
      rw [← h1, Nat.add_mul]
      ring
    omega
  -- Step 1: find a maximal matching of size 2
  by_cases hE1 : ∃ a b : Fin n, 0 < w a b
  · obtain ⟨a, b, hab_e⟩ := hE1
    have hab : a ≠ b := w_ne hab_e
    by_cases hE2_m : ∃ c d : Fin n, c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ 0 < w c d
    · obtain ⟨c, d, hca, hcb, hda, hdb, hcd_e⟩ := hE2_m
      have hcd : c ≠ d := w_ne hcd_e
      let R : Finset (Fin n) := univ \ ({a, b, c, d} : Finset (Fin n))
      have hcard4 : ({a, b, c, d} : Finset (Fin n)).card = 4 := by
        simp [hab, hca.symm, hda.symm, hcb.symm, hdb.symm, hcd]
      have hR_card : R.card = n - 4 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          hcard4]
      have hmemR : ∀ x : Fin n, x ∈ R ↔ x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := by
        intro x
        simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or]
      have hR_ind : ∀ x ∈ R, ∀ y ∈ R, w x y = 0 := by
        intro x hx y hy
        by_contra hnz
        have hxy : 0 < w x y := Nat.pos_of_ne_zero hnz
        have hx' := (hmemR x).1 hx
        have hy' := (hmemR y).1 hy
        exact hnom' a b c d x y hab_e hcd_e hxy
          ⟨hab, hca.symm, hda.symm, hx'.1.symm, hy'.1.symm,
           hcb.symm, hdb.symm, hx'.2.1.symm, hy'.2.1.symm,
           hcd, hx'.2.2.1.symm, hy'.2.2.1.symm,
           hx'.2.2.2.symm, hy'.2.2.2.symm, w_ne hxy⟩
      -- Pair dichotomy for any ordering of the 2-matching
      have pair_dich : ∀ p q p' q' : Fin n,
          p ≠ q → p ≠ p' → p ≠ q' → q ≠ p' → q ≠ q' → p' ≠ q' →
          0 < w p q → 0 < w p' q' →
          (∀ r ∈ R, r ≠ p ∧ r ≠ q ∧ r ≠ p' ∧ r ≠ q') →
          (∀ r ∈ R, w p r = 0) ∨ (∀ r ∈ R, w q r = 0) ∨
          (∃ r₀ ∈ R, 0 < w p r₀ ∧ 0 < w q r₀ ∧ ∀ r ∈ R, r ≠ r₀ → w p r = 0 ∧ w q r = 0) := by
        intro p q p' q' hpq hpp' hpq' hqp' hqq' hp'q' _ h2 hR'
        by_cases hp : ∀ r ∈ R, w p r = 0
        · exact Or.inl hp
        · by_cases hq : ∀ r ∈ R, w q r = 0
          · exact Or.inr (Or.inl hq)
          · push Not at hp hq
            obtain ⟨r₁, hr₁R, hr₁p⟩ := hp
            obtain ⟨r₂, hr₂R, hr₂q⟩ := hq
            have hp1 : 0 < w p r₁ := Nat.pos_of_ne_zero hr₁p
            have hq2 : 0 < w q r₂ := Nat.pos_of_ne_zero hr₂q
            have hr_eq : ∀ r ∈ R, (0 < w p r → ∀ r' ∈ R, 0 < w q r' → r = r') := by
              intro r hr hpr r' hr' hqr'
              by_contra hne
              have hr1 := hR' r hr
              have hr2 := hR' r' hr'
              exact hnom' p r q r' p' q' hpr hqr' h2
                ⟨hr1.1.symm, hpq, hr2.1.symm, hpp', hpq',
                 hr1.2.1, hne, hr1.2.2.1, hr1.2.2.2,
                 hr2.2.1.symm, hqp', hqq',
                 hr2.2.2.1, hr2.2.2.2, hp'q'⟩
            have heq12 : r₁ = r₂ := hr_eq r₁ hr₁R hp1 r₂ hr₂R hq2
            subst heq12
            right; right
            refine ⟨r₁, hr₁R, hp1, hq2, fun r hrR hne => ⟨?_, ?_⟩⟩
            · by_contra hnz; exact hne (hr_eq r hrR (Nat.pos_of_ne_zero hnz) r₁ hr₁R hq2)
            · by_contra hnz; exact hne (hr_eq r₁ hr₁R hp1 r hrR (Nat.pos_of_ne_zero hnz)).symm
      -- Helper for Case A: one endpoint of each matching edge misses R
      have case_both_miss : ∀ u v w₀ t : Fin n,
          u ≠ v → u ≠ w₀ → u ≠ t → v ≠ w₀ → v ≠ t → w₀ ≠ t →
          0 < w u v → 0 < w w₀ t →
          (∀ z : Fin n, z ∈ R ↔ z ≠ u ∧ z ≠ v ∧ z ≠ w₀ ∧ z ≠ t) →
          (∀ r ∈ R, w u r = 0) → (∀ r ∈ R, w w₀ r = 0) → False := by
        intro u v w₀ t huv huw hut hvw hvt hwt _ _ hR' huR hwR
        have hdecomp : ∀ z : Fin n, z = u ∨ z = v ∨ z = w₀ ∨ z = t ∨ z ∈ R := by
          intro z; by_contra hc; push Not at hc
          exact hc.2.2.2.2 ((hR' z).2 ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩)
        by_cases huw_z : w u w₀ = 0
        · refine no_vc2 v t ?_
          intro x y hxy
          rcases hdecomp x with rfl | rfl | rfl | rfl | hxR
          · rcases hdecomp y with rfl | rfl | rfl | rfl | hyR
            · rw [hdiag] at hxy; omega
            · exact Or.inr (Or.inr (Or.inl rfl))
            · rw [huw_z] at hxy; omega
            · exact Or.inr (Or.inr (Or.inr rfl))
            · rw [huR y hyR] at hxy; omega
          · exact Or.inl rfl
          · rcases hdecomp y with rfl | rfl | rfl | rfl | hyR
            · rw [hsym, huw_z] at hxy; omega
            · exact Or.inr (Or.inr (Or.inl rfl))
            · rw [hdiag] at hxy; omega
            · exact Or.inr (Or.inr (Or.inr rfl))
            · rw [hwR y hyR] at hxy; omega
          · exact Or.inr (Or.inl rfl)
          · rcases hdecomp y with rfl | rfl | rfl | rfl | hyR
            · rw [hsym, huR x hxR] at hxy; omega
            · exact Or.inr (Or.inr (Or.inl rfl))
            · rw [hsym, hwR x hxR] at hxy; omega
            · exact Or.inr (Or.inr (Or.inr rfl))
            · rw [hR_ind x hxR y hyR] at hxy; omega
        · have huw_e : 0 < w u w₀ := Nat.pos_of_ne_zero huw_z
          by_cases hv : ∀ r ∈ R, w v r = 0
          · refine no_star_leaves R t hR_card (fun h => ((hR' t).1 h).2.2.2 rfl) ?_
            intro x hxR y hxy
            rcases hdecomp y with rfl | rfl | rfl | rfl | hyR
            · rw [hsym, huR x hxR] at hxy; omega
            · rw [hsym, hv x hxR] at hxy; omega
            · rw [hsym, hwR x hxR] at hxy; omega
            · rfl
            · rw [hR_ind x hxR y hyR] at hxy; omega
          · by_cases ht : ∀ r ∈ R, w t r = 0
            · refine no_star_leaves R v hR_card (fun h => ((hR' v).1 h).2.1 rfl) ?_
              intro x hxR y hxy
              rcases hdecomp y with rfl | rfl | rfl | rfl | hyR
              · rw [hsym, huR x hxR] at hxy; omega
              · rfl
              · rw [hsym, hwR x hxR] at hxy; omega
              · rw [hsym, ht x hxR] at hxy; omega
              · rw [hR_ind x hxR y hyR] at hxy; omega
            · push Not at hv ht
              obtain ⟨r₁, hr₁R, hr₁v⟩ := hv
              obtain ⟨r₂, hr₂R, hr₂t⟩ := ht
              have hno_diff : ∀ r ∈ R, 0 < w v r → ∀ r' ∈ R, 0 < w t r' → r = r' := by
                intro r hr hvr r' hr' htr'
                by_contra hne
                have hr1 := (hR' r).1 hr
                have hr2 := (hR' r').1 hr'
                exact hnom' u w₀ v r t r' huw_e hvr htr'
                  ⟨huw, huv, hr1.1.symm, hut, hr2.1.symm,
                   hvw.symm, hr1.2.2.1.symm, hwt, hr2.2.2.1.symm,
                   hr1.2.1.symm, hvt, hr2.2.1.symm,
                   hr1.2.2.2, hne, hr2.2.2.2.symm⟩
              have heq12 : r₁ = r₂ := hno_diff r₁ hr₁R (Nat.pos_of_ne_zero hr₁v) r₂ hr₂R (Nat.pos_of_ne_zero hr₂t)
              subst heq12
              refine no_iso_set (R.erase r₁) (by rw [Finset.card_erase_of_mem hr₁R, hR_card]; omega) ?_
              intro x hx y
              have hxne : x ≠ r₁ := (Finset.mem_erase.1 hx).1
              have hxR : x ∈ R := (Finset.mem_erase.1 hx).2
              rcases hdecomp y with rfl | rfl | rfl | rfl | hyR
              · rw [hsym]; exact huR x hxR
              · by_contra hnz
                exact hxne (hno_diff x hxR (Nat.pos_of_ne_zero (by rwa [hsym])) r₁ hr₁R (Nat.pos_of_ne_zero hr₂t))
              · rw [hsym]; exact hwR x hxR
              · by_contra hnz
                exact hxne (hno_diff r₁ hr₁R (Nat.pos_of_ne_zero hr₁v) x hxR (Nat.pos_of_ne_zero (by rwa [hsym]))).symm
              · exact hR_ind x hxR y hyR
      -- Helper for Case B: one triangle {u, v, r₀} and one vertex w₀ missing R
      have case_tri_miss : ∀ u v w₀ t r₀ : Fin n,
          u ≠ v → u ≠ w₀ → u ≠ t → v ≠ w₀ → v ≠ t → w₀ ≠ t →
          0 < w u v → 0 < w w₀ t →
          (∀ z : Fin n, z ∈ R ↔ z ≠ u ∧ z ≠ v ∧ z ≠ w₀ ∧ z ≠ t) →
          r₀ ∈ R → 0 < w u r₀ → 0 < w v r₀ →
          (∀ r ∈ R, r ≠ r₀ → w u r = 0 ∧ w v r = 0) →
          (∀ r ∈ R, w w₀ r = 0) → False := by
        intro u v w₀ t r₀ huv huw hut hvw hvt hwt _ _ hR' hr₀R hur₀ hvr₀ htriR hwR
        have hr₀ := (hR' r₀).1 hr₀R
        have hdecomp : ∀ z : Fin n, z = u ∨ z = v ∨ z = w₀ ∨ z = t ∨ z ∈ R := by
          intro z; by_contra hc; push Not at hc
          exact hc.2.2.2.2 ((hR' z).2 ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩)
        by_cases ht_rest : ∀ r ∈ R.erase r₀, w t r = 0
        · refine no_iso_set (R.erase r₀) (by rw [Finset.card_erase_of_mem hr₀R, hR_card]; omega) ?_
          intro x hx y
          have hxne : x ≠ r₀ := (Finset.mem_erase.1 hx).1
          have hxR : x ∈ R := (Finset.mem_erase.1 hx).2
          rcases hdecomp y with rfl | rfl | rfl | rfl | hyR
          · rw [hsym]; exact (htriR x hxR hxne).1
          · rw [hsym]; exact (htriR x hxR hxne).2
          · rw [hsym]; exact hwR x hxR
          · rw [hsym]; exact ht_rest x hx
          · exact hR_ind x hxR y hyR
        · push Not at ht_rest
          obtain ⟨r₁, hr₁e, hr₁t_nz⟩ := ht_rest
          have hr₁ne : r₁ ≠ r₀ := (Finset.mem_erase.1 hr₁e).1
          have hr₁R : r₁ ∈ R := (Finset.mem_erase.1 hr₁e).2
          have hr₁ := (hR' r₁).1 hr₁R
          have htr₁ : 0 < w t r₁ := Nat.pos_of_ne_zero hr₁t_nz
          have hwu : w w₀ u = 0 := by
            by_contra hnz
            exact hnom' w₀ u v r₀ t r₁ (Nat.pos_of_ne_zero hnz) hvr₀ htr₁
              ⟨huw.symm, hvw.symm, hr₀.2.2.1.symm, hwt, hr₁.2.2.1.symm,
               huv, hr₀.1.symm, hut, hr₁.1.symm,
               hr₀.2.1.symm, hvt, hr₁.2.1.symm,
               hr₀.2.2.2, hr₁ne.symm, hr₁.2.2.2.symm⟩
          have hwv : w w₀ v = 0 := by
            by_contra hnz
            exact hnom' w₀ v u r₀ t r₁ (Nat.pos_of_ne_zero hnz) hur₀ htr₁
              ⟨hvw.symm, huw.symm, hr₀.2.2.1.symm, hwt, hr₁.2.2.1.symm,
               huv.symm, hr₀.2.1.symm, hvt, hr₁.2.1.symm,
               hr₀.1.symm, hut, hr₁.1.symm,
               hr₀.2.2.2, hr₁ne.symm, hr₁.2.2.2.symm⟩
          have hw_not_Re : w₀ ∉ R.erase r₀ := fun h => ((hR' w₀).1 (Finset.mem_erase.1 h).2).2.2.1 rfl
          have ht_not_I : t ∉ insert w₀ (R.erase r₀) := by
            intro h
            rcases Finset.mem_insert.1 h with h1 | h2
            · exact hwt h1.symm
            · exact ((hR' t).1 (Finset.mem_erase.1 h2).2).2.2.2 rfl
          have hI_card : (insert w₀ (R.erase r₀)).card = n - 4 := by
            rw [Finset.card_insert_of_notMem hw_not_Re, Finset.card_erase_of_mem hr₀R, hR_card]
            omega
          refine no_star_leaves (insert w₀ (R.erase r₀)) t hI_card ht_not_I ?_
          intro x hx y hxy
          rcases Finset.mem_insert.1 hx with rfl | hx'
          · rcases hdecomp y with rfl | rfl | rfl | rfl | hyR
            · rw [hwu] at hxy; omega
            · rw [hwv] at hxy; omega
            · rw [hdiag] at hxy; omega
            · rfl
            · rw [hwR y hyR] at hxy; omega
          · have hxne : x ≠ r₀ := (Finset.mem_erase.1 hx').1
            have hxR : x ∈ R := (Finset.mem_erase.1 hx').2
            rcases hdecomp y with rfl | rfl | rfl | rfl | hyR
            · rw [hsym, (htriR x hxR hxne).1] at hxy; omega
            · rw [hsym, (htriR x hxR hxne).2] at hxy; omega
            · rw [hsym, hwR x hxR] at hxy; omega
            · rfl
            · rw [hR_ind x hxR y hyR] at hxy; omega
      have hRab := pair_dich a b c d hab hca.symm hda.symm hcb.symm hdb.symm hcd hab_e hcd_e
        (fun r hr => (hmemR r).1 hr)
      have hRcd := pair_dich c d a b hcd hca hcb hda hdb hab hcd_e hab_e
        (fun r hr => by have := (hmemR r).1 hr; exact ⟨this.2.2.1, this.2.2.2, this.1, this.2.1⟩)
      have hR_ab_iff : ∀ z, z ∈ R ↔ z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ d := hmemR
      have hR_ba_iff : ∀ z, z ∈ R ↔ z ≠ b ∧ z ≠ a ∧ z ≠ c ∧ z ≠ d := fun z =>
        (hmemR z).trans ⟨fun ⟨h1,h2,h3,h4⟩ => ⟨h2,h1,h3,h4⟩, fun ⟨h2,h1,h3,h4⟩ => ⟨h1,h2,h3,h4⟩⟩
      have hR_ab_dc : ∀ z, z ∈ R ↔ z ≠ a ∧ z ≠ b ∧ z ≠ d ∧ z ≠ c := fun z =>
        (hmemR z).trans ⟨fun ⟨h1,h2,h3,h4⟩ => ⟨h1,h2,h4,h3⟩, fun ⟨h1,h2,h4,h3⟩ => ⟨h1,h2,h3,h4⟩⟩
      have hR_ba_dc : ∀ z, z ∈ R ↔ z ≠ b ∧ z ≠ a ∧ z ≠ d ∧ z ≠ c := fun z =>
        (hmemR z).trans ⟨fun ⟨h1,h2,h3,h4⟩ => ⟨h2,h1,h4,h3⟩, fun ⟨h2,h1,h4,h3⟩ => ⟨h1,h2,h3,h4⟩⟩
      have hR_cd_ab : ∀ z, z ∈ R ↔ z ≠ c ∧ z ≠ d ∧ z ≠ a ∧ z ≠ b := fun z =>
        (hmemR z).trans ⟨fun ⟨h1,h2,h3,h4⟩ => ⟨h3,h4,h1,h2⟩, fun ⟨h3,h4,h1,h2⟩ => ⟨h1,h2,h3,h4⟩⟩
      have hR_cd_ba : ∀ z, z ∈ R ↔ z ≠ c ∧ z ≠ d ∧ z ≠ b ∧ z ≠ a := fun z =>
        (hmemR z).trans ⟨fun ⟨h1,h2,h3,h4⟩ => ⟨h3,h4,h2,h1⟩, fun ⟨h3,h4,h2,h1⟩ => ⟨h1,h2,h3,h4⟩⟩
      rcases hRab with haR | hbR | ⟨r₁, hr₁R, har₁, hbr₁, htri1⟩
      · rcases hRcd with hcR | hdR | ⟨r₂, hr₂R, hcr₂, hdr₂, htri2⟩
        · exact (case_both_miss a b c d hab hca.symm hda.symm hcb.symm hdb.symm hcd hab_e hcd_e hR_ab_iff haR hcR).elim
        · exact (case_both_miss a b d c hab hda.symm hca.symm hdb.symm hcb.symm hcd.symm hab_e (w_sym_pos hcd_e) hR_ab_dc haR hdR).elim
        · exact (case_tri_miss c d a b r₂ hcd hca hcb hda hdb hab hcd_e hab_e hR_cd_ab hr₂R hcr₂ hdr₂ htri2 haR).elim
      · rcases hRcd with hcR | hdR | ⟨r₂, hr₂R, hcr₂, hdr₂, htri2⟩
        · exact (case_both_miss b a c d hab.symm hcb.symm hdb.symm hca.symm hda.symm hcd (w_sym_pos hab_e) hcd_e hR_ba_iff hbR hcR).elim
        · exact (case_both_miss b a d c hab.symm hdb.symm hcb.symm hda.symm hca.symm hcd.symm (w_sym_pos hab_e) (w_sym_pos hcd_e) hR_ba_dc hbR hdR).elim
        · exact (case_tri_miss c d b a r₂ hcd hcb hca hdb hda hab.symm hcd_e (w_sym_pos hab_e) hR_cd_ba hr₂R hcr₂ hdr₂ htri2 hbR).elim
      · rcases hRcd with hcR | hdR | ⟨r₂, hr₂R, hcr₂, hdr₂, htri2⟩
        · exact (case_tri_miss a b c d r₁ hab hca.symm hda.symm hcb.symm hdb.symm hcd hab_e hcd_e hR_ab_iff hr₁R har₁ hbr₁ htri1 hcR).elim
        · exact (case_tri_miss a b d c r₁ hab hda.symm hca.symm hdb.symm hcb.symm hcd.symm hab_e (w_sym_pos hcd_e) hR_ab_dc hr₁R har₁ hbr₁ htri1 hdR).elim
        · -- Case C: two triangles {a, b, r₁} and {c, d, r₂}
          by_cases hr12 : r₁ = r₂
          · subst hr12
            exfalso
            refine no_iso_set (R.erase r₁) (by rw [Finset.card_erase_of_mem hr₁R, hR_card]; omega) ?_
            intro x hx y
            have hxne : x ≠ r₁ := (Finset.mem_erase.1 hx).1
            have hxR : x ∈ R := (Finset.mem_erase.1 hx).2
            by_cases hy : y ∈ R
            · exact hR_ind x hxR y hy
            · simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton, not_not] at hy
              rcases hy with rfl | rfl | rfl | rfl
              · rw [hsym]; exact (htri1 x hxR hxne).1
              · rw [hsym]; exact (htri1 x hxR hxne).2
              · rw [hsym]; exact (htri2 x hxR hxne).1
              · rw [hsym]; exact (htri2 x hxR hxne).2
          · -- Two disjoint triangles!
            have hr₁ := (hmemR r₁).1 hr₁R
            have hr₂ := (hmemR r₂).1 hr₂R
            let t : Fin 3 → Fin n := ![a, b, r₁]
            let u : Fin 3 → Fin n := ![c, d, r₂]
            have ht_inj : Function.Injective t := by
              intro i j hij
              fin_cases i <;> fin_cases j <;> dsimp [t] at hij ⊢
              · exact absurd hij hab
              · exact absurd hij hr₁.1.symm
              · exact absurd hij hab.symm
              · exact absurd hij hr₁.2.1.symm
              · exact absurd hij hr₁.1
              · exact absurd hij hr₁.2.1
            have hu_inj : Function.Injective u := by
              intro i j hij
              fin_cases i <;> fin_cases j <;> dsimp [u] at hij ⊢
              · exact absurd hij hcd
              · exact absurd hij hr₂.2.2.1.symm
              · exact absurd hij hcd.symm
              · exact absurd hij hr₂.2.2.2.symm
              · exact absurd hij hr₂.2.2.1
              · exact absurd hij hr₂.2.2.2
            have htu_ne : ∀ i j : Fin 3, t i ≠ u j := by
              intro i j
              fin_cases i <;> fin_cases j <;> dsimp [t, u]
              · exact hca.symm
              · exact hda.symm
              · exact hr₂.1.symm
              · exact hcb.symm
              · exact hdb.symm
              · exact hr₂.2.1.symm
              · exact hr₁.2.2.1
              · exact hr₁.2.2.2
              · exact hr12
            have htu_zero : ∀ i j : Fin 3, w (t i) (u j) = 0 := by
              intro i j
              fin_cases i <;> fin_cases j <;> dsimp [t, u]
              · by_contra hnz
                exact hnom' a c b r₁ d r₂ (Nat.pos_of_ne_zero hnz) hbr₁ hdr₂
                  ⟨hca.symm, hab, hr₁.1.symm, hda.symm, hr₂.1.symm,
                   hcb, hr₁.2.2.1.symm, hcd, hr₂.2.2.1.symm,
                   hr₁.2.1.symm, hdb.symm, hr₂.2.1.symm,
                   hr₁.2.2.2, hr12, hr₂.2.2.2.symm⟩
              · by_contra hnz
                exact hnom' a d b r₁ c r₂ (Nat.pos_of_ne_zero hnz) hbr₁ hcr₂
                  ⟨hda.symm, hab, hr₁.1.symm, hca.symm, hr₂.1.symm,
                   hdb, hr₁.2.2.2.symm, hcd.symm, hr₂.2.2.2.symm,
                   hr₁.2.1.symm, hcb.symm, hr₂.2.1.symm,
                   hr₁.2.2.1, hr12, hr₂.2.2.1.symm⟩
              · exact (htri1 r₂ hr₂R (Ne.symm hr12)).1
              · by_contra hnz
                exact hnom' b c a r₁ d r₂ (Nat.pos_of_ne_zero hnz) har₁ hdr₂
                  ⟨hcb.symm, hab.symm, hr₁.2.1.symm, hdb.symm, hr₂.2.1.symm,
                   hca, hr₁.2.2.1.symm, hcd, hr₂.2.2.1.symm,
                   hr₁.1.symm, hda.symm, hr₂.1.symm,
                   hr₁.2.2.2, hr12, hr₂.2.2.2.symm⟩
              · by_contra hnz
                exact hnom' b d a r₁ c r₂ (Nat.pos_of_ne_zero hnz) har₁ hcr₂
                  ⟨hdb.symm, hab.symm, hr₁.2.1.symm, hcb.symm, hr₂.2.1.symm,
                   hda, hr₁.2.2.2.symm, hcd.symm, hr₂.2.2.2.symm,
                   hr₁.1.symm, hca.symm, hr₂.1.symm,
                   hr₁.2.2.1, hr12, hr₂.2.2.1.symm⟩
              · exact (htri1 r₂ hr₂R (Ne.symm hr12)).2
              · rw [hsym]; exact (htri2 r₁ hr₁R hr12).1
              · rw [hsym]; exact (htri2 r₁ hr₁R hr12).2
              · exact hR_ind r₁ hr₁R r₂ hr₂R
            let U : Finset (Fin n) := {a, b, r₁, c, d, r₂}
            have hU_card : U.card = 6 := by
              simp [U, hab, hca.symm, hda.symm, hr₁.1.symm, hr₂.1.symm,
                hcb.symm, hdb.symm, hr₁.2.1.symm, hr₂.2.1.symm,
                hr₁.2.2.1, hr₁.2.2.2, hr12, hcd, hr₂.2.2.1.symm, hr₂.2.2.2.symm]
            let Out : Finset (Fin n) := univ \ U
            have hOut_card : Out.card = n - 6 := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin, hU_card]
            have hOut_iso : ∀ x ∈ Out, ∀ y : Fin n, w x y = 0 := by
              intro x hx y
              have hxU : x ∉ U := (Finset.mem_sdiff.1 hx).2
              simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or] at hxU
              have hxR : x ∈ R := (hmemR x).2 ⟨hxU.1, hxU.2.1, hxU.2.2.2.1, hxU.2.2.2.2.1⟩
              by_cases hy : y ∈ R
              · exact hR_ind x hxR y hy
              · simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, not_not] at hy
                rcases hy with rfl | rfl | rfl | rfl
                · rw [hsym]; exact (htri1 x hxR hxU.2.2.1).1
                · rw [hsym]; exact (htri1 x hxR hxU.2.2.1).2
                · rw [hsym]; exact (htri2 x hxR hxU.2.2.2.2.2).1
                · rw [hsym]; exact (htri2 x hxR hxU.2.2.2.2.2).2
            have hOut_s : ∀ x ∈ Out, s x = 2 * m := by
              intro x hx
              have hz : ∑ y : Fin n, w x y = 0 := Finset.sum_eq_zero fun y _ => hOut_iso x hx y
              have := hdeg x; omega
            have hsum_Out : ∑ x ∈ Out, s x = (n - 6) * (2 * m) := by
              rw [Finset.sum_congr rfl hOut_s, Finset.sum_const, smul_eq_mul, hOut_card]
            have hsum_U_eq : ∑ x ∈ U, s x + ∑ x ∈ Out, s x = ∑ x : Fin n, s x :=
              Finset.sum_union_inter (s₁ := U) (s₂ := Out) (f := s) |> fun h => by
                have hd : U ∩ Out = ∅ := by ext x; simp [Out]
                have hu : U ∪ Out = univ := by ext x; simp [Out]
                rw [hu, hd, Finset.sum_empty, add_zero] at h; exact h.symm
            have hsum_U_zero : ∑ x ∈ U, s x = 0 := by omega
            have hU_s_zero : ∀ x ∈ U, s x = 0 :=
              Finset.sum_eq_zero_iff.1 hsum_U_zero
            -- Triangle weight equations
            have htri_sum_t : ∀ i : Fin 3, ∑ y : Fin n, w (t i) y =
                w (t i) (t 0) + w (t i) (t 1) + w (t i) (t 2) := by
              intro i
              have hsub : ∑ y : Fin n, w (t i) y = ∑ y ∈ ({t 0, t 1, t 2} : Finset (Fin n)), w (t i) y := by
                symm
                refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
                by_cases hyU : y ∈ U
                · simp only [U, Finset.mem_insert, Finset.mem_singleton] at hyU
                  simp only [t, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                    Matrix.head_cons, Matrix.tail_cons, Finset.mem_insert, Finset.mem_singleton,
                    not_or] at hy
                  rcases hyU with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact absurd rfl hy.1
                  · exact absurd rfl hy.2.1
                  · exact absurd rfl hy.2.2
                  · exact htu_zero i 0
                  · exact htu_zero i 1
                  · exact htu_zero i 2
                · rw [hsym]; exact hOut_iso y (Finset.mem_sdiff.2 ⟨mem_univ _, hyU⟩) (t i)
              rw [hsub]
              have h01 : t 0 ≠ t 1 := fun h => by have := ht_inj h; omega
              have h02 : t 0 ≠ t 2 := fun h => by have := ht_inj h; omega
              have h12 : t 1 ≠ t 2 := fun h => by have := ht_inj h; omega
              simp [h01, h02, h12, add_assoc]
            have htri_sum_u : ∀ i : Fin 3, ∑ y : Fin n, w (u i) y =
                w (u i) (u 0) + w (u i) (u 1) + w (u i) (u 2) := by
              intro i
              have hsub : ∑ y : Fin n, w (u i) y = ∑ y ∈ ({u 0, u 1, u 2} : Finset (Fin n)), w (u i) y := by
                symm
                refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
                by_cases hyU : y ∈ U
                · simp only [U, Finset.mem_insert, Finset.mem_singleton] at hyU
                  simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                    Matrix.head_cons, Matrix.tail_cons, Finset.mem_insert, Finset.mem_singleton,
                    not_or] at hy
                  rcases hyU with rfl | rfl | rfl | rfl | rfl | rfl
                  · rw [hsym]; exact htu_zero 0 i
                  · rw [hsym]; exact htu_zero 1 i
                  · rw [hsym]; exact htu_zero 2 i
                  · exact absurd rfl hy.1
                  · exact absurd rfl hy.2.1
                  · exact absurd rfl hy.2.2
                · rw [hsym]; exact hOut_iso y (Finset.mem_sdiff.2 ⟨mem_univ _, hyU⟩) (u i)
              rw [hsub]
              have h01 : u 0 ≠ u 1 := fun h => by have := hu_inj h; omega
              have h02 : u 0 ≠ u 2 := fun h => by have := hu_inj h; omega
              have h12 : u 1 ≠ u 2 := fun h => by have := hu_inj h; omega
              simp [h01, h02, h12, add_assoc]
            have ht_in_U : ∀ i : Fin 3, t i ∈ U := by
              intro i; fin_cases i <;> simp [t, U]
            have hu_in_U : ∀ i : Fin 3, u i ∈ U := by
              intro i; fin_cases i <;> simp [u, U]
            have ht0 := hdeg (t 0); have ht1 := hdeg (t 1); have ht2 := hdeg (t 2)
            rw [hU_s_zero (t 0) (ht_in_U 0), zero_add, htri_sum_t 0, hdiag] at ht0
            rw [hU_s_zero (t 1) (ht_in_U 1), zero_add, htri_sum_t 1, hdiag, hsym (t 1) (t 0)] at ht1
            rw [hU_s_zero (t 2) (ht_in_U 2), zero_add, htri_sum_t 2, hdiag, hsym (t 2) (t 0), hsym (t 2) (t 1)] at ht2
            have hu0 := hdeg (u 0); have hu1 := hdeg (u 1); have hu2 := hdeg (u 2)
            rw [hU_s_zero (u 0) (hu_in_U 0), zero_add, htri_sum_u 0, hdiag] at hu0
            rw [hU_s_zero (u 1) (hu_in_U 1), zero_add, htri_sum_u 1, hdiag, hsym (u 1) (u 0)] at hu1
            rw [hU_s_zero (u 2) (hu_in_U 2), zero_add, htri_sum_u 2, hdiag, hsym (u 2) (u 0), hsym (u 2) (u 1)] at hu2
            have ht01 : w (t 0) (t 1) = m := by omega
            have ht02 : w (t 0) (t 2) = m := by omega
            have ht12 : w (t 1) (t 2) = m := by omega
            have hu01 : w (u 0) (u 1) = m := by omega
            have hu02 : w (u 0) (u 2) = m := by omega
            have hu12 : w (u 1) (u 2) = m := by omega
            refine ⟨t, u, ht_inj, hu_inj, htu_ne,
              fun i => ⟨hU_s_zero (t i) (ht_in_U i), hU_s_zero (u i) (hu_in_U i)⟩,
              ?_, htu_zero, ?_⟩
            · intro i j hij
              fin_cases i <;> fin_cases j
              · exact absurd rfl hij
              · exact ⟨ht01, hu01⟩
              · exact ⟨ht02, hu02⟩
              · exact ⟨by rw [hsym]; exact ht01, by rw [hsym]; exact hu01⟩
              · exact absurd rfl hij
              · exact ⟨ht12, hu12⟩
              · exact ⟨by rw [hsym]; exact ht02, by rw [hsym]; exact hu02⟩
              · exact ⟨by rw [hsym]; exact ht12, by rw [hsym]; exact hu12⟩
              · exact absurd rfl hij
            · intro x hxt hxu
              have hxU : x ∉ U := by
                intro h
                simp only [U, Finset.mem_insert, Finset.mem_singleton] at h
                rcases h with rfl | rfl | rfl | rfl | rfl | rfl
                · exact hxt 0 rfl
                · exact hxt 1 rfl
                · exact hxt 2 rfl
                · exact hxu 0 rfl
                · exact hxu 1 rfl
                · exact hxu 2 rfl
              have hxOut : x ∈ Out := Finset.mem_sdiff.2 ⟨mem_univ _, hxU⟩
              exact ⟨hOut_s x hxOut, hOut_iso x hxOut⟩
    · push Not at hE2_m
      exact (no_vc2 a b fun x y hxy => by
        by_contra hc; push Not at hc
        exact absurd hxy (by have := hE2_m x y hc.1 hc.2.1 hc.2.2.1 hc.2.2.2; omega)).elim
  · push Not at hE1
    exact (no_vc2 ⟨0, by omega⟩ ⟨0, by omega⟩ fun x y hxy => by
      have := hE1 x y; omega).elim

/-- **Unified Link Classification Theorem**: for every `r ≥ 6` and `m ≥ 1`, every
`((2r - 6)m, (2r - 8)m, r - 3)`-covering with `r` blocks in which every point has
degree `≥ r - 2` decomposes uniquely into `r - 6` singleton-miss classes `A a` of size `2m`
and six pair-miss classes `G 0..5` of size `m` forming two disjoint triangles `K₃ ⊔ K₃`. -/
theorem unique_link_structure {α : Type*} [DecidableEq α] {r m : ℕ}
    (hr : 6 ≤ r) (hm : 1 ≤ m)
    (V' : Finset α) (hV' : V'.card = (2 * r - 6) * m)
    (L : Fin r → Finset α)
    (hcov : IsCovering V' ((2 * r - 8) * m) (r - 3) univ L)
    (hdeg_ge : ∀ q ∈ V', r - 2 ≤ (univ.filter fun j : Fin r => q ∈ L j).card) :
    ∃ (iso : Fin (r - 6) → Fin r) (t u : Fin 3 → Fin r)
      (A : Fin (r - 6) → Finset α) (G : Fin 6 → Finset α),
      Function.Injective iso ∧ Function.Injective t ∧ Function.Injective u ∧
      (∀ a i, iso a ≠ t i) ∧ (∀ a i, iso a ≠ u i) ∧ (∀ i j, t i ≠ u j) ∧
      (∀ a, A a ⊆ V' ∧ (A a).card = 2 * m) ∧
      (∀ g, G g ⊆ V' ∧ (G g).card = m) ∧
      (∀ a₁ a₂, a₁ ≠ a₂ → Disjoint (A a₁) (A a₂)) ∧
      (∀ g₁ g₂, g₁ ≠ g₂ → Disjoint (G g₁) (G g₂)) ∧
      (∀ a g, Disjoint (A a) (G g)) ∧
      ((univ.biUnion A) ∪ (univ.biUnion G) = V') ∧
      (∀ a, ∀ q ∈ A a, ∀ j : Fin r, q ∈ L j ↔ j ≠ iso a) ∧
      (∀ q ∈ G 0, ∀ j : Fin r, q ∈ L j ↔ j ≠ t 0 ∧ j ≠ t 1) ∧
      (∀ q ∈ G 1, ∀ j : Fin r, q ∈ L j ↔ j ≠ t 0 ∧ j ≠ t 2) ∧
      (∀ q ∈ G 2, ∀ j : Fin r, q ∈ L j ↔ j ≠ t 1 ∧ j ≠ t 2) ∧
      (∀ q ∈ G 3, ∀ j : Fin r, q ∈ L j ↔ j ≠ u 0 ∧ j ≠ u 1) ∧
      (∀ q ∈ G 4, ∀ j : Fin r, q ∈ L j ↔ j ≠ u 0 ∧ j ≠ u 2) ∧
      (∀ q ∈ G 5, ∀ j : Fin r, q ∈ L j ↔ j ≠ u 1 ∧ j ≠ u 2) := by
  classical
  let miss : α → Finset (Fin r) := fun q => univ.filter fun j : Fin r => q ∉ L j
  have hcol_miss : ∀ j : Fin r, (V'.filter fun q => q ∉ L j).card = 2 * m := by
    intro j
    have hBj := hcov.1 j (mem_univ j)
    have hEq : V'.filter (fun q => q ∉ L j) = V' \ L j := by ext q; simp
    rw [hEq, Finset.card_sdiff_of_subset hBj.1, hV', hBj.2, ← Nat.mul_sub_right_distrib]
    have hsub : 2 * r - 6 - (2 * r - 8) = 2 := by omega
    rw [hsub, mul_comm]
  have hmiss_le : ∀ q ∈ V', (miss q).card ≤ 2 := by
    intro q hq
    have hadd := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin r))) (p := fun j => q ∈ L j)
    rw [Finset.card_univ, Fintype.card_fin] at hadd
    have hge := hdeg_ge q hq
    change (univ.filter fun j => q ∈ L j).card + (miss q).card = r at hadd
    omega
  have hsum_miss : ∑ q ∈ V', (miss q).card = r * (2 * m) := by
    simp only [miss, Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin r, ∑ q ∈ V', (if q ∉ L j then (1 : ℕ) else 0) = 2 * m := by
      intro j
      rw [← Finset.card_filter]
      exact hcol_miss j
    rw [Finset.sum_congr rfl fun j _ => hinner j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  let s : Fin r → ℕ := fun j => (V'.filter fun q => miss q = {j}).card
  let w : Fin r → Fin r → ℕ := fun i j =>
    if i = j then 0 else (V'.filter fun q => miss q = {i, j}).card
  have hw_sym : ∀ i j, w i j = w j i := by
    intro i j
    by_cases h : i = j
    · subst h; simp [w]
    · simp only [w, h, Ne.symm h, ↓reduceIte]
      congr 1; ext q; simp [Finset.pair_comm]
  have hw_diag : ∀ i, w i i = 0 := fun i => by simp [w]
  let V0 := V'.filter fun q => (miss q).card = 0
  let V1 := V'.filter fun q => (miss q).card = 1
  let V2 := V'.filter fun q => (miss q).card = 2
  have h012 : ∀ q ∈ V', (miss q).card = 0 ∨ (miss q).card = 1 ∨ (miss q).card = 2 := by
    intro q hq; have := hmiss_le q hq; omega
  have hcard_sum : V0.card + V1.card + V2.card = (2 * r - 6) * m := by
    have h := Finset.card_eq_sum_card_fiberwise (s := V') (f := fun q => (miss q).card)
      (t := ({0, 1, 2} : Finset ℕ)) (fun q hq => by
        have := h012 q hq
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]; exact this)
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 2 by decide,
      or_self, not_false_eq_true] at h
    rw [hV'] at h
    change (2 * r - 6) * m = V0.card + (V1.card + V2.card) at h
    omega
  have hmiss_sum2 : V1.card + 2 * V2.card = r * (2 * m) := by
    have h := Finset.sum_fiberwise_of_maps_to (s := V') (t := ({0, 1, 2} : Finset ℕ))
      (g := fun q => (miss q).card) (f := fun q => (miss q).card)
      (fun q hq => by
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact h012 q hq)
    rw [hsum_miss] at h
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 2 by decide,
      or_self, not_false_eq_true] at h
    have hs0 : ∑ q ∈ V0, (miss q).card = 0 := Finset.sum_eq_zero fun q hq => (Finset.mem_filter.1 hq).2
    have hs1 : ∑ q ∈ V1, (miss q).card = V1.card := by
      calc ∑ q ∈ V1, (miss q).card = ∑ _q ∈ V1, 1 := Finset.sum_congr rfl fun q hq => (Finset.mem_filter.1 hq).2
        _ = V1.card := by simp
    have hs2 : ∑ q ∈ V2, (miss q).card = 2 * V2.card := by
      calc ∑ q ∈ V2, (miss q).card = ∑ _q ∈ V2, 2 := Finset.sum_congr rfl fun q hq => (Finset.mem_filter.1 hq).2
        _ = 2 * V2.card := by simp [Nat.mul_comm]
    change ∑ q ∈ V0, (miss q).card + (∑ q ∈ V1, (miss q).card + ∑ q ∈ V2, (miss q).card) = r * (2 * m) at h
    rw [hs0, hs1, hs2] at h; omega
  have hV1_eq : V1.card = ∑ j : Fin r, s j := by
    have hf : V1.card = ∑ j : Fin r, (V1.filter fun q => miss q = {j}).card := by
      have hdisj : Set.PairwiseDisjoint (↑(univ : Finset (Fin r))) (fun j => V1.filter fun q => miss q = {j}) := by
        intro i _ j _ hij
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro q hqi hqj
        exact hij (Finset.singleton_injective ((Finset.mem_filter.1 hqi).2.symm.trans (Finset.mem_filter.1 hqj).2))
      rw [← Finset.card_biUnion hdisj]
      congr 1; ext q
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · intro hq; obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (Finset.mem_filter.1 hq).2; exact ⟨j, hq, hj⟩
      · rintro ⟨_, hq, _⟩; exact hq
    rw [hf]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (V1.filter fun q => miss q = {j}).card = (V'.filter fun q => miss q = {j}).card
    congr 1; ext q
    simp only [V1, Finset.mem_filter]
    exact ⟨fun ⟨⟨hq, _⟩, hm⟩ => ⟨hq, hm⟩, fun ⟨hq, hm⟩ => ⟨⟨hq, by simp [hm]⟩, hm⟩⟩
  have hV0_V1 : 2 * V0.card + V1.card = (r - 6) * (2 * m) := by
    have h1 : 2 * (V0.card + V1.card + V2.card) = (2 * r - 6) * (2 * m) := by
      rw [hcard_sum]; ring
    have h2 : (2 * r - 6) * (2 * m) = r * (2 * m) + (r - 6) * (2 * m) := by
      rw [← Nat.add_mul]
      exact congrArg (· * (2 * m)) (by omega)
    omega
  have hsum_s_le : ∑ j : Fin r, s j ≤ (r - 6) * (2 * m) := by omega
  have hdeg_eq : ∀ j : Fin r, s j + ∑ k : Fin r, w j k = 2 * m := by
    intro j
    have hS : V'.filter (fun q => q ∉ L j) =
        (V'.filter fun q => miss q = {j}) ∪
        (univ.erase j).biUnion (fun k => V'.filter fun q => miss q = {j, k}) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase,
        Finset.mem_univ, and_true]
      constructor
      · rintro ⟨hq, hj_not⟩
        have hj : j ∈ miss q := Finset.mem_filter.2 ⟨mem_univ j, hj_not⟩
        have hle := hmiss_le q hq
        have hpos : 0 < (miss q).card := Finset.card_pos.2 ⟨j, hj⟩
        rcases (show (miss q).card = 1 ∨ (miss q).card = 2 by omega) with h1 | h2
        · obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h1
          rw [hx, Finset.mem_singleton] at hj; subst hj
          exact Or.inl ⟨hq, hx⟩
        · have h1' : ((miss q).erase j).card = 1 := by rw [Finset.card_erase_of_mem hj, h2]
          obtain ⟨k, hk⟩ := Finset.card_eq_one.1 h1'
          have hkj : k ≠ j := (Finset.mem_erase.1 (by rw [hk]; simp)).1
          refine Or.inr ⟨k, hkj, hq, ?_⟩
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx
            by_cases hxj : x = j; · exact Or.inl hxj
            have : x ∈ (miss q).erase j := Finset.mem_erase.2 ⟨hxj, hx⟩
            rw [hk, Finset.mem_singleton] at this; exact Or.inr this
          · rintro (rfl | rfl)
            · exact hj
            · exact (Finset.mem_erase.1 (by rw [hk]; simp)).2
      · rintro (⟨hq, hm⟩ | ⟨k, _, hq, hm⟩)
        · exact ⟨hq, (Finset.mem_filter.1 (show j ∈ miss q by simp [hm])).2⟩
        · exact ⟨hq, (Finset.mem_filter.1 (show j ∈ miss q by simp [hm])).2⟩
    have hdisj_bi : Set.PairwiseDisjoint (↑(univ.erase j))
        (fun k => V'.filter fun q => miss q = {j, k}) := by
      intro k₁ hk₁ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro q h1 h2
      have heq : ({j, k₁} : Finset (Fin r)) = {j, k₂} :=
        (Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2
      have : k₁ ∈ ({j, k₂} : Finset (Fin r)) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact (Finset.mem_erase.1 (Finset.mem_coe.1 hk₁)).1 rfl
      · exact hne rfl
    have hdisj_top : Disjoint (V'.filter fun q => miss q = {j})
        ((univ.erase j).biUnion fun k => V'.filter fun q => miss q = {j, k}) := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      obtain ⟨k, hk, hqk⟩ := Finset.mem_biUnion.1 h2
      have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
      have : ({j} : Finset (Fin r)).card = ({j, k} : Finset (Fin r)).card := by
        rw [← (Finset.mem_filter.1 h1).2, ← (Finset.mem_filter.1 hqk).2]
      simp [hkj.symm] at this
    have hc := congrArg Finset.card hS
    rw [hcol_miss j, Finset.card_union_of_disjoint hdisj_top, Finset.card_biUnion hdisj_bi] at hc
    have hsum_w : ∑ k : Fin r, w j k =
        ∑ k ∈ univ.erase j, (V'.filter fun q => miss q = {j, k}).card := by
      rw [← Finset.add_sum_erase univ (w j) (mem_univ j), hw_diag j, zero_add]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hne : j ≠ k := (Finset.mem_erase.1 hk).1.symm
      simp [w, hne]
    rw [hsum_w]
    exact hc.symm
  -- No 3-matching in the pair-miss graph
  have hnom : ∀ a b c d e f : Fin r,
      a ≠ b → a ≠ c → a ≠ d → a ≠ e → a ≠ f →
      b ≠ c → b ≠ d → b ≠ e → b ≠ f →
      c ≠ d → c ≠ e → c ≠ f →
      d ≠ e → d ≠ f → e ≠ f →
      0 < w a b → 0 < w c d → 0 < w e f → False := by
    intro a b c d e f hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef h1 h2 h3
    have ex_edge : ∀ i j : Fin r, 0 < w i j → ∃ q ∈ V', miss q = {i, j} := by
      intro i j hp
      by_cases h : i = j
      · subst h; rw [hw_diag] at hp; omega
      · simp only [w, h, ↓reduceIte] at hp
        obtain ⟨q, hq⟩ := Finset.card_pos.1 hp
        exact ⟨q, (Finset.mem_filter.1 hq).1, (Finset.mem_filter.1 hq).2⟩
    have ex_col : ∀ g : Fin r, ∃ q ∈ V', q ∉ L g := by
      intro g
      obtain ⟨q, hq⟩ := Finset.card_pos.1 (by rw [hcol_miss g]; omega : 0 < (V'.filter fun q => q ∉ L g).card)
      exact ⟨q, (Finset.mem_filter.1 hq).1, (Finset.mem_filter.1 hq).2⟩
    obtain ⟨q1, hq1V, hq1m⟩ := ex_edge a b h1
    obtain ⟨q2, hq2V, hq2m⟩ := ex_edge c d h2
    obtain ⟨q3, hq3V, hq3m⟩ := ex_edge e f h3
    let pick : Fin r → α := fun g => (ex_col g).choose
    have hpickV : ∀ g, pick g ∈ V' := fun g => (ex_col g).choose_spec.1
    have hpickM : ∀ g, pick g ∉ L g := fun g => (ex_col g).choose_spec.2
    let rem : Finset (Fin r) := univ \ ({a, b, c, d, e, f} : Finset (Fin r))
    have hcard6 : ({a, b, c, d, e, f} : Finset (Fin r)).card = 6 := by
      simp [hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef]
    have hrem_card : rem.card = r - 6 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hcard6]
    let S₀ : Finset α := ({q1, q2, q3} : Finset α) ∪ rem.image pick
    have hS₀V : S₀ ⊆ V' := by
      intro x hx
      rcases Finset.mem_union.1 hx with hx1 | hx2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
        rcases hx1 with rfl | rfl | rfl <;> assumption
      · obtain ⟨g, _, rfl⟩ := Finset.mem_image.1 hx2
        exact hpickV g
    have hS₀_card : S₀.card ≤ r - 3 := by
      calc S₀.card
          ≤ ({q1, q2, q3} : Finset α).card + (rem.image pick).card := Finset.card_union_le _ _
        _ ≤ 3 + rem.card := add_le_add Finset.card_le_three Finset.card_image_le
        _ = r - 3 := by rw [hrem_card]; omega
    have ht_le_V' : r - 3 ≤ V'.card := by
      rw [hV']
      calc r - 3 ≤ (2 * r - 6) * 1 := by omega
        _ ≤ (2 * r - 6) * m := Nat.mul_le_mul_left _ hm
    obtain ⟨T, hS₀T, hTV, hTc⟩ := extend_to_card hS₀V hS₀_card ht_le_V'
    obtain ⟨j, _, hjT⟩ := hcov.2 T hTV hTc
    have hnot_miss : ∀ q ∈ S₀, j ∉ miss q := fun q hq hm =>
      (Finset.mem_filter.1 hm).2 (hjT (hS₀T hq))
    have hja : j ≠ a := fun h => hnot_miss q1 (by simp [S₀]) (by simp [hq1m, h])
    have hjb : j ≠ b := fun h => hnot_miss q1 (by simp [S₀]) (by simp [hq1m, h])
    have hjc : j ≠ c := fun h => hnot_miss q2 (by simp [S₀]) (by simp [hq2m, h])
    have hjd : j ≠ d := fun h => hnot_miss q2 (by simp [S₀]) (by simp [hq2m, h])
    have hje : j ≠ e := fun h => hnot_miss q3 (by simp [S₀]) (by simp [hq3m, h])
    have hjf : j ≠ f := fun h => hnot_miss q3 (by simp [S₀]) (by simp [hq3m, h])
    have hj_rem : j ∈ rem := by
      simp only [rem, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      exact ⟨hja, hjb, hjc, hjd, hje, hjf⟩
    have hpick_in : pick j ∈ S₀ := Finset.mem_union_right _ (Finset.mem_image_of_mem pick hj_rem)
    exact hpickM j (hjT (hS₀T hpick_in))
  -- Apply the weighted classification theorem
  obtain ⟨t, u, ht_inj, hu_inj, htu_ne, hs_tu, hw_tu, hw_cross, hout⟩ :=
    weighted_no_three_matching_unique hr hm s w hw_sym hw_diag hdeg_eq hsum_s_le hnom
  -- Enumerate the r - 6 isolated blocks
  let U_fin : Finset (Fin r) := {t 0, t 1, t 2, u 0, u 1, u 2}
  have hU_card : U_fin.card = 6 := by
    simp [U_fin, htu_ne,
      show t 0 ≠ t 1 from fun h => by have := ht_inj h; omega,
      show t 0 ≠ t 2 from fun h => by have := ht_inj h; omega,
      show t 1 ≠ t 2 from fun h => by have := ht_inj h; omega,
      show u 0 ≠ u 1 from fun h => by have := hu_inj h; omega,
      show u 0 ≠ u 2 from fun h => by have := hu_inj h; omega,
      show u 1 ≠ u 2 from fun h => by have := hu_inj h; omega]
  let Iso_fin : Finset (Fin r) := univ \ U_fin
  have hIso_card : Iso_fin.card = r - 6 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hU_card]
  let eIso : Fin (r - 6) ≃ Iso_fin := reindexFinset hIso_card
  let iso : Fin (r - 6) → Fin r := fun a => (eIso a).1
  have hiso_inj : Function.Injective iso := fun a₁ a₂ h => eIso.injective (Subtype.ext h)
  have hiso_notU : ∀ a, iso a ∉ U_fin := fun a => (Finset.mem_sdiff.1 (eIso a).2).2
  have hiso_t : ∀ a i, iso a ≠ t i := by
    intro a i heq; apply hiso_notU a; rw [heq]; fin_cases i <;> simp [U_fin]
  have hiso_u : ∀ a i, iso a ≠ u i := by
    intro a i heq; apply hiso_notU a; rw [heq]; fin_cases i <;> simp [U_fin]
  have hiso_spec : ∀ a, s (iso a) = 2 * m ∧ ∀ y : Fin r, w (iso a) y = 0 :=
    fun a => hout (iso a) (hiso_t a) (hiso_u a)
  -- Force V0 = ∅ since ∑ j, s j = (r - 6) * (2 * m)
  have hsum_s_eq : ∑ j : Fin r, s j = (r - 6) * (2 * m) := by
    have h1 : (r - 6) * (2 * m) ≤ ∑ j : Fin r, s j := by
      calc (r - 6) * (2 * m)
          = ∑ a : Fin (r - 6), s (iso a) := by
            rw [Finset.sum_congr rfl fun a _ => (hiso_spec a).1, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ = ∑ j ∈ Iso_fin, s j := by
            refine Finset.sum_bij (fun a _ => iso a) (fun a _ => (eIso a).2)
              (fun _ _ _ _ h => hiso_inj h)
              (fun j hj => ⟨eIso.symm ⟨j, hj⟩, mem_univ _, by simp [iso]⟩)
              (fun _ _ => rfl)
        _ ≤ ∑ j : Fin r, s j := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    omega
  -- Define A and G classes
  let A : Fin (r - 6) → Finset α := fun a => V'.filter fun q => miss q = {iso a}
  let pG : Fin 6 → Fin r × Fin r :=
    ![(t 0, t 1), (t 0, t 2), (t 1, t 2), (u 0, u 1), (u 0, u 2), (u 1, u 2)]
  let G : Fin 6 → Finset α := fun g => V'.filter fun q => miss q = {(pG g).1, (pG g).2}
  have hpG_ne : ∀ g : Fin 6, (pG g).1 ≠ (pG g).2 := by
    intro g; fin_cases g <;> dsimp [pG]
    · exact fun h => by have := ht_inj h; omega
    · exact fun h => by have := ht_inj h; omega
    · exact fun h => by have := ht_inj h; omega
    · exact fun h => by have := hu_inj h; omega
    · exact fun h => by have := hu_inj h; omega
    · exact fun h => by have := hu_inj h; omega
  have hpG_card : ∀ g : Fin 6, (G g).card = m := by
    intro g
    have hne := hpG_ne g
    have hw : w (pG g).1 (pG g).2 = m := by
      fin_cases g <;> dsimp [pG]
      · exact (hw_tu 0 1 (by decide)).1
      · exact (hw_tu 0 2 (by decide)).1
      · exact (hw_tu 1 2 (by decide)).1
      · exact (hw_tu 0 1 (by decide)).2
      · exact (hw_tu 0 2 (by decide)).2
      · exact (hw_tu 1 2 (by decide)).2
    simpa [w, hne, G] using hw
  have hG_pair_ne : ∀ g₁ g₂ : Fin 6, g₁ ≠ g₂ →
      ({(pG g₁).1, (pG g₁).2} : Finset (Fin r)) ≠ {(pG g₂).1, (pG g₂).2} := by
    intro g₁ g₂ hne heq
    have pair_eq_imp : ∀ {x₁ x₂ y₁ y₂ : Fin r},
        ({x₁, x₂} : Finset (Fin r)) = {y₁, y₂} →
        (x₁ = y₁ ∧ x₂ = y₂) ∨ (x₁ = y₂ ∧ x₂ = y₁) := by
      intro x₁ x₂ y₁ y₂ h
      have hx1 : x₁ = y₁ ∨ x₁ = y₂ := by
        simpa using (show x₁ ∈ ({y₁, y₂} : Finset (Fin r)) by rw [← h]; simp)
      have hx2 : x₂ = y₁ ∨ x₂ = y₂ := by
        simpa using (show x₂ ∈ ({y₁, y₂} : Finset (Fin r)) by rw [← h]; simp)
      have hy1 : y₁ = x₁ ∨ y₁ = x₂ := by
        simpa using (show y₁ ∈ ({x₁, x₂} : Finset (Fin r)) by rw [h]; simp)
      have hy2 : y₂ = x₁ ∨ y₂ = x₂ := by
        simpa using (show y₂ ∈ ({x₁, x₂} : Finset (Fin r)) by rw [h]; simp)
      rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
      · rcases hy2 with rfl | rfl <;> simp
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · rcases hy1 with rfl | rfl <;> simp
    have h01t : t 0 ≠ t 1 := fun h => by have := ht_inj h; omega
    have h02t : t 0 ≠ t 2 := fun h => by have := ht_inj h; omega
    have h12t : t 1 ≠ t 2 := fun h => by have := ht_inj h; omega
    have h01u : u 0 ≠ u 1 := fun h => by have := hu_inj h; omega
    have h02u : u 0 ≠ u 2 := fun h => by have := hu_inj h; omega
    have h12u : u 1 ≠ u 2 := fun h => by have := hu_inj h; omega
    have hres := pair_eq_imp heq
    fin_cases g₁ <;> fin_cases g₂ <;> dsimp [pG] at hres
    all_goals first
      | exact hne rfl
      | (rcases hres with ⟨h1, h2⟩ | ⟨h1, h2⟩
         all_goals first
           | exact h01t h1 | exact h01t h1.symm | exact h01t h2.symm
           | exact h02t h1 | exact h02t h2.symm
           | exact h12t h2 | exact h12t h2.symm
           | exact h01u h1 | exact h01u h1.symm | exact h01u h2.symm
           | exact h02u h1 | exact h02u h2.symm
           | exact h12u h2 | exact h12u h2.symm
           | exact htu_ne _ _ h1 | exact htu_ne _ _ h1.symm)
  have hmem_L_iff_not_miss : ∀ q (j : Fin r), q ∈ L j ↔ j ∉ miss q := by
    intro q j; simp [miss]
  have hA_prop : ∀ a, A a ⊆ V' ∧ (A a).card = 2 * m := fun a =>
    ⟨Finset.filter_subset _ _, (hiso_spec a).1⟩
  have hG_prop : ∀ g, G g ⊆ V' ∧ (G g).card = m := fun g =>
    ⟨Finset.filter_subset _ _, hpG_card g⟩
  have hA_disj : ∀ a₁ a₂, a₁ ≠ a₂ → Disjoint (A a₁) (A a₂) := by
    intro a₁ a₂ hne
    rw [Finset.disjoint_left]
    intro q h1 h2
    exact hne (hiso_inj (Finset.singleton_injective
      ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)))
  have hG_disj : ∀ g₁ g₂, g₁ ≠ g₂ → Disjoint (G g₁) (G g₂) := by
    intro g₁ g₂ hne
    rw [Finset.disjoint_left]
    intro q h1 h2
    exact hG_pair_ne g₁ g₂ hne
      ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
  have hAG_disj : ∀ a g, Disjoint (A a) (G g) := by
    intro a g
    rw [Finset.disjoint_left]
    intro q h1 h2
    have hcard : ({iso a} : Finset (Fin r)).card = ({(pG g).1, (pG g).2} : Finset (Fin r)).card := by
      rw [← (Finset.mem_filter.1 h1).2, ← (Finset.mem_filter.1 h2).2]
    rw [Finset.card_singleton, Finset.card_pair (hpG_ne g)] at hcard
    omega
  have hunion : (univ.biUnion A) ∪ (univ.biUnion G) = V' := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · refine Finset.union_subset ?_ ?_
      · exact Finset.biUnion_subset.2 fun a _ => (hA_prop a).1
      · exact Finset.biUnion_subset.2 fun g _ => (hG_prop g).1
    · have hdisjU : Disjoint (univ.biUnion A) (univ.biUnion G) := by
        rw [Finset.disjoint_left]
        intro q h1 h2
        obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.1 h1
        obtain ⟨g, _, hg⟩ := Finset.mem_biUnion.1 h2
        exact Finset.disjoint_left.1 (hAG_disj a g) ha hg
      rw [Finset.card_union_of_disjoint hdisjU,
          Finset.card_biUnion (fun a₁ _ a₂ _ hne => hA_disj a₁ a₂ hne),
          Finset.card_biUnion (fun g₁ _ g₂ _ hne => hG_disj g₁ g₂ hne),
          Finset.sum_congr rfl fun a _ => (hA_prop a).2,
          Finset.sum_congr rfl fun g _ => (hG_prop g).2,
          Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
          Fintype.card_fin, Fintype.card_fin, smul_eq_mul, smul_eq_mul, hV']
      have heq : (r - 6) * (2 * m) + 6 * m = (2 * r - 6) * m := by
        calc (r - 6) * (2 * m) + 6 * m = (2 * (r - 6) + 6) * m := by ring
          _ = (2 * r - 6) * m := by congr 1; omega
      rw [heq]
  have hG_char : ∀ g : Fin 6, ∀ q ∈ G g, ∀ j : Fin r,
      q ∈ L j ↔ j ≠ (pG g).1 ∧ j ≠ (pG g).2 := by
    intro g q hq j
    rw [hmem_L_iff_not_miss, (Finset.mem_filter.1 hq).2]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨iso, t, u, A, G, hiso_inj, ht_inj, hu_inj, hiso_t, hiso_u, htu_ne,
    hA_prop, hG_prop, hA_disj, hG_disj, hAG_disj, hunion, ?_,
    hG_char 0, hG_char 1, hG_char 2, hG_char 3, hG_char 4, hG_char 5⟩
  intro a q hq j
  rw [hmem_L_iff_not_miss, (Finset.mem_filter.1 hq).2]
  simp only [Finset.mem_singleton]

end CoveringDesign.Families
