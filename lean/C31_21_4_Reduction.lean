import CoveringCommon
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

/-!
# Lean 4 Kernel-Verified Reduction for C(31, 21, 4) ≥ 11

Formalizes the complete mathematical reduction underlying our DRAT-verified proof
closing the lower bound of the open La Jolla Covering Repository problem
`ljcr-c-31-21-4` (`10 ≤ C(31, 21, 4) ≤ 12` → `11 ≤ C(31, 21, 4) ≤ 12`):

1. **Schönheim chain**: `C(28,18,1) ≥ 2`, `C(29,19,2) ≥ 4`, `C(30,20,3) ≥ 6`.
2. **Minimum-degree anchor**: every 10-block `(31,21,4)`-covering has `r_p ≥ 6`
   for all `p` and at least one point `p₀` with exact degree `6` (`210 < 217`).
3. **Unique `(30,20,3,6)` link (`link_30_20_3_6_unique`)**: elementary 6-vertex
   matching lemma proves every such link is uniquely isomorphic to `K_3 ⊔ K_3 × 5`
   (`3:5 5:5 6:5 24:5 40:5 48:5`).
4. **Class-wise Double-Lex soundness (`exists_doubleLex_rep_4_30`)**: every
   `G_top`-orbit of `30 × 4` Boolean matrices contains a representative minimizing
   the 120-bit row-major integer `score`, hence satisfying class-wise row-lex
   nondecreasing and free-column-lex nondecreasing ordering — matching
   `frontier_proof_tests/c31_21_4_L10/ext_000_enc{A,B}.cnf` verbatim.
5. **End-to-end reduction (`covering10_reduces_to_canonical_ext`)**.

Zero `sorry`, zero `native_decide`, zero `bv_decide`, strictly standard Lean axioms.
-/

namespace CoveringDesign.C31_21_4

open Finset CoveringDesign

/-! ## Step 1: Schönheim recursion chain -/

theorem lb_28_18_1 {α ι : Type*} [DecidableEq α] {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 28) (hcov : IsCovering V 18 1 F B) : 2 ≤ F.card := by
  have h := covering_t1 hcov
  omega

theorem lb_29_19_2 {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 29) (hcov : IsCovering V 19 2 F B) : 4 ≤ F.card := by
  have hdeg : ∀ p ∈ V, 2 ≤ (F.filter fun j => p ∈ B j).card := by
    intro p hp
    have hl := link_covering hcov hp
    have hVp : (V.erase p).card = 28 := by rw [Finset.card_erase_of_mem hp, hV]
    exact lb_28_18_1 hVp hl
  have h := schonheim_step hcov hdeg
  omega

theorem lb_30_20_3 {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 30) (hcov : IsCovering V 20 3 F B) : 6 ≤ F.card := by
  have hdeg : ∀ p ∈ V, 4 ≤ (F.filter fun j => p ∈ B j).card := by
    intro p hp
    have hl := link_covering hcov hp
    have hVp : (V.erase p).card = 29 := by rw [Finset.card_erase_of_mem hp, hV]
    exact lb_29_19_2 hVp hl
  have h := schonheim_step hcov hdeg
  omega

theorem point_deg_ge_6 {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 31) (hcov : IsCovering V 21 4 F B) :
    ∀ p ∈ V, 6 ≤ (F.filter fun j => p ∈ B j).card := by
  intro p hp
  have hl := link_covering hcov hp
  have hVp : (V.erase p).card = 30 := by rw [Finset.card_erase_of_mem hp, hV]
  exact lb_30_20_3 hVp hl

theorem exists_deg_6 {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 31) (hF : F.card = 10) (hcov : IsCovering V 21 4 F B) :
    ∃ p ∈ V, (F.filter fun j => p ∈ B j).card = 6 := by
  refine exists_exact_deg hcov (point_deg_ge_6 hV hcov) ?_
  omega

/-! ## Step 2: Elementary 6-vertex matching classification & unique `(30,20,3,6)` link -/

set_option maxHeartbeats 800000 in
private theorem no_three_matching_6 (adj : Fin 6 → Fin 6 → Prop)
    (hsymm : ∀ x y, adj x y → adj y x)
    (hirr : ∀ x, ¬ adj x x)
    (hnom : ∀ a b c d e f : Fin 6,
      a ≠ b → a ≠ c → a ≠ d → a ≠ e → a ≠ f →
      b ≠ c → b ≠ d → b ≠ e → b ≠ f →
      c ≠ d → c ≠ e → c ≠ f →
      d ≠ e → d ≠ f → e ≠ f →
      adj a b → adj c d → adj e f → False) :
    (∃ u₁ u₂ : Fin 6, u₁ ≠ u₂ ∧ ∀ x y, adj x y → x = u₁ ∨ x = u₂ ∨ y = u₁ ∨ y = u₂) ∨
    (∃ u : Fin 6, ∃ I : Finset (Fin 6), I.card = 2 ∧ u ∉ I ∧ ∀ x ∈ I, ∀ y, adj x y → y = u) ∨
    (∃ x : Fin 6, ∀ z, ¬ adj x z) ∨
    (∃ T U : Finset (Fin 6), T.card = 3 ∧ U.card = 3 ∧ Disjoint T U ∧
      ∀ x ∈ T, ∀ y ∈ U, ¬ adj x y) := by
  classical
  have hnom' : ∀ (a b c d e f : Fin 6), adj a b → adj c d → adj e f →
      (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧
       b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧
       c ≠ d ∧ c ≠ e ∧ c ≠ f ∧
       d ≠ e ∧ d ≠ f ∧ e ≠ f) → False :=
    fun a b c d e f h1 h2 h3 ⟨h01,h02,h03,h04,h05,h12,h13,h14,h15,h23,h24,h25,h34,h35,h45⟩ =>
      hnom a b c d e f h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 h1 h2 h3
  have adj_ne : ∀ x y, adj x y → x ≠ y := fun x y hxy heq => hirr x (heq ▸ hxy)
  by_cases hE1 : ∃ a b : Fin 6, adj a b
  · obtain ⟨a, b, hab_e⟩ := hE1
    have hab : a ≠ b := adj_ne a b hab_e
    by_cases hE2 : ∃ c d : Fin 6, c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ adj c d
    · obtain ⟨c, d, hca, hcb, hda, hdb, hcd_e⟩ := hE2
      have hcd : c ≠ d := adj_ne c d hcd_e
      have hcard4 : ({a, b, c, d} : Finset (Fin 6)).card = 4 := by
        simp [hab, hca.symm, hda.symm, hcb.symm, hdb.symm, hcd]
      have hcard2 : (univ \ ({a, b, c, d} : Finset (Fin 6))).card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcard4]
      obtain ⟨r₁, r₂, hr12, hReq⟩ := Finset.card_eq_two.1 hcard2
      let R : Finset (Fin 6) := {r₁, r₂}
      have hmemR : ∀ x : Fin 6, x ∈ R ↔ x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := by
        intro x
        have : x ∈ (univ \ ({a, b, c, d} : Finset (Fin 6))) ↔ x ∈ R := by rw [hReq]
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or] at this
        exact this.symm
      have hr1 := (hmemR r₁).1 (by simp [R])
      have hr2 := (hmemR r₂).1 (by simp [R])
      have hR_no : ¬ adj r₁ r₂ := fun h =>
        hnom' a b c d r₁ r₂ hab_e hcd_e h ⟨hab, hca.symm, hda.symm, hr1.1.symm, hr2.1.symm,
          hcb.symm, hdb.symm, hr1.2.1.symm, hr2.2.1.symm,
          hcd, hr1.2.2.1.symm, hr2.2.2.1.symm,
          hr1.2.2.2.symm, hr2.2.2.2.symm, hr12⟩
      have pair_dich : ∀ p q p' q' : Fin 6,
          p ≠ q → p ≠ p' → p ≠ q' → q ≠ p' → q ≠ q' → p' ≠ q' →
          adj p q → adj p' q' →
          (∀ z : Fin 6, z ∈ R ↔ z ≠ p ∧ z ≠ q ∧ z ≠ p' ∧ z ≠ q') →
          (¬ adj p r₁ ∧ ¬ adj p r₂) ∨ (¬ adj q r₁ ∧ ¬ adj q r₂) ∨
          (adj p r₁ ∧ adj q r₁ ∧ ¬ adj p r₂ ∧ ¬ adj q r₂) ∨
          (adj p r₂ ∧ adj q r₂ ∧ ¬ adj p r₁ ∧ ¬ adj q r₁) := by
        intro p q p' q' hpq hpp' hpq' hqp' hqq' hp'q' _ h2 hR'
        have h1' := (hR' r₁).1 (by simp [R])
        have h2' := (hR' r₂).1 (by simp [R])
        by_cases hp1 : adj p r₁
        · have hq2 : ¬ adj q r₂ := fun hq2 =>
            hnom' p r₁ p' q' q r₂ hp1 h2 hq2 ⟨h1'.1.symm, hpp', hpq', hpq, h2'.1.symm,
              h1'.2.2.1, h1'.2.2.2, h1'.2.1, hr12,
              hp'q', hqp'.symm, h2'.2.2.1.symm, hqq'.symm, h2'.2.2.2.symm, h2'.2.1.symm⟩
          by_cases hq1 : adj q r₁
          · have hp2 : ¬ adj p r₂ := fun hp2 =>
              hnom' p r₂ p' q' q r₁ hp2 h2 hq1 ⟨h2'.1.symm, hpp', hpq', hpq, h1'.1.symm,
                h2'.2.2.1, h2'.2.2.2, h2'.2.1, hr12.symm,
                hp'q', hqp'.symm, h1'.2.2.1.symm, hqq'.symm, h1'.2.2.2.symm, h1'.2.1.symm⟩
            exact Or.inr (Or.inr (Or.inl ⟨hp1, hq1, hp2, hq2⟩))
          · exact Or.inr (Or.inl ⟨hq1, hq2⟩)
        · by_cases hp2 : adj p r₂
          · have hq1 : ¬ adj q r₁ := fun hq1 =>
              hnom' p r₂ p' q' q r₁ hp2 h2 hq1 ⟨h2'.1.symm, hpp', hpq', hpq, h1'.1.symm,
                h2'.2.2.1, h2'.2.2.2, h2'.2.1, hr12.symm,
                hp'q', hqp'.symm, h1'.2.2.1.symm, hqq'.symm, h1'.2.2.2.symm, h1'.2.1.symm⟩
            by_cases hq2 : adj q r₂
            · exact Or.inr (Or.inr (Or.inr ⟨hp2, hq2, hp1, hq1⟩))
            · exact Or.inr (Or.inl ⟨hq1, hq2⟩)
          · exact Or.inl ⟨hp1, hp2⟩
      have hboth_miss : ∀ u v w t : Fin 6,
          u ≠ v → u ≠ w → u ≠ t → v ≠ w → v ≠ t → w ≠ t →
          adj u v → adj w t →
          (∀ z : Fin 6, z ∈ R ↔ z ≠ u ∧ z ≠ v ∧ z ≠ w ∧ z ≠ t) →
          (¬ adj u r₁ ∧ ¬ adj u r₂) → (¬ adj w r₁ ∧ ¬ adj w r₂) →
          (∃ u₁ u₂ : Fin 6, u₁ ≠ u₂ ∧ ∀ x y, adj x y → x = u₁ ∨ x = u₂ ∨ y = u₁ ∨ y = u₂) ∨
          (∃ u₀ : Fin 6, ∃ I : Finset (Fin 6), I.card = 2 ∧ u₀ ∉ I ∧ ∀ x ∈ I, ∀ y, adj x y → y = u₀) ∨
          (∃ x : Fin 6, ∀ z, ¬ adj x z) := by
        intro u v w t huv huw hut hvw hvt hwt _ _ hR' huR hwR
        have h1' := (hR' r₁).1 (by simp [R])
        have h2' := (hR' r₂).1 (by simp [R])
        have hdecomp : ∀ z : Fin 6, z = u ∨ z = v ∨ z = w ∨ z = t ∨ z = r₁ ∨ z = r₂ := by
          intro z; by_contra hc; push Not at hc
          have h := (hR' z).2 ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
          simp only [R, Finset.mem_insert, Finset.mem_singleton] at h
          exact h.elim hc.2.2.2.2.1 hc.2.2.2.2.2
        by_cases huw_e : adj u w
        · by_cases hv1 : adj v r₁
          · by_cases ht2 : adj t r₂
            · exact (hnom' u w v r₁ t r₂ huw_e hv1 ht2 (by
                refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
                  first | exact huv | exact huv.symm | exact huw | exact huw.symm | exact hut | exact hut.symm
                        | exact hvw | exact hvw.symm | exact hvt | exact hvt.symm | exact hwt | exact hwt.symm
                        | exact hr12 | exact hr12.symm
                        | exact h1'.1 | exact h1'.1.symm | exact h1'.2.1 | exact h1'.2.1.symm
                        | exact h1'.2.2.1 | exact h1'.2.2.1.symm | exact h1'.2.2.2 | exact h1'.2.2.2.symm
                        | exact h2'.1 | exact h2'.1.symm | exact h2'.2.1 | exact h2'.2.1.symm
                        | exact h2'.2.2.1 | exact h2'.2.2.1.symm | exact h2'.2.2.2 | exact h2'.2.2.2.symm)).elim
            · by_cases hv2 : adj v r₂
              · have ht1 : ¬ adj t r₁ := fun ht1 =>
                  hnom' u w v r₂ t r₁ huw_e hv2 ht1 (by
                    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
                      first | exact huv | exact huv.symm | exact huw | exact huw.symm | exact hut | exact hut.symm
                            | exact hvw | exact hvw.symm | exact hvt | exact hvt.symm | exact hwt | exact hwt.symm
                            | exact hr12 | exact hr12.symm
                            | exact h1'.1 | exact h1'.1.symm | exact h1'.2.1 | exact h1'.2.1.symm
                            | exact h1'.2.2.1 | exact h1'.2.2.1.symm | exact h1'.2.2.2 | exact h1'.2.2.2.symm
                            | exact h2'.1 | exact h2'.1.symm | exact h2'.2.1 | exact h2'.2.1.symm
                            | exact h2'.2.2.1 | exact h2'.2.2.1.symm | exact h2'.2.2.2 | exact h2'.2.2.2.symm)
                right; left
                refine ⟨v, {r₁, r₂}, by simp [hr12], by simp [h1'.2.1.symm, h2'.2.1.symm], ?_⟩
                intro x hx y hxy
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                by_contra hyv
                rcases hx with hx | hx <;> rcases hdecomp y with hy | hy | hy | hy | hy | hy
                all_goals (rw [hx, hy] at hxy)
                · exact huR.1 (hsymm _ _ hxy)
                · exact hyv hy
                · exact hwR.1 (hsymm _ _ hxy)
                · exact ht1 (hsymm _ _ hxy)
                · exact hirr r₁ hxy
                · exact hR_no hxy
                · exact huR.2 (hsymm _ _ hxy)
                · exact hyv hy
                · exact hwR.2 (hsymm _ _ hxy)
                · exact ht2 (hsymm _ _ hxy)
                · exact hR_no (hsymm _ _ hxy)
                · exact hirr r₂ hxy
              · right; right
                refine ⟨r₂, fun z hz => ?_⟩
                rcases hdecomp z with h | h | h | h | h | h <;> rw [h] at hz
                · exact huR.2 (hsymm _ _ hz)
                · exact hv2 (hsymm _ _ hz)
                · exact hwR.2 (hsymm _ _ hz)
                · exact ht2 (hsymm _ _ hz)
                · exact hR_no (hsymm _ _ hz)
                · exact hirr r₂ hz
          · by_cases hv2 : adj v r₂
            · have ht1 : ¬ adj t r₁ := fun ht1 =>
                hnom' u w v r₂ t r₁ huw_e hv2 ht1 (by
                  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
                    first | exact huv | exact huv.symm | exact huw | exact huw.symm | exact hut | exact hut.symm
                          | exact hvw | exact hvw.symm | exact hvt | exact hvt.symm | exact hwt | exact hwt.symm
                          | exact hr12 | exact hr12.symm
                          | exact h1'.1 | exact h1'.1.symm | exact h1'.2.1 | exact h1'.2.1.symm
                          | exact h1'.2.2.1 | exact h1'.2.2.1.symm | exact h1'.2.2.2 | exact h1'.2.2.2.symm
                          | exact h2'.1 | exact h2'.1.symm | exact h2'.2.1 | exact h2'.2.1.symm
                          | exact h2'.2.2.1 | exact h2'.2.2.1.symm | exact h2'.2.2.2 | exact h2'.2.2.2.symm)
              right; right
              refine ⟨r₁, fun z hz => ?_⟩
              rcases hdecomp z with h | h | h | h | h | h <;> rw [h] at hz
              · exact huR.1 (hsymm _ _ hz)
              · exact hv1 (hsymm _ _ hz)
              · exact hwR.1 (hsymm _ _ hz)
              · exact ht1 (hsymm _ _ hz)
              · exact hirr r₁ hz
              · exact hR_no hz
            · right; left
              refine ⟨t, {r₁, r₂}, by simp [hr12], by simp [h1'.2.2.2.symm, h2'.2.2.2.symm], ?_⟩
              intro x hx y hxy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              by_contra hyt
              rcases hx with hx | hx <;> rcases hdecomp y with hy | hy | hy | hy | hy | hy
              all_goals (rw [hx, hy] at hxy)
              · exact huR.1 (hsymm _ _ hxy)
              · exact hv1 (hsymm _ _ hxy)
              · exact hwR.1 (hsymm _ _ hxy)
              · exact hyt hy
              · exact hirr r₁ hxy
              · exact hR_no hxy
              · exact huR.2 (hsymm _ _ hxy)
              · exact hv2 (hsymm _ _ hxy)
              · exact hwR.2 (hsymm _ _ hxy)
              · exact hyt hy
              · exact hR_no (hsymm _ _ hxy)
              · exact hirr r₂ hxy
        · left
          refine ⟨v, t, hvt, fun x y hxy => ?_⟩
          by_contra hc; push Not at hc
          rcases hdecomp x with hx | hx | hx | hx | hx | hx <;>
          rcases hdecomp y with hy | hy | hy | hy | hy | hy
          all_goals first
            | exact hc.1 hx | exact hc.2.1 hx | exact hc.2.2.1 hy | exact hc.2.2.2 hy
            | (rw [hx, hy] at hxy; first
                | exact hirr _ hxy | exact huw_e hxy | exact huw_e (hsymm _ _ hxy)
                | exact huR.1 hxy | exact huR.2 hxy
                | exact huR.1 (hsymm _ _ hxy) | exact huR.2 (hsymm _ _ hxy)
                | exact hwR.1 hxy | exact hwR.2 hxy
                | exact hwR.1 (hsymm _ _ hxy) | exact hwR.2 (hsymm _ _ hxy)
                | exact hR_no hxy | exact hR_no (hsymm _ _ hxy))
      have hone_miss : ∀ p q w t x y : Fin 6,
          p ≠ q → p ≠ w → p ≠ t → q ≠ w → q ≠ t → w ≠ t →
          x ≠ y → x ≠ p → x ≠ q → x ≠ w → x ≠ t →
          y ≠ p → y ≠ q → y ≠ w → y ≠ t →
          adj p q → adj w t → adj p x → adj q x →
          ¬ adj p y → ¬ adj q y → ¬ adj w x → ¬ adj w y → ¬ adj x y →
          (∀ z : Fin 6, z = p ∨ z = q ∨ z = w ∨ z = t ∨ z = x ∨ z = y) →
          (∃ u₀ : Fin 6, ∃ I : Finset (Fin 6), I.card = 2 ∧ u₀ ∉ I ∧ ∀ s ∈ I, ∀ z, adj s z → z = u₀) ∨
          (∃ s : Fin 6, ∀ z, ¬ adj s z) := by
        intro p q w t x y hpq hpw hpt hqw hqt hwt hxy hxp hxq hxw hxt hyp hyq hyw hyt
          _ _ hpx hqx hpy hqy hwx hwy hxy_no hdec
        by_cases hty : adj t y
        · have hpw_no : ¬ adj p w := fun h =>
            hnom' p w q x t y h hqx hty (by
              refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
                first | exact hpq | exact hpq.symm | exact hpw | exact hpw.symm | exact hpt | exact hpt.symm
                      | exact hqw | exact hqw.symm | exact hqt | exact hqt.symm | exact hwt | exact hwt.symm
                      | exact hxy | exact hxy.symm | exact hxp | exact hxp.symm | exact hxq | exact hxq.symm
                      | exact hxw | exact hxw.symm | exact hxt | exact hxt.symm | exact hyp | exact hyp.symm
                      | exact hyq | exact hyq.symm | exact hyw | exact hyw.symm | exact hyt | exact hyt.symm)
          have hqw_no : ¬ adj q w := fun h =>
            hnom' q w p x t y h hpx hty (by
              refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
                first | exact hpq | exact hpq.symm | exact hpw | exact hpw.symm | exact hpt | exact hpt.symm
                      | exact hqw | exact hqw.symm | exact hqt | exact hqt.symm | exact hwt | exact hwt.symm
                      | exact hxy | exact hxy.symm | exact hxp | exact hxp.symm | exact hxq | exact hxq.symm
                      | exact hxw | exact hxw.symm | exact hxt | exact hxt.symm | exact hyp | exact hyp.symm
                      | exact hyq | exact hyq.symm | exact hyw | exact hyw.symm | exact hyt | exact hyt.symm)
          left
          refine ⟨t, {w, y}, by simp [hyw.symm], by simp [hwt.symm, hyt.symm], ?_⟩
          intro s hs z hsz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          by_contra hzt
          rcases hs with hs | hs <;> rcases hdec z with hz | hz | hz | hz | hz | hz
          all_goals (rw [hs, hz] at hsz)
          · exact hpw_no (hsymm _ _ hsz)
          · exact hqw_no (hsymm _ _ hsz)
          · exact hirr w hsz
          · exact hzt hz
          · exact hwx hsz
          · exact hwy hsz
          · exact hpy (hsymm _ _ hsz)
          · exact hqy (hsymm _ _ hsz)
          · exact hwy (hsymm _ _ hsz)
          · exact hzt hz
          · exact hxy_no (hsymm _ _ hsz)
          · exact hirr y hsz
        · right
          refine ⟨y, fun z hz => ?_⟩
          rcases hdec z with h | h | h | h | h | h <;> rw [h] at hz
          · exact hpy (hsymm _ _ hz)
          · exact hqy (hsymm _ _ hz)
          · exact hwy (hsymm _ _ hz)
          · exact hty (hsymm _ _ hz)
          · exact hxy_no (hsymm _ _ hz)
          · exact hirr y hz
      have htri : ∀ p q x w t y : Fin 6,
          p ≠ q → p ≠ w → p ≠ t → q ≠ w → q ≠ t → w ≠ t →
          x ≠ y → x ≠ p → x ≠ q → x ≠ w → x ≠ t →
          y ≠ p → y ≠ q → y ≠ w → y ≠ t →
          adj p x → adj q x → adj w y → adj t y →
          ¬ adj p y → ¬ adj q y → ¬ adj w x → ¬ adj t x → ¬ adj x y →
          ∃ T U : Finset (Fin 6), T.card = 3 ∧ U.card = 3 ∧ Disjoint T U ∧
            ∀ u ∈ T, ∀ v ∈ U, ¬ adj u v := by
        intro p q x w t y hpq hpw hpt hqw hqt hwt hxy hxp hxq hxw hxt hyp hyq hyw hyt
          hpx hqx hwy hty hpy hqy hwx htx hxy_no
        refine ⟨{p, q, x}, {w, t, y}, by simp [hpq, hxp.symm, hxq.symm],
          by simp [hwt, hyw.symm, hyt.symm], ?_, ?_⟩
        · rw [Finset.disjoint_left]; intro z h1 h2
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
            (have heq := h1.symm.trans h2; first
              | exact hpw heq | exact hpt heq | exact hyp heq.symm
              | exact hqw heq | exact hqt heq | exact hyq heq.symm
              | exact hxw heq | exact hxt heq | exact hxy heq)
        · intro u hu v hv huv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;> rw [hu, hv] at huv
          · exact hnom' p w q x t y huv hqx hty (by
              refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
                first | exact hpq | exact hpq.symm | exact hpw | exact hpw.symm | exact hpt | exact hpt.symm
                      | exact hqw | exact hqw.symm | exact hqt | exact hqt.symm | exact hwt | exact hwt.symm
                      | exact hxy | exact hxy.symm | exact hxp | exact hxp.symm | exact hxq | exact hxq.symm
                      | exact hxw | exact hxw.symm | exact hxt | exact hxt.symm | exact hyp | exact hyp.symm
                      | exact hyq | exact hyq.symm | exact hyw | exact hyw.symm | exact hyt | exact hyt.symm)
          · exact hnom' p t q x w y huv hqx hwy (by
              refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
                first | exact hpq | exact hpq.symm | exact hpw | exact hpw.symm | exact hpt | exact hpt.symm
                      | exact hqw | exact hqw.symm | exact hqt | exact hqt.symm | exact hwt | exact hwt.symm
                      | exact hxy | exact hxy.symm | exact hxp | exact hxp.symm | exact hxq | exact hxq.symm
                      | exact hxw | exact hxw.symm | exact hxt | exact hxt.symm | exact hyp | exact hyp.symm
                      | exact hyq | exact hyq.symm | exact hyw | exact hyw.symm | exact hyt | exact hyt.symm)
          · exact hpy huv
          · exact hnom' q w p x t y huv hpx hty (by
              refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
                first | exact hpq | exact hpq.symm | exact hpw | exact hpw.symm | exact hpt | exact hpt.symm
                      | exact hqw | exact hqw.symm | exact hqt | exact hqt.symm | exact hwt | exact hwt.symm
                      | exact hxy | exact hxy.symm | exact hxp | exact hxp.symm | exact hxq | exact hxq.symm
                      | exact hxw | exact hxw.symm | exact hxt | exact hxt.symm | exact hyp | exact hyp.symm
                      | exact hyq | exact hyq.symm | exact hyw | exact hyw.symm | exact hyt | exact hyt.symm)
          · exact hnom' q t p x w y huv hpx hwy (by
              refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
                first | exact hpq | exact hpq.symm | exact hpw | exact hpw.symm | exact hpt | exact hpt.symm
                      | exact hqw | exact hqw.symm | exact hqt | exact hqt.symm | exact hwt | exact hwt.symm
                      | exact hxy | exact hxy.symm | exact hxp | exact hxp.symm | exact hxq | exact hxq.symm
                      | exact hxw | exact hxw.symm | exact hxt | exact hxt.symm | exact hyp | exact hyp.symm
                      | exact hyq | exact hyq.symm | exact hyw | exact hyw.symm | exact hyt | exact hyt.symm)
          · exact hqy huv
          · exact hwx (hsymm _ _ huv)
          · exact htx (hsymm _ _ huv)
          · exact hxy_no huv
      have hdec_ab : ∀ z : Fin 6, z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = r₁ ∨ z = r₂ := by
        intro z; by_contra hc; push Not at hc
        have h := (hmemR z).2 ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
        simp only [R, Finset.mem_insert, Finset.mem_singleton] at h
        exact h.elim hc.2.2.2.2.1 hc.2.2.2.2.2
      have hR_cd : ∀ z : Fin 6, z ∈ R ↔ z ≠ c ∧ z ≠ d ∧ z ≠ a ∧ z ≠ b := by
        intro z; rw [hmemR]; tauto
      have hAB := pair_dich a b c d hab hca.symm hda.symm hcb.symm hdb.symm hcd hab_e hcd_e hmemR
      have hCD := pair_dich c d a b hcd hca hcb hda hdb hab hcd_e hab_e hR_cd
      rcases hAB with haR | hbR | ⟨ha1, hb1, ha2, hb2⟩ | ⟨ha2, hb2, ha1, hb1⟩ <;>
      rcases hCD with hcR | hdR | ⟨hc1, hd1, hc2, hd2⟩ | ⟨hc2, hd2, hc1, hd1⟩
      · rcases hboth_miss a b c d hab hca.symm hda.symm hcb.symm hdb.symm hcd hab_e hcd_e hmemR haR hcR with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · rcases hboth_miss a b d c hab hda.symm hca.symm hdb.symm hcb.symm hcd.symm hab_e (hsymm c d hcd_e)
          (fun z => by rw [hmemR]; tauto) haR hdR with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · rcases hone_miss c d a b r₁ r₂ hcd hca hcb hda hdb hab hr12 hr1.2.2.1 hr1.2.2.2 hr1.1 hr1.2.1
          hr2.2.2.1 hr2.2.2.2 hr2.1 hr2.2.1 hcd_e hab_e hc1 hd1 hc2 hd2 haR.1 haR.2 hR_no
          (fun z => by have := hdec_ab z; tauto) with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · rcases hone_miss c d a b r₂ r₁ hcd hca hcb hda hdb hab hr12.symm hr2.2.2.1 hr2.2.2.2 hr2.1 hr2.2.1
          hr1.2.2.1 hr1.2.2.2 hr1.1 hr1.2.1 hcd_e hab_e hc2 hd2 hc1 hd1 haR.2 haR.1 (fun h => hR_no (hsymm r₂ r₁ h))
          (fun z => by have := hdec_ab z; tauto) with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · rcases hboth_miss b a c d hab.symm hcb.symm hdb.symm hca.symm hda.symm hcd (hsymm a b hab_e) hcd_e
          (fun z => by rw [hmemR]; tauto) hbR hcR with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · rcases hboth_miss b a d c hab.symm hdb.symm hcb.symm hda.symm hca.symm hcd.symm (hsymm a b hab_e) (hsymm c d hcd_e)
          (fun z => by rw [hmemR]; tauto) hbR hdR with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · rcases hone_miss c d b a r₁ r₂ hcd hcb hca hdb hda hab.symm hr12 hr1.2.2.1 hr1.2.2.2 hr1.2.1 hr1.1
          hr2.2.2.1 hr2.2.2.2 hr2.2.1 hr2.1 hcd_e (hsymm a b hab_e) hc1 hd1 hc2 hd2 hbR.1 hbR.2 hR_no
          (fun z => by have := hdec_ab z; tauto) with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · rcases hone_miss c d b a r₂ r₁ hcd hcb hca hdb hda hab.symm hr12.symm hr2.2.2.1 hr2.2.2.2 hr2.2.1 hr2.1
          hr1.2.2.1 hr1.2.2.2 hr1.2.1 hr1.1 hcd_e (hsymm a b hab_e) hc2 hd2 hc1 hd1 hbR.2 hbR.1 (fun h => hR_no (hsymm r₂ r₁ h))
          (fun z => by have := hdec_ab z; tauto) with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · rcases hone_miss a b c d r₁ r₂ hab hca.symm hda.symm hcb.symm hdb.symm hcd hr12 hr1.1 hr1.2.1 hr1.2.2.1 hr1.2.2.2
          hr2.1 hr2.2.1 hr2.2.2.1 hr2.2.2.2 hab_e hcd_e ha1 hb1 ha2 hb2 hcR.1 hcR.2 hR_no hdec_ab with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · rcases hone_miss a b d c r₁ r₂ hab hda.symm hca.symm hdb.symm hcb.symm hcd.symm hr12 hr1.1 hr1.2.1 hr1.2.2.2 hr1.2.2.1
          hr2.1 hr2.2.1 hr2.2.2.2 hr2.2.2.1 hab_e (hsymm c d hcd_e) ha1 hb1 ha2 hb2 hdR.1 hdR.2 hR_no
          (fun z => by have := hdec_ab z; tauto) with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · right; right; left
        refine ⟨r₂, fun z hz => ?_⟩
        rcases hdec_ab z with h | h | h | h | h | h <;> rw [h] at hz
        · exact ha2 (hsymm r₂ a hz)
        · exact hb2 (hsymm r₂ b hz)
        · exact hc2 (hsymm r₂ c hz)
        · exact hd2 (hsymm r₂ d hz)
        · exact hR_no (hsymm r₂ r₁ hz)
        · exact hirr r₂ hz
      · exact Or.inr (Or.inr (Or.inr (htri a b r₁ c d r₂ hab hca.symm hda.symm hcb.symm hdb.symm hcd hr12
          hr1.1 hr1.2.1 hr1.2.2.1 hr1.2.2.2 hr2.1 hr2.2.1 hr2.2.2.1 hr2.2.2.2
          ha1 hb1 hc2 hd2 ha2 hb2 hc1 hd1 hR_no)))
      · rcases hone_miss a b c d r₂ r₁ hab hca.symm hda.symm hcb.symm hdb.symm hcd hr12.symm hr2.1 hr2.2.1 hr2.2.2.1 hr2.2.2.2
          hr1.1 hr1.2.1 hr1.2.2.1 hr1.2.2.2 hab_e hcd_e ha2 hb2 ha1 hb1 hcR.2 hcR.1 (fun h => hR_no (hsymm r₂ r₁ h))
          (fun z => by have := hdec_ab z; tauto) with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · rcases hone_miss a b d c r₂ r₁ hab hda.symm hca.symm hdb.symm hcb.symm hcd.symm hr12.symm hr2.1 hr2.2.1 hr2.2.2.2 hr2.2.2.1
          hr1.1 hr1.2.1 hr1.2.2.2 hr1.2.2.1 hab_e (hsymm c d hcd_e) ha2 hb2 ha1 hb1 hdR.2 hdR.1 (fun h => hR_no (hsymm r₂ r₁ h))
          (fun z => by have := hdec_ab z; tauto) with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (htri a b r₂ c d r₁ hab hca.symm hda.symm hcb.symm hdb.symm hcd hr12.symm
          hr2.1 hr2.2.1 hr2.2.2.1 hr2.2.2.2 hr1.1 hr1.2.1 hr1.2.2.1 hr1.2.2.2
          ha2 hb2 hc1 hd1 ha1 hb1 hc2 hd2 (fun h => hR_no (hsymm r₂ r₁ h)))))
      · right; right; left
        refine ⟨r₁, fun z hz => ?_⟩
        rcases hdec_ab z with h | h | h | h | h | h <;> rw [h] at hz
        · exact ha1 (hsymm r₁ a hz)
        · exact hb1 (hsymm r₁ b hz)
        · exact hc1 (hsymm r₁ c hz)
        · exact hd1 (hsymm r₁ d hz)
        · exact hirr r₁ hz
        · exact hR_no hz
    · push Not at hE2
      left
      refine ⟨a, b, hab, ?_⟩
      intro x y hxy
      by_contra hc; push Not at hc
      exact hE2 x y hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hxy
  · push Not at hE1
    exact Or.inr (Or.inr (Or.inl ⟨0, hE1 0⟩))

private theorem triangle_reg10_eq_5 (e : Fin 6 → Fin 6 → ℕ) (T : Finset (Fin 6))
    (hT : T.card = 3) (hdeg : ∀ j ∈ T, ∑ k ∈ T.erase j, e j k = 10)
    (hsym : ∀ i j, e i j = e j i) :
    ∀ i ∈ T, ∀ j ∈ T, i ≠ j → e i j = 5 := by
  obtain ⟨t₀, t₁, t₂, h01, h02, h12, hEq⟩ := Finset.card_eq_three.1 hT
  have d0 := hdeg t₀ (by rw [hEq]; simp)
  have d1 := hdeg t₁ (by rw [hEq]; simp)
  have d2 := hdeg t₂ (by rw [hEq]; simp)
  have e0 : T.erase t₀ = {t₁, t₂} := by
    rw [hEq]; ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl⟩
      · exact absurd rfl hne
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨h01.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨h02.symm, Or.inr (Or.inr rfl)⟩
  have e1 : T.erase t₁ = {t₀, t₂} := by
    rw [hEq]; ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact absurd rfl hne
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨h01, Or.inl rfl⟩
      · exact ⟨h12.symm, Or.inr (Or.inr rfl)⟩
  have e2 : T.erase t₂ = {t₀, t₁} := by
    rw [hEq]; ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hne
    · rintro (rfl | rfl)
      · exact ⟨h02, Or.inl rfl⟩
      · exact ⟨h12, Or.inr (Or.inl rfl)⟩
  rw [e0, Finset.sum_pair h12] at d0
  rw [e1, Finset.sum_pair h02] at d1
  rw [e2, Finset.sum_pair h01] at d2
  have s10 := hsym t₁ t₀; have s20 := hsym t₂ t₀; have s21 := hsym t₂ t₁
  have h01_5 : e t₀ t₁ = 5 := by omega
  have h02_5 : e t₀ t₂ = 5 := by omega
  have h12_5 : e t₁ t₂ = 5 := by omega
  intro i hi j hj hij
  rw [hEq] at hi hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  · exact absurd rfl hij
  · exact h01_5
  · exact h02_5
  · rw [s10]; exact h01_5
  · exact absurd rfl hij
  · exact h12_5
  · rw [s20]; exact h02_5
  · rw [s21]; exact h12_5
  · exact absurd rfl hij

/-- Unique canonical structure of any `(30, 20, 3)`-covering with `6` blocks: `K_3 ⊔ K_3 × 5`. -/
theorem link_30_20_3_6_unique {α : Type*} [DecidableEq α]
    (V' : Finset α) (hV' : V'.card = 30)
    (L : Fin 6 → Finset α) (hcov : IsCovering V' 20 3 univ L) :
    ∃ (G : Fin 6 → Finset α) (t : Fin 3 → Fin 6) (u : Fin 3 → Fin 6),
      (∀ g, G g ⊆ V' ∧ (G g).card = 5) ∧
      (∀ g₁ g₂, g₁ ≠ g₂ → Disjoint (G g₁) (G g₂)) ∧
      univ.biUnion G = V' ∧
      Function.Injective t ∧ Function.Injective u ∧ (∀ i j, t i ≠ u j) ∧
      (∀ q ∈ G 0, ∀ j : Fin 6, q ∉ L j ↔ j = t 0 ∨ j = t 1) ∧
      (∀ q ∈ G 1, ∀ j : Fin 6, q ∉ L j ↔ j = t 0 ∨ j = t 2) ∧
      (∀ q ∈ G 2, ∀ j : Fin 6, q ∉ L j ↔ j = t 1 ∨ j = t 2) ∧
      (∀ q ∈ G 3, ∀ j : Fin 6, q ∉ L j ↔ j = u 0 ∨ j = u 1) ∧
      (∀ q ∈ G 4, ∀ j : Fin 6, q ∉ L j ↔ j = u 0 ∨ j = u 2) ∧
      (∀ q ∈ G 5, ∀ j : Fin 6, q ∉ L j ↔ j = u 1 ∨ j = u 2) := by
  classical
  let miss : α → Finset (Fin 6) := fun q => univ.filter fun j : Fin 6 => q ∉ L j
  have hmiss_le : ∀ q ∈ V', (miss q).card ≤ 2 := by
    intro q hq
    have hdeg := link_covering hcov hq
    have hVq : (V'.erase q).card = 29 := by rw [Finset.card_erase_of_mem hq, hV']
    have h4 := lb_29_19_2 hVq hdeg
    have hpart : (univ.filter fun j : Fin 6 => q ∈ L j).card + (miss q).card = 6 := by
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin 6))) (p := fun j => q ∈ L j)
      simpa [miss] using this
    omega
  have hcol_miss : ∀ j : Fin 6, (V'.filter fun q => j ∈ miss q).card = 10 := by
    intro j
    have hpart : (V'.filter fun q => q ∈ L j).card + (V'.filter fun q => q ∉ L j).card = 30 := by
      rw [Finset.card_filter_add_card_filter_not, hV']
    have hL : V'.filter (fun q => q ∈ L j) = L j := by
      ext q; simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨(hcov.1 j (mem_univ j)).1 h, h⟩⟩
    rw [hL, (hcov.1 j (mem_univ j)).2] at hpart
    have hEq : V'.filter (fun q => j ∈ miss q) = V'.filter (fun q => q ∉ L j) := by
      ext q; simp [miss]
    rw [hEq]; omega
  have hsum_miss : ∑ q ∈ V', (miss q).card = 60 := by
    simp only [miss, Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ j : Fin 6, ∑ q ∈ V', (if q ∉ L j then (1 : ℕ) else 0) = 10 := by
      intro j; rw [← Finset.card_filter]
      have hEq : V'.filter (fun q => j ∈ miss q) = V'.filter (fun q => q ∉ L j) := by ext q; simp [miss]
      rw [← hEq]; exact hcol_miss j
    rw [Finset.sum_congr rfl fun j _ => this j]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hmiss_eq2 : ∀ q ∈ V', (miss q).card = 2 := by
    by_contra hno; push Not at hno
    obtain ⟨q₀, hq₀V, hq₀ne⟩ := hno
    have hlt : ∑ q ∈ V', (miss q).card < ∑ _q ∈ V', 2 :=
      Finset.sum_lt_sum hmiss_le ⟨q₀, hq₀V, lt_of_le_of_ne (hmiss_le q₀ hq₀V) hq₀ne⟩
    simp [hV'] at hlt; omega
  let e : Fin 6 → Fin 6 → ℕ := fun i j => if i = j then 0 else (V'.filter fun q => miss q = {i, j}).card
  have he_sym : ∀ i j, e i j = e j i := by
    intro i j; by_cases h : i = j
    · subst h; simp [e]
    · simp only [e, h, Ne.symm h, ↓reduceIte]; congr 1; ext q; simp [Finset.pair_comm]
  have hdeg_eq : ∀ j : Fin 6, ∑ k ∈ univ.erase j, e j k = 10 := by
    intro j
    have hS : V'.filter (fun q => j ∈ miss q) =
        (univ.erase j).biUnion (fun k => V'.filter fun q => miss q = {j, k}) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨hq, hj⟩
        have h1' : ((miss q).erase j).card = 1 := by rw [Finset.card_erase_of_mem hj, hmiss_eq2 q hq]
        obtain ⟨k, hk⟩ := Finset.card_eq_one.1 h1'
        have hkj : k ≠ j := (Finset.mem_erase.1 (by rw [hk]; simp)).1
        refine ⟨k, hkj, hq, ?_⟩
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          by_cases hxj : x = j; · exact Or.inl hxj
          have : x ∈ (miss q).erase j := Finset.mem_erase.2 ⟨hxj, hx⟩
          rw [hk, Finset.mem_singleton] at this; exact Or.inr this
        · rintro (rfl | rfl)
          · exact hj
          · exact (Finset.mem_erase.1 (by rw [hk]; simp)).2
      · rintro ⟨k, _, hq, hm⟩; exact ⟨hq, by simp [hm]⟩
    have hdisj_bi : Set.PairwiseDisjoint (↑(univ.erase j))
        (fun k => V'.filter fun q => miss q = {j, k}) := by
      intro k₁ hk₁ k₂ hk₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro q h1 h2
      have hm1 := (Finset.mem_filter.1 h1).2
      have hm2 := (Finset.mem_filter.1 h2).2
      have : k₁ ∈ ({j, k₂} : Finset (Fin 6)) := by rw [hm2.symm.trans hm1]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact (Finset.mem_erase.1 (Finset.mem_coe.1 hk₁)).1 rfl
      · exact hne rfl
    have hc := congrArg Finset.card hS
    rw [hcol_miss j, Finset.card_biUnion hdisj_bi] at hc
    rw [show ∑ k ∈ univ.erase j, e j k = ∑ k ∈ univ.erase j, (V'.filter fun q => miss q = {j, k}).card from
      Finset.sum_congr rfl fun k hk => by simp [e, (Finset.mem_erase.1 hk).1.symm]]
    exact hc.symm
  let adj : Fin 6 → Fin 6 → Prop := fun i j => i ≠ j ∧ 0 < e i j
  have hsymm : ∀ i j, adj i j → adj j i := fun i j ⟨hne, hp⟩ => ⟨hne.symm, by rw [he_sym]; exact hp⟩
  have hirr : ∀ i, ¬ adj i i := fun i ⟨h, _⟩ => h rfl
  have hnom : ∀ a b c d e' f : Fin 6,
      a ≠ b → a ≠ c → a ≠ d → a ≠ e' → a ≠ f →
      b ≠ c → b ≠ d → b ≠ e' → b ≠ f →
      c ≠ d → c ≠ e' → c ≠ f →
      d ≠ e' → d ≠ f → e' ≠ f →
      adj a b → adj c d → adj e' f → False := by
    intro a b c d e' f hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef h1 h2 h3
    have ex_pt : ∀ i j, adj i j → ∃ q ∈ V', miss q = {i, j} := by
      intro i j ⟨hne, hp⟩; simp only [e, hne, ↓reduceIte] at hp
      obtain ⟨q, hq⟩ := Finset.card_pos.1 hp
      exact ⟨q, (Finset.mem_filter.1 hq).1, (Finset.mem_filter.1 hq).2⟩
    obtain ⟨q1, hq1V, hq1m⟩ := ex_pt a b h1
    obtain ⟨q2, hq2V, hq2m⟩ := ex_pt c d h2
    obtain ⟨q3, hq3V, hq3m⟩ := ex_pt e' f h3
    let S : Finset α := {q1, q2, q3}
    have hSV : S ⊆ V' := by
      intro x hx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hSc : S.card = 3 := by
      have hne12 : q1 ≠ q2 := fun h => by
        have : a ∈ ({c, d} : Finset (Fin 6)) := by rw [← hq2m, ← h, hq1m]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this.elim hac had
      have hne13 : q1 ≠ q3 := fun h => by
        have : a ∈ ({e', f} : Finset (Fin 6)) := by rw [← hq3m, ← h, hq1m]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this.elim hae haf
      have hne23 : q2 ≠ q3 := fun h => by
        have : c ∈ ({e', f} : Finset (Fin 6)) := by rw [← hq3m, ← h, hq2m]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this.elim hce hcf
      simp [S, hne12, hne13, hne23]
    obtain ⟨j, _, hjS⟩ := hcov.2 S hSV hSc
    have hnot : ∀ x ∈ S, j ∉ miss x := fun x hx hm => (Finset.mem_filter.1 hm).2 (hjS hx)
    have hcard6 : ({a, b, c, d, e', f} : Finset (Fin 6)).card = 6 := by
      simp [hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef]
    have hEqU : ({a, b, c, d, e', f} : Finset (Fin 6)) = univ :=
      Finset.eq_univ_of_card _ (by simpa using hcard6)
    have hj_in : j ∈ ({a, b, c, d, e', f} : Finset (Fin 6)) := by rw [hEqU]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj_in
    rcases hj_in with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnot q1 (by simp [S]) (by simp [hq1m])
    · exact hnot q1 (by simp [S]) (by simp [hq1m])
    · exact hnot q2 (by simp [S]) (by simp [hq2m])
    · exact hnot q2 (by simp [S]) (by simp [hq2m])
    · exact hnot q3 (by simp [S]) (by simp [hq3m])
    · exact hnot q3 (by simp [S]) (by simp [hq3m])
  rcases no_three_matching_6 adj hsymm hirr hnom with
    ⟨u₁, u₂, hu12, hvc⟩ | ⟨u, I, hIc, huI, hI_only⟩ | ⟨x, hx_iso⟩ | ⟨T, U, hTc, hUc, hTU_disj, hTU_no⟩
  · let I := (univ.erase u₁).erase u₂
    have hIc : I.card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hu12.symm, mem_univ _⟩),
          Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hrow : ∀ x ∈ I, e x u₁ + e x u₂ = 10 := by
      intro x hx
      have hxu2 : x ≠ u₂ := (Finset.mem_erase.1 hx).1
      have hxu1 : x ≠ u₁ := (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1
      have hsub : ({u₁, u₂} : Finset (Fin 6)) ⊆ univ.erase x := by
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> exact Finset.mem_erase.2 ⟨by tauto, mem_univ _⟩
      have hsum_eq : ∑ k ∈ univ.erase x, e x k = e x u₁ + e x u₂ := by
        rw [← Finset.sum_subset hsub (fun k hk hnot => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          by_contra hnz
          rcases hvc x k ⟨(Finset.mem_erase.1 hk).1.symm, Nat.pos_of_ne_zero hnz⟩ with rfl|rfl|rfl|rfl <;> tauto),
          Finset.sum_pair hu12]
      rw [← hsum_eq]; exact hdeg_eq x
    have h40 : ∑ x ∈ I, (e x u₁ + e x u₂) = 40 := by rw [Finset.sum_congr rfl hrow]; simp [hIc]
    have h1 : ∑ x ∈ I, e x u₁ ≤ 10 := by
      calc ∑ x ∈ I, e x u₁ = ∑ x ∈ I, e u₁ x := Finset.sum_congr rfl fun x _ => he_sym x u₁
        _ ≤ ∑ x ∈ univ.erase u₁, e u₁ x :=
            Finset.sum_le_sum_of_subset fun x hx => Finset.mem_erase.2 ⟨(Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1, mem_univ _⟩
        _ = 10 := hdeg_eq u₁
    have h2 : ∑ x ∈ I, e x u₂ ≤ 10 := by
      calc ∑ x ∈ I, e x u₂ = ∑ x ∈ I, e u₂ x := Finset.sum_congr rfl fun x _ => he_sym x u₂
        _ ≤ ∑ x ∈ univ.erase u₂, e u₂ x :=
            Finset.sum_le_sum_of_subset fun x hx => Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hx).1, mem_univ _⟩
        _ = 10 := hdeg_eq u₂
    rw [Finset.sum_add_distrib] at h40; omega
  · have hrow : ∀ x ∈ I, e x u = 10 := by
      intro x hx
      have hxu : x ≠ u := fun h => huI (h ▸ hx)
      have hsub : ({u} : Finset (Fin 6)) ⊆ univ.erase x :=
        Finset.singleton_subset_iff.2 (Finset.mem_erase.2 ⟨hxu.symm, mem_univ _⟩)
      have hsum_eq : ∑ k ∈ univ.erase x, e x k = e x u := by
        rw [← Finset.sum_subset hsub (fun k hk hnot => by
          by_contra hnz
          exact (Finset.notMem_singleton.1 hnot) (hI_only x hx k ⟨(Finset.mem_erase.1 hk).1.symm, Nat.pos_of_ne_zero hnz⟩)),
          Finset.sum_singleton]
      rw [← hsum_eq]; exact hdeg_eq x
    have h20 : ∑ x ∈ I, e x u = 20 := by rw [Finset.sum_congr rfl hrow]; simp [hIc]
    have hle : ∑ x ∈ I, e x u ≤ 10 := by
      calc ∑ x ∈ I, e x u = ∑ x ∈ I, e u x := Finset.sum_congr rfl fun x _ => he_sym x u
        _ ≤ ∑ x ∈ univ.erase u, e u x :=
            Finset.sum_le_sum_of_subset fun x hx => Finset.mem_erase.2 ⟨fun h => huI (h ▸ hx), mem_univ _⟩
        _ = 10 := hdeg_eq u
    omega
  · have hzero : ∀ k ∈ univ.erase x, e x k = 0 := by
      intro k hk; by_contra hnz
      exact hx_iso k ⟨(Finset.mem_erase.1 hk).1.symm, Nat.pos_of_ne_zero hnz⟩
    have hd := hdeg_eq x; rw [Finset.sum_eq_zero hzero] at hd; omega
  · have hpart_u : ∀ z : Fin 6, z ∈ T ∨ z ∈ U := by
      have hEq : T ∪ U = univ := Finset.eq_univ_of_card _ (by
        rw [Finset.card_union_of_disjoint hTU_disj, hTc, hUc]; simp)
      intro z; have hz : z ∈ T ∪ U := by rw [hEq]; simp
      exact Finset.mem_union.1 hz
    have hT_deg : ∀ j ∈ T, ∑ k ∈ T.erase j, e j k = 10 := by
      intro j hj
      have hsub : T.erase j ⊆ univ.erase j := Finset.erase_subset_erase j (Finset.subset_univ T)
      rw [Finset.sum_subset hsub (fun k hk hnot => by
        have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
        rcases hpart_u k with hT | hU
        · exact absurd (Finset.mem_erase.2 ⟨hkj, hT⟩) hnot
        · by_contra hnz; exact hTU_no j hj k hU ⟨hkj.symm, Nat.pos_of_ne_zero hnz⟩)]
      exact hdeg_eq j
    have hU_deg : ∀ j ∈ U, ∑ k ∈ U.erase j, e j k = 10 := by
      intro j hj
      have hsub : U.erase j ⊆ univ.erase j := Finset.erase_subset_erase j (Finset.subset_univ U)
      rw [Finset.sum_subset hsub (fun k hk hnot => by
        have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
        rcases hpart_u k with hT | hU
        · by_contra hnz; exact hTU_no k hT j hj ⟨hkj, by rw [he_sym]; exact Nat.pos_of_ne_zero hnz⟩
        · exact absurd (Finset.mem_erase.2 ⟨hkj, hU⟩) hnot)]
      exact hdeg_eq j
    have hT_5 := triangle_reg10_eq_5 e T hTc hT_deg he_sym
    have hU_5 := triangle_reg10_eq_5 e U hUc hU_deg he_sym
    obtain ⟨t₀, t₁, t₂, ht01, ht02, ht12, hTeq⟩ := Finset.card_eq_three.1 hTc
    obtain ⟨u₀, u₁, u₂, hu01, hu02, hu12, hUeq⟩ := Finset.card_eq_three.1 hUc
    let t : Fin 3 → Fin 6 := fun i => match i with | 0 => t₀ | 1 => t₁ | 2 => t₂
    let u : Fin 3 → Fin 6 := fun i => match i with | 0 => u₀ | 1 => u₁ | 2 => u₂
    have ht_mem : ∀ i : Fin 3, t i ∈ T := by intro i; fin_cases i <;> rw [hTeq] <;> simp [t]
    have hu_mem : ∀ i : Fin 3, u i ∈ U := by intro i; fin_cases i <;> rw [hUeq] <;> simp [u]
    have ht_inj : Function.Injective t := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [t] at hij <;> first | rfl | exact absurd hij ht01 | exact absurd hij ht01.symm | exact absurd hij ht02 | exact absurd hij ht02.symm | exact absurd hij ht12 | exact absurd hij ht12.symm
    have hu_inj : Function.Injective u := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [u] at hij <;> first | rfl | exact absurd hij hu01 | exact absurd hij hu01.symm | exact absurd hij hu02 | exact absurd hij hu02.symm | exact absurd hij hu12 | exact absurd hij hu12.symm
    have htu_ne : ∀ i j, t i ≠ u j := fun i j h =>
      Finset.disjoint_left.1 hTU_disj (ht_mem i) (h ▸ hu_mem j)
    let gpair : Fin 6 → Finset (Fin 6) := fun g => match g with
      | 0 => {t 0, t 1} | 1 => {t 0, t 2} | 2 => {t 1, t 2}
      | 3 => {u 0, u 1} | 4 => {u 0, u 2} | 5 => {u 1, u 2}
    let G : Fin 6 → Finset α := fun g => V'.filter fun q => miss q = gpair g
    have hG_card : ∀ g : Fin 6, (G g).card = 5 := by
      intro g; fin_cases g
      · have := hT_5 (t 0) (ht_mem 0) (t 1) (ht_mem 1) ht01; simpa [e, t, ht01, G, gpair] using this
      · have := hT_5 (t 0) (ht_mem 0) (t 2) (ht_mem 2) ht02; simpa [e, t, ht02, G, gpair] using this
      · have := hT_5 (t 1) (ht_mem 1) (t 2) (ht_mem 2) ht12; simpa [e, t, ht12, G, gpair] using this
      · have := hU_5 (u 0) (hu_mem 0) (u 1) (hu_mem 1) hu01; simpa [e, u, hu01, G, gpair] using this
      · have := hU_5 (u 0) (hu_mem 0) (u 2) (hu_mem 2) hu02; simpa [e, u, hu02, G, gpair] using this
      · have := hU_5 (u 1) (hu_mem 1) (u 2) (hu_mem 2) hu12; simpa [e, u, hu12, G, gpair] using this
    have hgp_inj : Function.Injective gpair := by
      let emb : Fin 6 → Fin 6 := fun i =>
        if h : i.val < 3 then t ⟨i.val, h⟩ else u ⟨i.val - 3, by omega⟩
      have hemb_inj : Function.Injective emb := by
        intro i j h
        by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3 <;> simp only [emb, hi, hj, ↓reduceDIte] at h
        · have hv := congrArg Fin.val (ht_inj h); exact Fin.ext (by dsimp at hv; omega)
        · exact absurd h (htu_ne _ _)
        · exact absurd h.symm (htu_ne _ _)
        · have hv := congrArg Fin.val (hu_inj h); exact Fin.ext (by dsimp at hv; omega)
      let idx : Fin 6 → Fin 6 × Fin 6 := fun g => match g with
        | 0 => (0, 1) | 1 => (0, 2) | 2 => (1, 2)
        | 3 => (3, 4) | 4 => (3, 5) | 5 => (4, 5)
      have hgp_eq : ∀ g, gpair g = {emb (idx g).1, emb (idx g).2} := fun g => by
        fin_cases g <;> rfl
      have hpair_eq : ∀ i₁ i₂ j₁ j₂ : Fin 6, i₁ ≠ i₂ →
          ({emb i₁, emb i₂} : Finset (Fin 6)) = {emb j₁, emb j₂} →
          (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁) := by
        intro i₁ i₂ j₁ j₂ hne heq
        have h1 : emb i₁ ∈ ({emb j₁, emb j₂} : Finset (Fin 6)) := by rw [← heq]; simp
        have h2 : emb i₂ ∈ ({emb j₁, emb j₂} : Finset (Fin 6)) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (hemb_inj (h1.trans h2.symm)) hne
        · exact Or.inl ⟨hemb_inj h1, hemb_inj h2⟩
        · exact Or.inr ⟨hemb_inj h1, hemb_inj h2⟩
        · exact absurd (hemb_inj (h1.trans h2.symm)) hne
      intro g₁ g₂ h
      rw [hgp_eq g₁, hgp_eq g₂] at h
      have hne : (idx g₁).1 ≠ (idx g₁).2 := by fin_cases g₁ <;> decide
      have hres := hpair_eq _ _ _ _ hne h
      fin_cases g₁ <;> fin_cases g₂ <;> simp [idx] at hres ⊢
    have hG_disj : ∀ g₁ g₂, g₁ ≠ g₂ → Disjoint (G g₁) (G g₂) := by
      intro g₁ g₂ hne; rw [Finset.disjoint_left]; intro q h1 h2
      exact hne (hgp_inj ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2))
    have hunion : univ.biUnion G = V' := by
      refine Finset.eq_of_subset_of_card_le (Finset.biUnion_subset.2 fun g _ => Finset.filter_subset _ V') ?_
      rw [Finset.card_biUnion (fun g₁ _ g₂ _ hne => hG_disj g₁ g₂ hne), hV']
      rw [Finset.sum_congr rfl fun g _ => hG_card g]; simp
    refine ⟨G, t, u, fun g => ⟨Finset.filter_subset _ V', hG_card g⟩, hG_disj, hunion,
      ht_inj, hu_inj, htu_ne, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q hq j; have hm := (Finset.mem_filter.1 hq).2
      have : j ∈ miss q ↔ j = t 0 ∨ j = t 1 := by simp [hm, gpair]
      simpa [miss] using this
    · intro q hq j; have hm := (Finset.mem_filter.1 hq).2
      have : j ∈ miss q ↔ j = t 0 ∨ j = t 2 := by simp [hm, gpair]
      simpa [miss] using this
    · intro q hq j; have hm := (Finset.mem_filter.1 hq).2
      have : j ∈ miss q ↔ j = t 1 ∨ j = t 2 := by simp [hm, gpair]
      simpa [miss] using this
    · intro q hq j; have hm := (Finset.mem_filter.1 hq).2
      have : j ∈ miss q ↔ j = u 0 ∨ j = u 1 := by simp [hm, gpair]
      simpa [miss] using this
    · intro q hq j; have hm := (Finset.mem_filter.1 hq).2
      have : j ∈ miss q ↔ j = u 0 ∨ j = u 2 := by simp [hm, gpair]
      simpa [miss] using this
    · intro q hq j; have hm := (Finset.mem_filter.1 hq).2
      have : j ∈ miss q ↔ j = u 1 ∨ j = u 2 := by simp [hm, gpair]
      simpa [miss] using this

/-! ## Step 3: Class-wise Double-Lex Soundness for `30 × 4` free-block matrices -/

/-- 4-bit integer value of row `q` (column 0 is MSB, column 3 is LSB). -/
def rowVal (X : Fin 30 → Fin 4 → Bool) (q : Fin 30) : ℕ :=
  ∑ f : Fin 4, if X q f then 2 ^ (3 - f.val) else 0

/-- 30-bit integer value of column `f` (row 0 is MSB, row 29 is LSB). -/
def colVal (X : Fin 30 → Fin 4 → Bool) (f : Fin 4) : ℕ :=
  ∑ q : Fin 30, if X q f then 2 ^ (29 - q.val) else 0

/-- 120-bit row-major integer `Φ(X)` (row 0 in top 4 bits, row 29 in bottom 4 bits). -/
def score (X : Fin 30 → Fin 4 → Bool) : ℕ :=
  ∑ q : Fin 30, rowVal X q * 2 ^ (4 * (29 - q.val))

/-- Action of `(ρ, π) ∈ S_4 × S_30` on a `30 × 4` Boolean matrix. -/
def act (ρ : Equiv.Perm (Fin 4)) (π : Equiv.Perm (Fin 30))
    (X : Fin 30 → Fin 4 → Bool) : Fin 30 → Fin 4 → Bool :=
  fun q f => X (π q) (ρ f)

private theorem swap_pair_lt {a b w₁ w₂ : ℕ} (hab : a < b) (hw : w₂ < w₁) :
    a * w₁ + b * w₂ < b * w₁ + a * w₂ := by
  have h1 : 0 < (b - a) * (w₁ - w₂) := Nat.mul_pos (Nat.sub_pos_of_lt hab) (Nat.sub_pos_of_lt hw)
  have ha : a + (b - a) = b := Nat.add_sub_of_le (Nat.le_of_lt hab)
  have hw' : w₂ + (w₁ - w₂) = w₁ := Nat.add_sub_of_le (Nat.le_of_lt hw)
  have h2 : a * w₁ + b * w₂ + (b - a) * (w₁ - w₂) = b * w₁ + a * w₂ := by
    calc a * w₁ + b * w₂ + (b - a) * (w₁ - w₂)
        = a * (w₂ + (w₁ - w₂)) + (a + (b - a)) * w₂ + (b - a) * (w₁ - w₂) := by rw [hw', ha]
      _ = (a + (b - a)) * (w₂ + (w₁ - w₂)) + a * w₂ := by
          simp only [Nat.mul_add, Nat.add_mul]; omega
      _ = b * w₁ + a * w₂ := by rw [ha, hw']
  omega

/-- Generic base-transfer lemma: for any `b ≥ 2`, `∑ a_i * 2^{n-1-i} < ∑ c_i * 2^{n-1-i}`
implies `∑ a_i * b^{n-1-i} < ∑ c_i * b^{n-1-i}` for Boolean vectors of length `n`. -/
private theorem lex_base_transfer {b : ℕ} (hb : 2 ≤ b) :
    ∀ (n : ℕ) (a c : Fin n → Bool),
      (∑ i : Fin n, (a i).toNat * 2 ^ (n - 1 - i.val)) <
      (∑ i : Fin n, (c i).toNat * 2 ^ (n - 1 - i.val)) →
      (∑ i : Fin n, (a i).toNat * b ^ (n - 1 - i.val)) <
      (∑ i : Fin n, (c i).toNat * b ^ (n - 1 - i.val))
  | 0, _, _, h => by simp at h
  | n + 1, a, c, h => by
    have hsub_idx2 : ∀ (m : ℕ) (i : Fin m), m - i.succ.val = m - 1 - i.val := fun m i => by
      simp only [Fin.val_succ]; omega
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h ⊢
    simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, hsub_idx2] at h ⊢
    have htail_lt : ∀ (k : ℕ) (x : Fin k → Bool),
        (∑ i : Fin k, (x i).toNat * 2 ^ (k - 1 - i.val)) < 2 ^ k := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro x
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, hsub_idx2]
        have hx0 : (x 0).toNat ≤ 1 := by cases x 0 <;> decide
        have ht := ih (fun i => x i.succ)
        have h1 : (x 0).toNat * 2 ^ k ≤ 2 ^ k := by simpa using Nat.mul_le_mul_right (2 ^ k) hx0
        have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
        omega
    have htail_b : ∀ (k : ℕ) (x : Fin k → Bool),
        (∑ i : Fin k, (x i).toNat * b ^ (k - 1 - i.val)) < b ^ k := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro x
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, hsub_idx2]
        have hx0 : (x 0).toNat ≤ 1 := by cases x 0 <;> decide
        have ht := ih (fun i => x i.succ)
        have h1 : (x 0).toNat * b ^ k ≤ b ^ k := by simpa using Nat.mul_le_mul_right (b ^ k) hx0
        have h2 : b ^ k + b ^ k ≤ b ^ (k + 1) := by
          rw [pow_succ]
          calc b ^ k + b ^ k = b ^ k * 2 := by omega
            _ ≤ b ^ k * b := Nat.mul_le_mul_left (b ^ k) hb
        omega
    have ha2 := htail_lt n (fun i => a i.succ)
    have hc2 := htail_lt n (fun i => c i.succ)
    have hab := htail_b n (fun i => a i.succ)
    have hcb := htail_b n (fun i => c i.succ)
    cases h0a : a 0 <;> cases h0c : c 0 <;> simp only [h0a, h0c, Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, zero_add] at h ⊢
    · exact lex_base_transfer hb n (fun i => a i.succ) (fun i => c i.succ) h
    · exact hab.trans_le (Nat.le_add_right _ _)
    · exfalso; omega
    · have ih := lex_base_transfer hb n (fun i => a i.succ) (fun i => c i.succ) (by omega)
      omega

private theorem score_swap_rows_lt (X : Fin 30 → Fin 4 → Bool) (q : Fin 29)
    (hlt : rowVal X q.succ < rowVal X q.castSucc) :
    score (act 1 (Equiv.swap q.castSucc q.succ) X) < score X := by
  let σ := Equiv.swap q.castSucc q.succ
  let S : Finset (Fin 30) := {q.castSucc, q.succ}
  have hne : q.castSucc ≠ q.succ := by
    intro h; have := congrArg Fin.val h; simp at this
  have hsplit : ∀ Y : Fin 30 → Fin 4 → Bool,
      score Y = (∑ i ∈ univ \ S, rowVal Y i * 2 ^ (4 * (29 - i.val))) +
        rowVal Y q.castSucc * 2 ^ (4 * (29 - q.castSucc.val)) +
        rowVal Y q.succ * 2 ^ (4 * (29 - q.succ.val)) := by
    intro Y
    change (∑ i : Fin 30, rowVal Y i * 2 ^ (4 * (29 - i.val))) = _
    rw [← Finset.sum_sdiff (Finset.subset_univ S), Finset.sum_pair hne]; omega
  rw [hsplit (act 1 σ X), hsplit X]
  have hrest : ∑ i ∈ univ \ S, rowVal (act 1 σ X) i * 2 ^ (4 * (29 - i.val)) =
      ∑ i ∈ univ \ S, rowVal X i * 2 ^ (4 * (29 - i.val)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hnot : i ≠ q.castSucc ∧ i ≠ q.succ := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact hi
    have hσi : σ i = i := Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2
    simp [rowVal, act, hσi]
  rw [hrest]
  have h1 : rowVal (act 1 σ X) q.castSucc = rowVal X q.succ := by simp [rowVal, act, σ]
  have h2 : rowVal (act 1 σ X) q.succ = rowVal X q.castSucc := by simp [rowVal, act, σ]
  rw [h1, h2]
  have hw : 2 ^ (4 * (29 - q.succ.val)) < 2 ^ (4 * (29 - q.castSucc.val)) :=
    Nat.pow_lt_pow_right (by decide) (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
  have hp := swap_pair_lt hlt hw
  omega

private theorem score_expand_col (X : Fin 30 → Fin 4 → Bool) :
    score X = ∑ f : Fin 4,
      (∑ q : Fin 30, (X q f).toNat * (16 : ℕ) ^ (29 - q.val)) * 2 ^ (3 - f.val) := by
  have hrow : ∀ q : Fin 30,
      rowVal X q * 2 ^ (4 * (29 - q.val)) =
      ∑ f : Fin 4, (X q f).toNat * (16 : ℕ) ^ (29 - q.val) * 2 ^ (3 - f.val) := by
    intro q
    simp only [rowVal, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    have h16 : (16 : ℕ) ^ (29 - q.val) = 2 ^ (4 * (29 - q.val)) := by
      rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul]
    rw [h16]
    cases X q f <;> simp [mul_comm]
  simp only [score, hrow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => by rw [Finset.sum_mul]

private theorem score_swap_cols_lt (X : Fin 30 → Fin 4 → Bool) (f : Fin 3)
    (hlt : colVal X f.succ < colVal X f.castSucc) :
    score (act (Equiv.swap f.castSucc f.succ) 1 X) < score X := by
  let τ := Equiv.swap f.castSucc f.succ
  let W : (Fin 30 → Fin 4 → Bool) → Fin 4 → ℕ :=
    fun Y j => ∑ q : Fin 30, (Y q j).toNat * (16 : ℕ) ^ (29 - q.val)
  have hW_lt : W X f.succ < W X f.castSucc := by
    refine lex_base_transfer (b := 16) (by decide) 30 (fun q => X q f.succ) (fun q => X q f.castSucc) ?_
    have hconv : ∀ j : Fin 4, colVal X j = ∑ q : Fin 30, (X q j).toNat * 2 ^ (30 - 1 - q.val) := by
      intro j; refine Finset.sum_congr rfl fun q _ => ?_
      cases X q j <;> simp
    rw [← hconv f.succ, ← hconv f.castSucc]; exact hlt
  have hne : f.castSucc ≠ f.succ := fun h => by have := congrArg Fin.val h; simp at this
  let S : Finset (Fin 4) := {f.castSucc, f.succ}
  have hsplit : ∀ Y : Fin 30 → Fin 4 → Bool,
      score Y = (∑ j ∈ univ \ S, W Y j * 2 ^ (3 - j.val)) +
        W Y f.castSucc * 2 ^ (3 - f.castSucc.val) +
        W Y f.succ * 2 ^ (3 - f.succ.val) := by
    intro Y
    dsimp only [W]
    rw [score_expand_col Y, ← Finset.sum_sdiff (Finset.subset_univ S), Finset.sum_pair hne]
    omega
  rw [hsplit (act τ 1 X), hsplit X]
  have hrest : ∑ j ∈ univ \ S, W (act τ 1 X) j * 2 ^ (3 - j.val) =
      ∑ j ∈ univ \ S, W X j * 2 ^ (3 - j.val) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hnot : j ≠ f.castSucc ∧ j ≠ f.succ := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact hj
    have hτj : τ j = j := Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2
    simp [W, act, hτj]
  rw [hrest]
  have h1 : W (act τ 1 X) f.castSucc = W X f.succ := by simp [W, act, τ]
  have h2 : W (act τ 1 X) f.succ = W X f.castSucc := by simp [W, act, τ]
  rw [h1, h2]
  have hw : 2 ^ (3 - f.succ.val) < 2 ^ (3 - f.castSucc.val) :=
    Nat.pow_lt_pow_right (by decide) (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
  have hp := swap_pair_lt hW_lt hw
  omega

/-- **Class-wise Double-Lex Soundness** on `30 × 4` Boolean matrices (matching
`covering_prover.py`'s nondecreasing row-lex and free-column-lex convention). -/
theorem exists_doubleLex_rep_4_30 (top : Fin 30 → ℕ) (X : Fin 30 → Fin 4 → Bool) :
    ∃ (ρ : Equiv.Perm (Fin 4)) (π : Equiv.Perm (Fin 30)),
      (∀ q, top (π q) = top q) ∧
      (∀ q : Fin 29, top q.castSucc = top q.succ →
        rowVal (act ρ π X) q.castSucc ≤ rowVal (act ρ π X) q.succ) ∧
      (∀ f : Fin 3, colVal (act ρ π X) f.castSucc ≤ colVal (act ρ π X) f.succ) := by
  classical
  let G := Equiv.Perm (Fin 4) × { π : Equiv.Perm (Fin 30) // ∀ q, top (π q) = top q }
  have hne : (univ : Finset G).Nonempty := ⟨(1, ⟨1, fun _ => rfl⟩), mem_univ _⟩
  obtain ⟨⟨ρ₀, ⟨π₀, hπ₀⟩⟩, _, hmin⟩ :=
    Finset.exists_min_image (univ : Finset G) (fun g => score (act g.1 g.2.1 X)) hne
  refine ⟨ρ₀, π₀, hπ₀, ?_, ?_⟩
  · intro q htop
    by_contra hlt
    have hlt' : rowVal (act ρ₀ π₀ X) q.succ < rowVal (act ρ₀ π₀ X) q.castSucc := by omega
    have hdec := score_swap_rows_lt (act ρ₀ π₀ X) q hlt'
    let σ : Equiv.Perm (Fin 30) := Equiv.swap q.castSucc q.succ
    have hσ : ∀ x, top (σ x) = top x := by
      intro x
      by_cases hx1 : x = q.castSucc
      · subst hx1; simp [σ, htop]
      · by_cases hx2 : x = q.succ
        · subst hx2; simp [σ, htop]
        · simp [σ, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
    let g' : G := (ρ₀, ⟨σ.trans π₀, fun x => by show top (π₀ (σ x)) = top x; rw [hπ₀, hσ]⟩)
    have hact : act 1 σ (act ρ₀ π₀ X) = act g'.1 g'.2.1 X := rfl
    rw [hact] at hdec
    have hle := hmin g' (mem_univ g')
    dsimp only at hle; omega
  · intro f
    by_contra hlt
    have hlt' : colVal (act ρ₀ π₀ X) f.succ < colVal (act ρ₀ π₀ X) f.castSucc := by omega
    have hdec := score_swap_cols_lt (act ρ₀ π₀ X) f hlt'
    let τ : Equiv.Perm (Fin 4) := Equiv.swap f.castSucc f.succ
    let g' : G := (τ.trans ρ₀, ⟨π₀, hπ₀⟩)
    have hact : act τ 1 (act ρ₀ π₀ X) = act g'.1 g'.2.1 X := rfl
    rw [hact] at hdec
    have hle := hmin g' (mem_univ g')
    dsimp only at hle; omega

/-! ## Step 4: End-to-End Reduction Theorem -/

/-- Group index `top : Fin 30 → ℕ` mapping `0..29` into the 6 canonical link classes of size 5. -/
def canonicalTop (q : Fin 30) : ℕ := q.val / 5

/-- **End-to-End Reduction**: Any hypothetical 10-block `(31, 21, 4)`-covering design yields
a `30 × 4` Boolean free-block matrix `X` on the unique link `K_3 ⊔ K_3 × 5` satisfying all
constraints of `frontier_proof_tests/c31_21_4_L10/ext_000_enc{A,B}.cnf` (exact column weight 21,
row weight ≥ 2, coverage of all 5,625 uncovered 4-tuples, and Class-wise Double-Lex ordering). -/
theorem covering10_reduces_to_canonical_ext (B : Fin 10 → Finset (Fin 31))
    (hB : ∀ j, (B j).card = 21)
    (hcov : ∀ S : Finset (Fin 31), S.card = 4 → ∃ j, S ⊆ B j) :
    ∃ X : Fin 30 → Fin 4 → Bool,
      (∀ f : Fin 4, (univ.filter fun q => X q f = true).card = 21) ∧
      (∀ q : Fin 30, 2 ≤ (univ.filter fun f => X q f = true).card) ∧
      (∀ q₁ q₂ q₃ q₄ : Fin 30,
        canonicalTop q₁ < canonicalTop q₂ → canonicalTop q₂ < 3 →
        3 ≤ canonicalTop q₃ → canonicalTop q₃ < canonicalTop q₄ →
        ∃ f : Fin 4, X q₁ f = true ∧ X q₂ f = true ∧ X q₃ f = true ∧ X q₄ f = true) ∧
      (∀ q : Fin 29, canonicalTop q.castSucc = canonicalTop q.succ →
        rowVal X q.castSucc ≤ rowVal X q.succ) ∧
      (∀ f : Fin 3, colVal X f.castSucc ≤ colVal X f.succ) := by
  classical
  have hcov' : IsCovering (univ : Finset (Fin 31)) 21 4 (univ : Finset (Fin 10)) B :=
    ⟨fun j _ => ⟨Finset.subset_univ _, hB j⟩, fun S _ hSc => by
      obtain ⟨j, hj⟩ := hcov S hSc; exact ⟨j, mem_univ j, hj⟩⟩
  have hdeg6 := point_deg_ge_6 (by simp : (univ : Finset (Fin 31)).card = 31) hcov'
  obtain ⟨p₀, _, hp₀_deg⟩ := exists_deg_6 (by simp : (univ : Finset (Fin 31)).card = 31)
    (by simp : (univ : Finset (Fin 10)).card = 10) hcov'
  let V' : Finset (Fin 31) := univ.erase p₀
  have hV' : V'.card = 30 := by rw [Finset.card_erase_of_mem (mem_univ p₀)]; simp
  let Flink : Finset (Fin 10) := univ.filter fun j => p₀ ∈ B j
  let Ffree : Finset (Fin 10) := univ.filter fun j => p₀ ∉ B j
  have hFlink_c : Flink.card = 6 := hp₀_deg
  have hFfree_c : Ffree.card = 4 := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin 10))) (p := fun j => p₀ ∈ B j)
    change Flink.card + Ffree.card = 10 at this; omega
  let eL : Fin 6 ≃ Flink := reindexFinset hFlink_c
  let eF : Fin 4 ≃ Ffree := reindexFinset hFfree_c
  let L : Fin 6 → Finset (Fin 31) := fun j => (B (eL j).1).erase p₀
  let F : Fin 4 → Finset (Fin 31) := fun f => B (eF f).1
  have hlcov_raw := link_covering hcov' (mem_univ p₀)
  have hLcov : IsCovering V' 20 3 univ L := by
    refine ⟨fun j _ => hlcov_raw.1 (eL j).1 (eL j).2, fun S hSV hSc => ?_⟩
    obtain ⟨j, hjF, hjS⟩ := hlcov_raw.2 S hSV hSc
    exact ⟨eL.symm ⟨j, hjF⟩, mem_univ _, by simpa [L] using hjS⟩
  obtain ⟨G, t, u, hG_prop, hG_disj, hunion, ht_inj, hu_inj, htu,
    hG0, hG1, hG2, hG3, hG4, hG5⟩ := link_30_20_3_6_unique V' hV' L hLcov
  -- Map each class G g (card 5) to the 5 indices {5g, 5g+1, 5g+2, 5g+3, 5g+4} in Fin 30
  let blockIdx (g : Fin 6) : Finset (Fin 30) := univ.filter fun q : Fin 30 => q.val / 5 = g.val
  have hbi_card : ∀ g : Fin 6, (blockIdx g).card = 5 := by
    intro g; fin_cases g <;> decide
  let eG : ∀ g : Fin 6, blockIdx g ≃ G g := fun g =>
    (reindexFinset (hbi_card g)).symm.trans (reindexFinset (hG_prop g).2)
  let pt : Fin 30 → Fin 31 := fun q =>
    (eG ⟨q.val / 5, by omega⟩ ⟨q, Finset.mem_filter.2 ⟨mem_univ _, rfl⟩⟩).1
  have hpt_G : ∀ q : Fin 30, pt q ∈ G ⟨q.val / 5, by omega⟩ := fun q =>
    (eG ⟨q.val / 5, by omega⟩ ⟨q, Finset.mem_filter.2 ⟨mem_univ _, rfl⟩⟩).2
  have hpt_V' : ∀ q : Fin 30, pt q ∈ V' := fun q => (hG_prop ⟨q.val / 5, by omega⟩).1 (hpt_G q)
  have hpt_inj : Function.Injective pt := by
    intro q₁ q₂ h
    have hg : (⟨q₁.val / 5, by omega⟩ : Fin 6) = ⟨q₂.val / 5, by omega⟩ := by
      by_contra hne
      exact Finset.disjoint_left.1 (hG_disj _ _ hne) (hpt_G q₁) (h ▸ hpt_G q₂)
    have hval : q₁.val / 5 = q₂.val / 5 := congrArg Fin.val hg
    have hcast_eq : ∀ (g₁ g₂ : Fin 6) (h : g₁ = g₂) (x : Fin 30)
        (hx₁ : x ∈ blockIdx g₁) (hx₂ : x ∈ blockIdx g₂),
        (eG g₁ ⟨x, hx₁⟩).1 = (eG g₂ ⟨x, hx₂⟩).1 := by
      rintro g _ rfl x hx₁ hx₂; rfl
    have heq_sub : (⟨q₁, Finset.mem_filter.2 ⟨mem_univ _, rfl⟩⟩ : blockIdx ⟨q₁.val / 5, by omega⟩) =
        ⟨q₂, Finset.mem_filter.2 ⟨mem_univ _, hval.symm⟩⟩ := by
      apply (eG ⟨q₁.val / 5, by omega⟩).injective
      apply Subtype.ext
      dsimp [pt] at h ⊢
      exact h.trans (hcast_eq _ _ hg.symm q₂ _ _)
    exact congrArg Subtype.val heq_sub
  have hpt_bij : ∀ v ∈ V', ∃ q : Fin 30, pt q = v := by
    intro v hv
    rw [← hunion] at hv
    obtain ⟨g, _, hvg⟩ := Finset.mem_biUnion.1 hv
    let s := (eG g).symm ⟨v, hvg⟩
    refine ⟨s.1, ?_⟩
    have hdiv : s.1.val / 5 = g.val := (Finset.mem_filter.1 s.2).2
    have hgf : (⟨s.1.val / 5, by omega⟩ : Fin 6) = g := Fin.ext hdiv
    dsimp [pt]
    have hcast_eq : ∀ (g₁ g₂ : Fin 6) (h : g₁ = g₂) (x : Fin 30)
        (hx₁ : x ∈ blockIdx g₁) (hx₂ : x ∈ blockIdx g₂),
        (eG g₁ ⟨x, hx₁⟩).1 = (eG g₂ ⟨x, hx₂⟩).1 := by
      rintro g' _ rfl x hx₁ hx₂; rfl
    have hcast : (eG ⟨s.1.val / 5, by omega⟩ ⟨s.1, Finset.mem_filter.2 ⟨mem_univ _, rfl⟩⟩).1 =
        (eG g s).1 := hcast_eq _ _ hgf s.1 _ s.2
    rw [hcast, show eG g s = ⟨v, hvg⟩ from (eG g).apply_symm_apply _]
  -- Define raw 30 × 4 incidence matrix X₀
  let X₀ : Fin 30 → Fin 4 → Bool := fun q f => decide (pt q ∈ F f)
  -- Apply Class-wise Double-Lex symmetry breaking!
  obtain ⟨ρ, π, hπ_top, hrow_lex, hcol_lex⟩ := exists_doubleLex_rep_4_30 canonicalTop X₀
  let X : Fin 30 → Fin 4 → Bool := act ρ π X₀
  refine ⟨X, ?_, ?_, ?_, hrow_lex, hcol_lex⟩
  · -- (1) Every free column has exact weight 21
    intro f
    have hcard : (univ.filter fun q : Fin 30 => X q f = true).card =
        (univ.filter fun q : Fin 30 => pt q ∈ F (ρ f)).card := by
      refine Finset.card_bij (fun q _ => π q) ?_ ?_ ?_
      · intro q hq; simpa [X, act, X₀] using hq
      · intro q₁ _ q₂ _ h; exact π.injective h
      · intro q hq; refine ⟨π.symm q, ?_, by simp⟩; simpa [X, act, X₀] using hq
    rw [hcard]
    have hbij : (univ.filter fun q : Fin 30 => pt q ∈ F (ρ f)).card = (F (ρ f)).card := by
      refine Finset.card_bij (fun q _ => pt q) ?_ ?_ ?_
      · intro q hq; exact (Finset.mem_filter.1 hq).2
      · intro q₁ _ q₂ _ h; exact hpt_inj h
      · intro v hv
        have hp_not : p₀ ∉ F (ρ f) := (Finset.mem_filter.1 (eF (ρ f)).2).2
        have hvV' : v ∈ V' := Finset.mem_erase.2 ⟨fun h => hp_not (h ▸ hv), mem_univ _⟩
        obtain ⟨q, rfl⟩ := hpt_bij v hvV'
        exact ⟨q, Finset.mem_filter.2 ⟨mem_univ _, hv⟩, rfl⟩
    rw [hbij, hB (eF (ρ f)).1]
  · -- (2) Every row has weight ≥ 2 (link degree = 4, total degree ≥ 6)
    intro q
    let q' := π q
    have hcard : (univ.filter fun f : Fin 4 => X q f = true).card =
        (univ.filter fun f : Fin 4 => pt q' ∈ F f).card := by
      refine Finset.card_bij (fun f _ => ρ f) ?_ ?_ ?_
      · intro f hf; simpa [X, act, X₀, q'] using hf
      · intro f₁ _ f₂ _ h; exact ρ.injective h
      · intro f hf; refine ⟨ρ.symm f, ?_, by simp⟩; simpa [X, act, X₀, q'] using hf
    rw [hcard]
    have hq'V := hpt_V' q'
    have hqp : pt q' ≠ p₀ := (Finset.mem_erase.1 hq'V).1
    have h6 := hdeg6 (pt q') (mem_univ _)
    have hLc : (univ.filter fun i : Fin 6 => pt q' ∈ L i).card = 4 := by
      have pair_c : ∀ x y : Fin 6, x ≠ y → ((univ.erase x).erase y).card = 4 := by
        intro x y hne
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne.symm, mem_univ _⟩),
            Finset.card_erase_of_mem (mem_univ _)]; simp
      have hg := hpt_G q'
      generalize hgg : (⟨q'.val / 5, by omega⟩ : Fin 6) = g at hg
      fin_cases g
      · have : (univ.filter fun i : Fin 6 => pt q' ∈ L i) = (univ.erase (t 0)).erase (t 1) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; have := hG0 _ hg i; tauto
        rw [this]; exact pair_c _ _ (fun h => by have := ht_inj h; omega)
      · have : (univ.filter fun i : Fin 6 => pt q' ∈ L i) = (univ.erase (t 0)).erase (t 2) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; have := hG1 _ hg i; tauto
        rw [this]; exact pair_c _ _ (fun h => by have := ht_inj h; omega)
      · have : (univ.filter fun i : Fin 6 => pt q' ∈ L i) = (univ.erase (t 1)).erase (t 2) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; have := hG2 _ hg i; tauto
        rw [this]; exact pair_c _ _ (fun h => by have := ht_inj h; omega)
      · have : (univ.filter fun i : Fin 6 => pt q' ∈ L i) = (univ.erase (u 0)).erase (u 1) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; have := hG3 _ hg i; tauto
        rw [this]; exact pair_c _ _ (fun h => by have := hu_inj h; omega)
      · have : (univ.filter fun i : Fin 6 => pt q' ∈ L i) = (univ.erase (u 0)).erase (u 2) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; have := hG4 _ hg i; tauto
        rw [this]; exact pair_c _ _ (fun h => by have := hu_inj h; omega)
      · have : (univ.filter fun i : Fin 6 => pt q' ∈ L i) = (univ.erase (u 1)).erase (u 2) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; have := hG5 _ hg i; tauto
        rw [this]; exact pair_c _ _ (fun h => by have := hu_inj h; omega)
    have hsplit_deg : (univ.filter fun j : Fin 10 => pt q' ∈ B j).card =
        (univ.filter fun i : Fin 6 => pt q' ∈ L i).card +
        (univ.filter fun f : Fin 4 => pt q' ∈ F f).card := by
      have hU : univ.filter (fun j : Fin 10 => pt q' ∈ B j) =
          (Flink.filter fun j => pt q' ∈ B j) ∪ (Ffree.filter fun j => pt q' ∈ B j) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, Flink, Ffree]; tauto
      rw [hU, Finset.card_union_of_disjoint]
      · congr 1
        · refine Finset.card_bij (fun j hj => eL.symm ⟨j, (Finset.mem_filter.1 hj).1⟩) ?_ ?_ ?_
          · intro j hj; simp [L, hqp, (Finset.mem_filter.1 hj).2]
          · intro j₁ hj₁ j₂ hj₂ h; simpa using congrArg (fun x => (eL x).1) h
          · intro i hi; exact ⟨(eL i).1, Finset.mem_filter.2 ⟨(eL i).2, (Finset.mem_erase.1 (Finset.mem_filter.1 hi).2).2⟩, by simp⟩
        · refine Finset.card_bij (fun j hj => eF.symm ⟨j, (Finset.mem_filter.1 hj).1⟩) ?_ ?_ ?_
          · intro j hj; simp [F, (Finset.mem_filter.1 hj).2]
          · intro j₁ hj₁ j₂ hj₂ h; simpa using congrArg (fun x => (eF x).1) h
          · intro f hf; exact ⟨(eF f).1, Finset.mem_filter.2 ⟨(eF f).2, (Finset.mem_filter.1 hf).2⟩, by simp⟩
      · rw [Finset.disjoint_left]; intro j h1 h2
        exact (Finset.mem_filter.1 (Finset.mem_filter.1 h2).1).2 (Finset.mem_filter.1 (Finset.mem_filter.1 h1).1).2
    omega
  · -- (3) Every uncovered 4-tuple (q₁, q₂, q₃, q₄) is covered by some free column f : Fin 4
    intro q₁ q₂ q₃ q₄ h12 h23 h3 h34
    have hq_ne : ∀ a b : Fin 30, canonicalTop a ≠ canonicalTop b → π a ≠ π b := fun a b hne heq =>
      hne (by rw [← hπ_top a, ← hπ_top b, heq])
    have hp_ne : ∀ a b : Fin 30, canonicalTop a ≠ canonicalTop b → pt (π a) ≠ pt (π b) :=
      fun a b hne h => hq_ne a b hne (hpt_inj h)
    let S : Finset (Fin 31) := {pt (π q₁), pt (π q₂), pt (π q₃), pt (π q₄)}
    have hSc : S.card = 4 := by
      simp [S, hp_ne q₁ q₂ (by omega), hp_ne q₁ q₃ (by omega), hp_ne q₁ q₄ (by omega),
        hp_ne q₂ q₃ (by omega), hp_ne q₂ q₄ (by omega), hp_ne q₃ q₄ (by omega)]
    obtain ⟨j, hjS⟩ := hcov S hSc
    by_cases hj : p₀ ∈ B j
    · exfalso
      let i : Fin 6 := eL.symm ⟨j, Finset.mem_filter.2 ⟨mem_univ _, hj⟩⟩
      have hB_eq : B j = B (eL i).1 := by simp [i]
      have hmemL : ∀ q : Fin 30, pt (π q) ∈ B j → pt (π q) ∈ L i := fun q hq =>
        Finset.mem_erase.2 ⟨(Finset.mem_erase.1 (hpt_V' (π q))).1, hB_eq ▸ hq⟩
      have h1L := hmemL q₁ (hjS (by simp [S]))
      have h2L := hmemL q₂ (hjS (by simp [S]))
      have h3L := hmemL q₃ (hjS (by simp [S]))
      have h4L := hmemL q₄ (hjS (by simp [S]))
      have hT_no : ∀ q : Fin 30, canonicalTop q < 3 → pt (π q) ∈ L i →
          (canonicalTop q = 0 → i ≠ t 0 ∧ i ≠ t 1) ∧
          (canonicalTop q = 1 → i ≠ t 0 ∧ i ≠ t 2) ∧
          (canonicalTop q = 2 → i ≠ t 1 ∧ i ≠ t 2) := by
        intro q _ hL
        have hg := hpt_G (π q)
        have hdiv : (π q).val / 5 = canonicalTop q := hπ_top q
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
        · have he : (⟨(π q).val / 5, by omega⟩ : Fin 6) = 0 := Fin.ext (hdiv.trans h)
          rw [he] at hg; have := hG0 _ hg i; exact ⟨fun h' => this.2 (Or.inl h') hL, fun h' => this.2 (Or.inr h') hL⟩
        · have he : (⟨(π q).val / 5, by omega⟩ : Fin 6) = 1 := Fin.ext (hdiv.trans h)
          rw [he] at hg; have := hG1 _ hg i; exact ⟨fun h' => this.2 (Or.inl h') hL, fun h' => this.2 (Or.inr h') hL⟩
        · have he : (⟨(π q).val / 5, by omega⟩ : Fin 6) = 2 := Fin.ext (hdiv.trans h)
          rw [he] at hg; have := hG2 _ hg i; exact ⟨fun h' => this.2 (Or.inl h') hL, fun h' => this.2 (Or.inr h') hL⟩
      have hU_no : ∀ q : Fin 30, 3 ≤ canonicalTop q → pt (π q) ∈ L i →
          (canonicalTop q = 3 → i ≠ u 0 ∧ i ≠ u 1) ∧
          (canonicalTop q = 4 → i ≠ u 0 ∧ i ≠ u 2) ∧
          (canonicalTop q = 5 → i ≠ u 1 ∧ i ≠ u 2) := by
        intro q _ hL
        have hg := hpt_G (π q)
        have hdiv : (π q).val / 5 = canonicalTop q := hπ_top q
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
        · have he : (⟨(π q).val / 5, by omega⟩ : Fin 6) = 3 := Fin.ext (hdiv.trans h)
          rw [he] at hg; have := hG3 _ hg i; exact ⟨fun h' => this.2 (Or.inl h') hL, fun h' => this.2 (Or.inr h') hL⟩
        · have he : (⟨(π q).val / 5, by omega⟩ : Fin 6) = 4 := Fin.ext (hdiv.trans h)
          rw [he] at hg; have := hG4 _ hg i; exact ⟨fun h' => this.2 (Or.inl h') hL, fun h' => this.2 (Or.inr h') hL⟩
        · have he : (⟨(π q).val / 5, by omega⟩ : Fin 6) = 5 := Fin.ext (hdiv.trans h)
          rw [he] at hg; have := hG5 _ hg i; exact ⟨fun h' => this.2 (Or.inl h') hL, fun h' => this.2 (Or.inr h') hL⟩
      have ht_all : i ≠ t 0 ∧ i ≠ t 1 ∧ i ≠ t 2 := by
        have r1 := hT_no q₁ (by omega) h1L; have r2 := hT_no q₂ h23 h2L
        rcases (show canonicalTop q₁ = 0 ∧ canonicalTop q₂ = 1 ∨
                     canonicalTop q₁ = 0 ∧ canonicalTop q₂ = 2 ∨
                     canonicalTop q₁ = 1 ∧ canonicalTop q₂ = 2 by omega) with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> simp_all
      have hq4_lt : canonicalTop q₄ < 6 := by change q₄.val / 5 < 6; omega
      have hu_all : i ≠ u 0 ∧ i ≠ u 1 ∧ i ≠ u 2 := by
        have r3 := hU_no q₃ h3 h3L; have r4 := hU_no q₄ (by omega) h4L
        rcases (show canonicalTop q₃ = 3 ∧ canonicalTop q₄ = 4 ∨
                     canonicalTop q₃ = 3 ∧ canonicalTop q₄ = 5 ∨
                     canonicalTop q₃ = 4 ∧ canonicalTop q₄ = 5 by omega) with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> simp_all
      have hcard6 : ({t 0, t 1, t 2, u 0, u 1, u 2} : Finset (Fin 6)).card = 6 := by
        simp [htu,
          show t 0 ≠ t 1 from fun h => by have := ht_inj h; omega,
          show t 0 ≠ t 2 from fun h => by have := ht_inj h; omega,
          show t 1 ≠ t 2 from fun h => by have := ht_inj h; omega,
          show u 0 ≠ u 1 from fun h => by have := hu_inj h; omega,
          show u 0 ≠ u 2 from fun h => by have := hu_inj h; omega,
          show u 1 ≠ u 2 from fun h => by have := hu_inj h; omega]
      have hEqU : ({t 0, t 1, t 2, u 0, u 1, u 2} : Finset (Fin 6)) = univ :=
        Finset.eq_univ_of_card _ (by simpa using hcard6)
      have hi_in : i ∈ ({t 0, t 1, t 2, u 0, u 1, u 2} : Finset (Fin 6)) := by rw [hEqU]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi_in
      tauto
    · let f₀ : Fin 4 := eF.symm ⟨j, Finset.mem_filter.2 ⟨mem_univ _, hj⟩⟩
      let f : Fin 4 := ρ.symm f₀
      have hF_eq : F (ρ f) = B j := by simp [F, f, f₀]
      refine ⟨f, ?_, ?_, ?_, ?_⟩
      · simp [X, act, X₀, hF_eq, hjS (show pt (π q₁) ∈ S by simp [S])]
      · simp [X, act, X₀, hF_eq, hjS (show pt (π q₂) ∈ S by simp [S])]
      · simp [X, act, X₀, hF_eq, hjS (show pt (π q₃) ∈ S by simp [S])]
      · simp [X, act, X₀, hF_eq, hjS (show pt (π q₄) ∈ S by simp [S])]

#print axioms link_30_20_3_6_unique
#print axioms exists_doubleLex_rep_4_30
#print axioms covering10_reduces_to_canonical_ext

end CoveringDesign.C31_21_4
