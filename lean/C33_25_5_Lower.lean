import CoveringCommon
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Pure Lean 4 Kernel-Verified Proof of C(33, 25, 5) ≥ 11

Closes the lower bound of the open La Jolla Covering Repository problem
`ljcr-c-33-25-5` (`10 ≤ C(33, 25, 5) ≤ 12` → `11 ≤ C(33, 25, 5) ≤ 12`)
**entirely inside the Lean 4 kernel** — no external SAT solver, no DRAT certificate,
no `sorry`, no `native_decide`, no `bv_decide`, strictly standard Lean axioms.

Proof outline:
1. Schönheim recursion chain:
   `C(29,21,1) ≥ 2`, `C(30,22,2) ≥ 3`, `C(31,23,3) ≥ 5`, `C(32,24,4) ≥ 7`.
2. In any 10-block `(33,25,5)`-covering, every point has degree `≥ 7`, and since
   `10 * 25 = 250 < 264 = 33 * 8`, some point `p₀` has exact degree `7`.
3. Elementary 7-vertex matching lemma (`no_three_matching_7`) classifies the unique
   `(32,24,4,7)` link of `p₀`: one singleton class `A` of size `8` and two disjoint
   triangles of edge-multiplicity `4` (`G 0..2`, `G 3..5`, total `8 + 6 * 4 = 32`).
4. Elementary analysis of the `3` free blocks (`F 0..2`, each missing `7` points of `V'`)
   yields a direct contradiction via 5-subsets `{q_A, t₁, t₂, u₁, u₂}` uncovered by the link.
-/

namespace CoveringDesign.C33_25_5

open Finset CoveringDesign

/-! ## Step 1: Schönheim recursion chain -/

theorem lb_29_21_1 {α ι : Type*} [DecidableEq α] {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 29) (hcov : IsCovering V 21 1 F B) : 2 ≤ F.card := by
  have h := covering_t1 hcov
  omega

theorem lb_30_22_2 {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 30) (hcov : IsCovering V 22 2 F B) : 3 ≤ F.card := by
  have hdeg : ∀ p ∈ V, 2 ≤ (F.filter fun j => p ∈ B j).card := by
    intro p hp
    have hl := link_covering hcov hp
    have hVp : (V.erase p).card = 29 := by rw [Finset.card_erase_of_mem hp, hV]
    exact lb_29_21_1 hVp hl
  have h := schonheim_step hcov hdeg
  omega

theorem lb_31_23_3 {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 31) (hcov : IsCovering V 23 3 F B) : 5 ≤ F.card := by
  have hdeg : ∀ p ∈ V, 3 ≤ (F.filter fun j => p ∈ B j).card := by
    intro p hp
    have hl := link_covering hcov hp
    have hVp : (V.erase p).card = 30 := by rw [Finset.card_erase_of_mem hp, hV]
    exact lb_30_22_2 hVp hl
  have h := schonheim_step hcov hdeg
  omega

theorem lb_32_24_4 {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 32) (hcov : IsCovering V 24 4 F B) : 7 ≤ F.card := by
  have hdeg : ∀ p ∈ V, 5 ≤ (F.filter fun j => p ∈ B j).card := by
    intro p hp
    have hl := link_covering hcov hp
    have hVp : (V.erase p).card = 31 := by rw [Finset.card_erase_of_mem hp, hV]
    exact lb_31_23_3 hVp hl
  have h := schonheim_step hcov hdeg
  omega

theorem point_deg_ge_7 {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 33) (hcov : IsCovering V 25 5 F B) :
    ∀ p ∈ V, 7 ≤ (F.filter fun j => p ∈ B j).card := by
  intro p hp
  have hl := link_covering hcov hp
  have hVp : (V.erase p).card = 32 := by rw [Finset.card_erase_of_mem hp, hV]
  exact lb_32_24_4 hVp hl

theorem exists_deg_7 {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 33) (hF : F.card = 10) (hcov : IsCovering V 25 5 F B) :
    ∃ p ∈ V, (F.filter fun j => p ∈ B j).card = 7 := by
  refine exists_exact_deg hcov (point_deg_ge_7 hV hcov) ?_
  omega

/-! ## Step 2: Elementary 7-vertex matching classification (no graph-theory imports) -/

private theorem card_rem_three (a b c d : Fin 7)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ r₁ r₂ r₃ : Fin 7,
      r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧
      (univ \ ({a, b, c, d} : Finset (Fin 7))) = {r₁, r₂, r₃} := by
  have hcard4 : ({a, b, c, d} : Finset (Fin 7)).card = 4 := by
    simp [hab, hac, had, hbc, hbd, hcd]
  have hcard3 : (univ \ ({a, b, c, d} : Finset (Fin 7))).card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcard4]
  obtain ⟨r₁, r₂, r₃, h12, h13, h23, hEq⟩ := Finset.card_eq_three.1 hcard3
  exact ⟨r₁, r₂, r₃, h12, h13, h23, hEq⟩

private theorem no_three_matching_7 (adj : Fin 7 → Fin 7 → Prop)
    (hsymm : ∀ x y, adj x y → adj y x)
    (hirr : ∀ x, ¬ adj x x)
    (hnom : ∀ a b c d e f : Fin 7,
      a ≠ b → a ≠ c → a ≠ d → a ≠ e → a ≠ f →
      b ≠ c → b ≠ d → b ≠ e → b ≠ f →
      c ≠ d → c ≠ e → c ≠ f →
      d ≠ e → d ≠ f → e ≠ f →
      adj a b → adj c d → adj e f → False) :
    (∃ u₁ u₂ : Fin 7, u₁ ≠ u₂ ∧ ∀ x y, adj x y → x = u₁ ∨ x = u₂ ∨ y = u₁ ∨ y = u₂) ∨
    (∃ u : Fin 7, ∃ I : Finset (Fin 7), I.card = 3 ∧ u ∉ I ∧ ∀ x ∈ I, ∀ y, adj x y → y = u) ∨
    (∃ x y : Fin 7, x ≠ y ∧ (∀ z, ¬ adj x z) ∧ (∀ z, ¬ adj y z)) ∨
    (∃ a : Fin 7, ∃ T U : Finset (Fin 7),
      T.card = 3 ∧ U.card = 3 ∧ a ∉ T ∧ a ∉ U ∧ Disjoint T U ∧
      (∀ z, ¬ adj a z) ∧ (∀ x ∈ T, ∀ y ∈ U, ¬ adj x y)) := by
  classical
  have hnom' : ∀ (a b c d e f : Fin 7), adj a b → adj c d → adj e f →
      (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧
       b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧
       c ≠ d ∧ c ≠ e ∧ c ≠ f ∧
       d ≠ e ∧ d ≠ f ∧ e ≠ f) → False :=
    fun a b c d e f h1 h2 h3 ⟨h01,h02,h03,h04,h05,h12,h13,h14,h15,h23,h24,h25,h34,h35,h45⟩ =>
      hnom a b c d e f h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 h1 h2 h3
  have adj_ne : ∀ x y, adj x y → x ≠ y := fun x y hxy heq => hirr x (heq ▸ hxy)
  -- Helper: given a 2-matching {a,b}, {c,d} and R = {r₁, r₂, r₃} outside, no edge lies in R.
  by_cases hE1 : ∃ a b : Fin 7, adj a b
  · obtain ⟨a, b, hab_e⟩ := hE1
    have hab : a ≠ b := adj_ne a b hab_e
    by_cases hE2 : ∃ c d : Fin 7, c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ adj c d
    · obtain ⟨c, d, hca, hcb, hda, hdb, hcd_e⟩ := hE2
      have hcd : c ≠ d := adj_ne c d hcd_e
      obtain ⟨r₁, r₂, r₃, hr12, hr13, hr23, hReq⟩ :=
        card_rem_three a b c d hab hca.symm hda.symm hcb.symm hdb.symm hcd
      let R : Finset (Fin 7) := {r₁, r₂, r₃}
      have hR_card : R.card = 3 := by simp [R, hr12, hr13, hr23]
      have hmemR : ∀ x : Fin 7, x ∈ R ↔ x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := by
        intro x
        have : x ∈ (univ \ ({a, b, c, d} : Finset (Fin 7))) ↔ x ∈ R := by rw [hReq]
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or] at this
        exact this.symm
      have hR_ind : ∀ x ∈ R, ∀ y ∈ R, ¬ adj x y := by
        intro x hx y hy hxy
        have hx' := (hmemR x).1 hx
        have hy' := (hmemR y).1 hy
        exact hnom' a b c d x y hab_e hcd_e hxy ⟨hab, hca.symm, hda.symm, hx'.1.symm, hy'.1.symm,
          hcb.symm, hdb.symm, hx'.2.1.symm, hy'.2.1.symm,
          hcd, hx'.2.2.1.symm, hy'.2.2.1.symm,
          hx'.2.2.2.symm, hy'.2.2.2.symm, adj_ne x y hxy⟩
      have two_iso : ∀ x ∈ R,
          (∀ p ∈ R, p ≠ x → ∀ q : Fin 7, ¬ adj p q) →
          ∃ y z : Fin 7, y ≠ z ∧ (∀ s, ¬ adj y s) ∧ (∀ s, ¬ adj z s) := by
        intro x hxR hiso
        have hce : (R.erase x).card = 2 := by rw [Finset.card_erase_of_mem hxR, hR_card]
        obtain ⟨y, z, hyz, hEq⟩ := Finset.card_eq_two.1 hce
        have hy : y ∈ R.erase x := by rw [hEq]; simp
        have hz : z ∈ R.erase x := by rw [hEq]; simp
        exact ⟨y, z, hyz, hiso y (Finset.mem_erase.1 hy).2 (Finset.mem_erase.1 hy).1,
          hiso z (Finset.mem_erase.1 hz).2 (Finset.mem_erase.1 hz).1⟩
      -- Dichotomy for a matched pair {p,q} alongside {p',q'} whose complement is R
      have pair_dich : ∀ p q p' q' : Fin 7,
          p ≠ q → p ≠ p' → p ≠ q' → q ≠ p' → q ≠ q' → p' ≠ q' →
          adj p q → adj p' q' →
          (∀ z : Fin 7, z ∈ R ↔ z ≠ p ∧ z ≠ q ∧ z ≠ p' ∧ z ≠ q') →
          (∀ r ∈ R, ¬ adj p r) ∨
          (∀ r ∈ R, ¬ adj q r) ∨
          (∃ x ∈ R, adj p x ∧ adj q x ∧ ∀ r ∈ R, r ≠ x → ¬ adj p r ∧ ¬ adj q r) := by
        intro p q p' q' hpq hpp' hpq' hqp' hqq' hp'q' h1 h2 hR'
        by_cases hpR : ∀ r ∈ R, ¬ adj p r
        · exact Or.inl hpR
        · push Not at hpR
          obtain ⟨x, hxR, hpx⟩ := hpR
          have hx' := (hR' x).1 hxR
          have hq_no_other : ∀ r ∈ R, r ≠ x → ¬ adj q r := by
            intro r hrR hrx hqr
            have hr' := (hR' r).1 hrR
            exact hnom' p x p' q' q r hpx h2 hqr ⟨hx'.1.symm, hpp', hpq', hpq, hr'.1.symm,
              hx'.2.2.1, hx'.2.2.2, hx'.2.1, hrx.symm,
              hp'q', hqp'.symm, hr'.2.2.1.symm, hqq'.symm, hr'.2.2.2.symm, hr'.2.1.symm⟩
          by_cases hqx : adj q x
          · right; right
            refine ⟨x, hxR, hpx, hqx, fun r hrR hrx => ⟨?_, hq_no_other r hrR hrx⟩⟩
            intro hpr
            have hr' := (hR' r).1 hrR
            exact hnom' p r p' q' q x hpr h2 hqx ⟨hr'.1.symm, hpp', hpq', hpq, hx'.1.symm,
              hr'.2.2.1, hr'.2.2.2, hr'.2.1, hrx,
              hp'q', hqp'.symm, hx'.2.2.1.symm, hqq'.symm, hx'.2.2.2.symm, hx'.2.1.symm⟩
          · right; left
            intro r hrR
            by_cases hrx : r = x
            · rw [hrx]; exact hqx
            · exact hq_no_other r hrR hrx
      have handle_both_miss : ∀ u v w t : Fin 7,
          u ≠ v → u ≠ w → u ≠ t → v ≠ w → v ≠ t → w ≠ t →
          adj u v → adj w t →
          (∀ z : Fin 7, z ∈ R ↔ z ≠ u ∧ z ≠ v ∧ z ≠ w ∧ z ≠ t) →
          (∀ r ∈ R, ¬ adj u r) → (∀ r ∈ R, ¬ adj w r) →
          (∃ u₁ u₂ : Fin 7, u₁ ≠ u₂ ∧ ∀ x y, adj x y → x = u₁ ∨ x = u₂ ∨ y = u₁ ∨ y = u₂) ∨
          (∃ u₀ : Fin 7, ∃ I : Finset (Fin 7), I.card = 3 ∧ u₀ ∉ I ∧ ∀ x ∈ I, ∀ y, adj x y → y = u₀) ∨
          (∃ x y : Fin 7, x ≠ y ∧ (∀ z, ¬ adj x z) ∧ (∀ z, ¬ adj y z)) := by
        intro u v w t huv huw hut hvw hvt hwt _ _ hR' huR hwR
        have hmem4 : ∀ y : Fin 7, y ∈ R ∨ y = u ∨ y = v ∨ y = w ∨ y = t := by
          intro y; by_contra hc; push Not at hc
          exact hc.1 ((hR' y).2 ⟨hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩)
        have mk_star_R : ∀ s s' : Fin 7, (s = v ∧ s' = t ∨ s = t ∧ s' = v) →
            (∀ r ∈ R, ¬ adj s' r) →
            ∃ u₀ : Fin 7, ∃ I : Finset (Fin 7), I.card = 3 ∧ u₀ ∉ I ∧ ∀ x ∈ I, ∀ y, adj x y → y = u₀ := by
          intro s s' hss' hs'R
          refine ⟨s, R, hR_card, fun hsR => by
            have := (hR' s).1 hsR; rcases hss' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto, ?_⟩
          intro r hrR y hry
          by_contra hys
          rcases hmem4 y with hyR | hyu | hyv | hyw | hyt
          · exact hR_ind r hrR y hyR hry
          · exact huR r hrR (hsymm _ _ (hyu ▸ hry))
          · rcases hss' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hys hyv
            · exact hs'R r hrR (hsymm _ _ (hyv ▸ hry))
          · exact hwR r hrR (hsymm _ _ (hyw ▸ hry))
          · rcases hss' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hs'R r hrR (hsymm _ _ (hyt ▸ hry))
            · exact hys hyt
        by_cases huw_e : adj u w
        · -- Now {u, w} is an edge; check whether {v, t} has disjoint edges to R!
          by_cases hvR : ∀ r ∈ R, ¬ adj v r
          · exact Or.inr (Or.inl (mk_star_R t v (Or.inr ⟨rfl, rfl⟩) hvR))
          · push Not at hvR
            obtain ⟨x, hxR, hvx⟩ := hvR
            have hx' := (hR' x).1 hxR
            have ht_no : ∀ r ∈ R, r ≠ x → ¬ adj t r := by
              intro r hrR hrx htr
              have hr' := (hR' r).1 hrR
              exact hnom' u w v x t r huw_e hvx htr (by
                refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
                  first | exact huw | exact huw.symm | exact huv | exact huv.symm | exact hut | exact hut.symm
                        | exact hvw | exact hvw.symm | exact hvt | exact hvt.symm | exact hwt | exact hwt.symm
                        | exact hrx | exact hrx.symm
                        | exact hx'.1 | exact hx'.1.symm | exact hx'.2.1 | exact hx'.2.1.symm
                        | exact hx'.2.2.1 | exact hx'.2.2.1.symm | exact hx'.2.2.2 | exact hx'.2.2.2.symm
                        | exact hr'.1 | exact hr'.1.symm | exact hr'.2.1 | exact hr'.2.1.symm
                        | exact hr'.2.2.1 | exact hr'.2.2.1.symm | exact hr'.2.2.2 | exact hr'.2.2.2.symm)
            by_cases htx : adj t x
            · have hv_no : ∀ r ∈ R, r ≠ x → ¬ adj v r := by
                intro r hrR hrx hvr
                have hr' := (hR' r).1 hrR
                exact hnom' u w v r t x huw_e hvr htx (by
                  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
                    first | exact huw | exact huw.symm | exact huv | exact huv.symm | exact hut | exact hut.symm
                          | exact hvw | exact hvw.symm | exact hvt | exact hvt.symm | exact hwt | exact hwt.symm
                          | exact hrx | exact hrx.symm
                          | exact hx'.1 | exact hx'.1.symm | exact hx'.2.1 | exact hx'.2.1.symm
                          | exact hx'.2.2.1 | exact hx'.2.2.1.symm | exact hx'.2.2.2 | exact hx'.2.2.2.symm
                          | exact hr'.1 | exact hr'.1.symm | exact hr'.2.1 | exact hr'.2.1.symm
                          | exact hr'.2.2.1 | exact hr'.2.2.1.symm | exact hr'.2.2.2 | exact hr'.2.2.2.symm)
              right; right
              exact two_iso x hxR fun p hpR hpx q hpq => by
                rcases hmem4 q with hqR | hqu | hqv | hqw | hqt
                · exact hR_ind p hpR q hqR hpq
                · rw [hqu] at hpq; exact huR p hpR (hsymm _ _ hpq)
                · rw [hqv] at hpq; exact hv_no p hpR hpx (hsymm _ _ hpq)
                · rw [hqw] at hpq; exact hwR p hpR (hsymm _ _ hpq)
                · rw [hqt] at hpq; exact ht_no p hpR hpx (hsymm _ _ hpq)
            · have htR : ∀ r ∈ R, ¬ adj t r := fun r hrR =>
                if hrx : r = x then hrx ▸ htx else ht_no r hrR hrx
              exact Or.inr (Or.inl (mk_star_R v t (Or.inl ⟨rfl, rfl⟩) htR))
        · -- ¬ adj u w => {v, t} covers all edges!
          left
          refine ⟨v, t, hvt, fun x y hxy => ?_⟩
          by_contra hc; push Not at hc
          have hx3 : x ∈ R ∨ x = u ∨ x = w := by
            rcases hmem4 x with h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact absurd h hc.1
            · exact Or.inr (Or.inr h)
            · exact absurd h hc.2.1
          have hy3 : y ∈ R ∨ y = u ∨ y = w := by
            rcases hmem4 y with h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact absurd h hc.2.2.1
            · exact Or.inr (Or.inr h)
            · exact absurd h hc.2.2.2
          rcases hx3 with hxR | hxu | hxw <;> rcases hy3 with hyR | hyu | hyw
          · exact hR_ind x hxR y hyR hxy
          · rw [hyu] at hxy; exact huR x hxR (hsymm _ _ hxy)
          · rw [hyw] at hxy; exact hwR x hxR (hsymm _ _ hxy)
          · rw [hxu] at hxy; exact huR y hyR hxy
          · rw [hxu, hyu] at hxy; exact hirr u hxy
          · rw [hxu, hyw] at hxy; exact huw_e hxy
          · rw [hxw] at hxy; exact hwR y hyR hxy
          · rw [hxw, hyu] at hxy; exact huw_e (hsymm _ _ hxy)
          · rw [hxw, hyw] at hxy; exact hirr w hxy
      have handle_one_x_one_miss : ∀ p q w t x : Fin 7,
          p ≠ q → p ≠ w → p ≠ t → q ≠ w → q ≠ t → w ≠ t →
          adj p q → adj w t → x ∈ R → adj p x → adj q x →
          (∀ z : Fin 7, z ∈ R ↔ z ≠ p ∧ z ≠ q ∧ z ≠ w ∧ z ≠ t) →
          (∀ r ∈ R, r ≠ x → ¬ adj p r ∧ ¬ adj q r) →
          (∀ r ∈ R, ¬ adj w r) →
          (∃ u₀ : Fin 7, ∃ I : Finset (Fin 7), I.card = 3 ∧ u₀ ∉ I ∧ ∀ y ∈ I, ∀ z, adj y z → z = u₀) ∨
          (∃ y z : Fin 7, y ≠ z ∧ (∀ s, ¬ adj y s) ∧ (∀ s, ¬ adj z s)) := by
        intro p q w t x hpq hpw hpt hqw hqt hwt _ _ hxR hpx hqx hR' hpq_no hwR
        have hx' := (hR' x).1 hxR
        have hmem4 : ∀ v : Fin 7, v ∈ R ∨ v = p ∨ v = q ∨ v = w ∨ v = t := by
          intro v; by_contra hc; push Not at hc
          exact hc.1 ((hR' v).2 ⟨hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩)
        have hce : (R.erase x).card = 2 := by rw [Finset.card_erase_of_mem hxR, hR_card]
        obtain ⟨y, z, hyz, hEq⟩ := Finset.card_eq_two.1 hce
        have hy_er : y ∈ R.erase x := by rw [hEq]; simp
        have hz_er : z ∈ R.erase x := by rw [hEq]; simp
        have hyx : y ≠ x := (Finset.mem_erase.1 hy_er).1
        have hyR : y ∈ R := (Finset.mem_erase.1 hy_er).2
        have hzx : z ≠ x := (Finset.mem_erase.1 hz_er).1
        have hzR : z ∈ R := (Finset.mem_erase.1 hz_er).2
        have hy' := (hR' y).1 hyR
        have hz' := (hR' z).1 hzR
        by_cases htyz : ∃ s ∈ R, s ≠ x ∧ adj t s
        · obtain ⟨s, hsR, hsx, hts⟩ := htyz
          have hs' := (hR' s).1 hsR
          have hpw_no : ¬ adj p w := fun h =>
            hnom' p w q x t s h hqx hts (by
              refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
                first | exact hpq | exact hpq.symm | exact hpw | exact hpw.symm | exact hpt | exact hpt.symm
                      | exact hqw | exact hqw.symm | exact hqt | exact hqt.symm | exact hwt | exact hwt.symm
                      | exact hsx | exact hsx.symm
                      | exact hx'.1 | exact hx'.1.symm | exact hx'.2.1 | exact hx'.2.1.symm
                      | exact hx'.2.2.1 | exact hx'.2.2.1.symm | exact hx'.2.2.2 | exact hx'.2.2.2.symm
                      | exact hs'.1 | exact hs'.1.symm | exact hs'.2.1 | exact hs'.2.1.symm
                      | exact hs'.2.2.1 | exact hs'.2.2.1.symm | exact hs'.2.2.2 | exact hs'.2.2.2.symm)
          have hqw_no : ¬ adj q w := fun h =>
            hnom' q w p x t s h hpx hts (by
              refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
                first | exact hpq | exact hpq.symm | exact hpw | exact hpw.symm | exact hpt | exact hpt.symm
                      | exact hqw | exact hqw.symm | exact hqt | exact hqt.symm | exact hwt | exact hwt.symm
                      | exact hsx | exact hsx.symm
                      | exact hx'.1 | exact hx'.1.symm | exact hx'.2.1 | exact hx'.2.1.symm
                      | exact hx'.2.2.1 | exact hx'.2.2.1.symm | exact hx'.2.2.2 | exact hx'.2.2.2.symm
                      | exact hs'.1 | exact hs'.1.symm | exact hs'.2.1 | exact hs'.2.1.symm
                      | exact hs'.2.2.1 | exact hs'.2.2.1.symm | exact hs'.2.2.2 | exact hs'.2.2.2.symm)
          left
          refine ⟨t, {w, y, z}, ?_, ?_, ?_⟩
          · simp [hyz, hy'.2.2.1.symm, hz'.2.2.1.symm]
          · simp [hwt.symm, hy'.2.2.2.symm, hz'.2.2.2.symm]
          · intro u hu v huv
            by_contra hvt
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with huw | huy | huz
            · rcases hmem4 v with hvR | hvp | hvq | hvw | hvtt
              · rw [huw] at huv; exact hwR v hvR huv
              · rw [huw, hvp] at huv; exact hpw_no (hsymm _ _ huv)
              · rw [huw, hvq] at huv; exact hqw_no (hsymm _ _ huv)
              · rw [huw, hvw] at huv; exact hirr w huv
              · exact hvt hvtt
            · rcases hmem4 v with hvR | hvp | hvq | hvw | hvtt
              · rw [huy] at huv; exact hR_ind y hyR v hvR huv
              · rw [huy, hvp] at huv; exact (hpq_no y hyR hyx).1 (hsymm _ _ huv)
              · rw [huy, hvq] at huv; exact (hpq_no y hyR hyx).2 (hsymm _ _ huv)
              · rw [huy, hvw] at huv; exact hwR y hyR (hsymm _ _ huv)
              · exact hvt hvtt
            · rcases hmem4 v with hvR | hvp | hvq | hvw | hvtt
              · rw [huz] at huv; exact hR_ind z hzR v hvR huv
              · rw [huz, hvp] at huv; exact (hpq_no z hzR hzx).1 (hsymm _ _ huv)
              · rw [huz, hvq] at huv; exact (hpq_no z hzR hzx).2 (hsymm _ _ huv)
              · rw [huz, hvw] at huv; exact hwR z hzR (hsymm _ _ huv)
              · exact hvt hvtt
        · push Not at htyz
          right
          exact two_iso x hxR fun u huR hux v huv => by
            rcases hmem4 v with hvR | hvp | hvq | hvw | hvt
            · exact hR_ind u huR v hvR huv
            · rw [hvp] at huv; exact (hpq_no u huR hux).1 (hsymm _ _ huv)
            · rw [hvq] at huv; exact (hpq_no u huR hux).2 (hsymm _ _ huv)
            · rw [hvw] at huv; exact hwR u huR (hsymm _ _ huv)
            · rw [hvt] at huv; exact htyz u huR hux (hsymm _ _ huv)
      have hR_cd : ∀ z : Fin 7, z ∈ R ↔ z ≠ c ∧ z ≠ d ∧ z ≠ a ∧ z ≠ b := by
        intro z; rw [hmemR]; tauto
      have hAB := pair_dich a b c d hab hca.symm hda.symm hcb.symm hdb.symm hcd hab_e hcd_e hmemR
      have hCD := pair_dich c d a b hcd hca hcb hda hdb hab hcd_e hab_e hR_cd
      rcases hAB with haR | hbR | ⟨x, hxR, hax, hbx, hab_no⟩ <;>
      rcases hCD with hcR | hdR | ⟨w, hwR', hcw, hdw, hcd_no⟩
      · rcases handle_both_miss a b c d hab hca.symm hda.symm hcb.symm hdb.symm hcd hab_e hcd_e hmemR haR hcR with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
      · rcases handle_both_miss a b d c hab hda.symm hca.symm hdb.symm hcb.symm hcd.symm hab_e (hsymm c d hcd_e)
          (fun z => by rw [hmemR]; tauto) haR hdR with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
      · rcases handle_one_x_one_miss c d a b w hcd hca hcb hda hdb hab hcd_e hab_e hwR' hcw hdw hR_cd hcd_no haR with h2 | h3
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
      · rcases handle_both_miss b a c d hab.symm hcb.symm hdb.symm hca.symm hda.symm hcd (hsymm a b hab_e) hcd_e
          (fun z => by rw [hmemR]; tauto) hbR hcR with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
      · rcases handle_both_miss b a d c hab.symm hdb.symm hcb.symm hda.symm hca.symm hcd.symm (hsymm a b hab_e) (hsymm c d hcd_e)
          (fun z => by rw [hmemR]; tauto) hbR hdR with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
      · rcases handle_one_x_one_miss c d b a w hcd hcb hca hdb hda hab.symm hcd_e (hsymm a b hab_e) hwR' hcw hdw
          (fun z => by rw [hR_cd]; tauto) hcd_no hbR with h2 | h3
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
      · rcases handle_one_x_one_miss a b c d x hab hca.symm hda.symm hcb.symm hdb.symm hcd hab_e hcd_e hxR hax hbx hmemR hab_no hcR with h2 | h3
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
      · rcases handle_one_x_one_miss a b d c x hab hda.symm hca.symm hdb.symm hcb.symm hcd.symm hab_e (hsymm c d hcd_e) hxR hax hbx
          (fun z => by rw [hmemR]; tauto) hab_no hdR with h2 | h3
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
      · have hmem4 : ∀ v : Fin 7, v ∈ R ∨ v = a ∨ v = b ∨ v = c ∨ v = d := by
          intro v; by_contra hc; push Not at hc
          exact hc.1 ((hmemR v).2 ⟨hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩)
        by_cases hxw : x = w
        · subst hxw
          exact Or.inr (Or.inr (Or.inl (two_iso x hxR fun u huR hux v huv => by
            rcases hmem4 v with hvR | hva | hvb | hvc | hvd
            · exact hR_ind u huR v hvR huv
            · exact (hab_no u huR hux).1 (hsymm _ _ (hva ▸ huv))
            · exact (hab_no u huR hux).2 (hsymm _ _ (hvb ▸ huv))
            · exact (hcd_no u huR hux).1 (hsymm _ _ (hvc ▸ huv))
            · exact (hcd_no u huR hux).2 (hsymm _ _ (hvd ▸ huv)))))
        · have hcard1 : ((R.erase x).erase w).card = 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hxw, hwR'⟩),
                Finset.card_erase_of_mem hxR, hR_card]
          obtain ⟨y, hyEq⟩ := Finset.card_eq_one.1 hcard1
          have hy_mem : y ∈ (R.erase x).erase w := by rw [hyEq]; simp
          have hyw : y ≠ w := (Finset.mem_erase.1 hy_mem).1
          have hyx : y ≠ x := (Finset.mem_erase.1 (Finset.mem_erase.1 hy_mem).2).1
          have hyR : y ∈ R := (Finset.mem_erase.1 (Finset.mem_erase.1 hy_mem).2).2
          have hy' := (hmemR y).1 hyR
          have hx' := (hmemR x).1 hxR
          have hw' := (hmemR w).1 hwR'
          right; right; right
          refine ⟨y, {a, b, x}, {c, d, w},
            by simp [hab, hx'.1.symm, hx'.2.1.symm],
            by simp [hcd, hw'.2.2.1.symm, hw'.2.2.2.symm],
            by simp [hy'.1, hy'.2.1, hyx],
            by simp [hy'.2.2.1, hy'.2.2.2, hyw],
            ?_, ?_, ?_⟩
          · rw [Finset.disjoint_left]; intro z hzT hzU
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzT hzU
            rcases hzT with hz | hz | hz <;> rcases hzU with h | h | h
            · exact hca (h.symm.trans hz)
            · exact hda (h.symm.trans hz)
            · exact hw'.1 (h.symm.trans hz)
            · exact hcb (h.symm.trans hz)
            · exact hdb (h.symm.trans hz)
            · exact hw'.2.1 (h.symm.trans hz)
            · exact hx'.2.2.1 (hz.symm.trans h)
            · exact hx'.2.2.2 (hz.symm.trans h)
            · exact hxw (hz.symm.trans h)
          · intro z hyz
            rcases hmem4 z with hzR | hza | hzb | hzc | hzd
            · exact hR_ind y hyR z hzR hyz
            · rw [hza] at hyz; exact (hab_no y hyR hyx).1 (hsymm _ _ hyz)
            · rw [hzb] at hyz; exact (hab_no y hyR hyx).2 (hsymm _ _ hyz)
            · rw [hzc] at hyz; exact (hcd_no y hyR hyw).1 (hsymm _ _ hyz)
            · rw [hzd] at hyz; exact (hcd_no y hyR hyw).2 (hsymm _ _ hyz)
          · intro u huT v hvU huv
            simp only [Finset.mem_insert, Finset.mem_singleton] at huT hvU
            rcases huT with hu | hu | hu <;> rcases hvU with hv | hv | hv
            · rw [hu, hv] at huv
              exact hnom' a c b x d w huv hbx hdw (by
                refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
                  first | exact hab | exact hab.symm | exact hcd | exact hcd.symm | exact hxw | exact hxw.symm
                        | exact hca | exact hca.symm | exact hda | exact hda.symm
                        | exact hcb | exact hcb.symm | exact hdb | exact hdb.symm
                        | exact hx'.1 | exact hx'.1.symm | exact hx'.2.1 | exact hx'.2.1.symm
                        | exact hx'.2.2.1 | exact hx'.2.2.1.symm | exact hx'.2.2.2 | exact hx'.2.2.2.symm
                        | exact hw'.1 | exact hw'.1.symm | exact hw'.2.1 | exact hw'.2.1.symm
                        | exact hw'.2.2.1 | exact hw'.2.2.1.symm | exact hw'.2.2.2 | exact hw'.2.2.2.symm)
            · rw [hu, hv] at huv
              exact hnom' a d b x c w huv hbx hcw (by
                refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
                  first | exact hab | exact hab.symm | exact hcd | exact hcd.symm | exact hxw | exact hxw.symm
                        | exact hca | exact hca.symm | exact hda | exact hda.symm
                        | exact hcb | exact hcb.symm | exact hdb | exact hdb.symm
                        | exact hx'.1 | exact hx'.1.symm | exact hx'.2.1 | exact hx'.2.1.symm
                        | exact hx'.2.2.1 | exact hx'.2.2.1.symm | exact hx'.2.2.2 | exact hx'.2.2.2.symm
                        | exact hw'.1 | exact hw'.1.symm | exact hw'.2.1 | exact hw'.2.1.symm
                        | exact hw'.2.2.1 | exact hw'.2.2.1.symm | exact hw'.2.2.2 | exact hw'.2.2.2.symm)
            · rw [hu, hv] at huv; exact (hab_no w hwR' (Ne.symm hxw)).1 huv
            · rw [hu, hv] at huv
              exact hnom' b c a x d w huv hax hdw (by
                refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
                  first | exact hab | exact hab.symm | exact hcd | exact hcd.symm | exact hxw | exact hxw.symm
                        | exact hca | exact hca.symm | exact hda | exact hda.symm
                        | exact hcb | exact hcb.symm | exact hdb | exact hdb.symm
                        | exact hx'.1 | exact hx'.1.symm | exact hx'.2.1 | exact hx'.2.1.symm
                        | exact hx'.2.2.1 | exact hx'.2.2.1.symm | exact hx'.2.2.2 | exact hx'.2.2.2.symm
                        | exact hw'.1 | exact hw'.1.symm | exact hw'.2.1 | exact hw'.2.1.symm
                        | exact hw'.2.2.1 | exact hw'.2.2.1.symm | exact hw'.2.2.2 | exact hw'.2.2.2.symm)
            · rw [hu, hv] at huv
              exact hnom' b d a x c w huv hax hcw (by
                refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
                  first | exact hab | exact hab.symm | exact hcd | exact hcd.symm | exact hxw | exact hxw.symm
                        | exact hca | exact hca.symm | exact hda | exact hda.symm
                        | exact hcb | exact hcb.symm | exact hdb | exact hdb.symm
                        | exact hx'.1 | exact hx'.1.symm | exact hx'.2.1 | exact hx'.2.1.symm
                        | exact hx'.2.2.1 | exact hx'.2.2.1.symm | exact hx'.2.2.2 | exact hx'.2.2.2.symm
                        | exact hw'.1 | exact hw'.1.symm | exact hw'.2.1 | exact hw'.2.1.symm
                        | exact hw'.2.2.1 | exact hw'.2.2.1.symm | exact hw'.2.2.2 | exact hw'.2.2.2.symm)
            · rw [hu, hv] at huv; exact (hab_no w hwR' (Ne.symm hxw)).2 huv
            · rw [hu, hv] at huv; exact (hcd_no x hxR hxw).1 (hsymm _ _ huv)
            · rw [hu, hv] at huv; exact (hcd_no x hxR hxw).2 (hsymm _ _ huv)
            · rw [hu, hv] at huv; exact hR_ind x hxR w hwR' huv
    · push Not at hE2
      left
      refine ⟨a, b, hab, fun x y hxy => ?_⟩
      by_contra hc; push Not at hc
      exact hE2 x y hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hxy
  · push Not at hE1
    exact Or.inr (Or.inr (Or.inl ⟨0, 1, by decide, hE1 0, hE1 1⟩))

/-! ## Step 3: Uniqueness of the `(32, 24, 4, 7)` link -/

private theorem triangle_reg8_eq_4 (e : Fin 7 → Fin 7 → ℕ) (T : Finset (Fin 7))
    (hT : T.card = 3) (hdeg : ∀ j ∈ T, ∑ k ∈ T.erase j, e j k = 8)
    (hsym : ∀ i j, e i j = e j i) :
    ∀ i ∈ T, ∀ j ∈ T, i ≠ j → e i j = 4 := by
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
  have s10 := hsym t₁ t₀
  have s20 := hsym t₂ t₀
  have s21 := hsym t₂ t₁
  have h01_4 : e t₀ t₁ = 4 := by omega
  have h02_4 : e t₀ t₂ = 4 := by omega
  have h12_4 : e t₁ t₂ = 4 := by omega
  intro i hi j hj hij
  rw [hEq] at hi hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  · exact absurd rfl hij
  · exact h01_4
  · exact h02_4
  · rw [s10]; exact h01_4
  · exact absurd rfl hij
  · exact h12_4
  · rw [s20]; exact h02_4
  · rw [s21]; exact h12_4
  · exact absurd rfl hij

/-- Unique canonical structure of any `(32, 24, 4)`-covering with `7` blocks. -/
theorem link_32_24_4_7_unique {α : Type*} [DecidableEq α]
    (V' : Finset α) (hV' : V'.card = 32)
    (L : Fin 7 → Finset α) (hcov : IsCovering V' 24 4 univ L) :
    ∃ (a : Fin 7) (A : Finset α) (G : Fin 6 → Finset α) (t : Fin 3 → Fin 7) (u : Fin 3 → Fin 7),
      A ⊆ V' ∧ A.card = 8 ∧
      (∀ g, G g ⊆ V' ∧ (G g).card = 4) ∧
      (∀ g, Disjoint A (G g)) ∧
      (∀ g₁ g₂, g₁ ≠ g₂ → Disjoint (G g₁) (G g₂)) ∧
      A ∪ univ.biUnion G = V' ∧
      Function.Injective t ∧ Function.Injective u ∧
      (∀ i, t i ≠ a) ∧ (∀ i, u i ≠ a) ∧ (∀ i j, t i ≠ u j) ∧
      (∀ q ∈ A, ∀ j : Fin 7, q ∉ L j ↔ j = a) ∧
      (∀ q ∈ G 0, ∀ j : Fin 7, q ∉ L j ↔ j = t 0 ∨ j = t 1) ∧
      (∀ q ∈ G 1, ∀ j : Fin 7, q ∉ L j ↔ j = t 0 ∨ j = t 2) ∧
      (∀ q ∈ G 2, ∀ j : Fin 7, q ∉ L j ↔ j = t 1 ∨ j = t 2) ∧
      (∀ q ∈ G 3, ∀ j : Fin 7, q ∉ L j ↔ j = u 0 ∨ j = u 1) ∧
      (∀ q ∈ G 4, ∀ j : Fin 7, q ∉ L j ↔ j = u 0 ∨ j = u 2) ∧
      (∀ q ∈ G 5, ∀ j : Fin 7, q ∉ L j ↔ j = u 1 ∨ j = u 2) := by
  classical
  let miss : α → Finset (Fin 7) := fun q => univ.filter fun j : Fin 7 => q ∉ L j
  have hmiss_le : ∀ q ∈ V', (miss q).card ≤ 2 := by
    intro q hq
    have hdeg := link_covering hcov hq
    have hVq : (V'.erase q).card = 31 := by rw [Finset.card_erase_of_mem hq, hV']
    have h5 := lb_31_23_3 hVq hdeg
    have hpart : (univ.filter fun j : Fin 7 => q ∈ L j).card + (miss q).card = 7 := by
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin 7))) (p := fun j => q ∈ L j)
      simpa [miss] using this
    omega
  have hcol_miss : ∀ j : Fin 7, (V'.filter fun q => j ∈ miss q).card = 8 := by
    intro j
    have hpart : (V'.filter fun q => q ∈ L j).card + (V'.filter fun q => q ∉ L j).card = 32 := by
      rw [Finset.card_filter_add_card_filter_not, hV']
    have hL : V'.filter (fun q => q ∈ L j) = L j := by
      ext q; simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨(hcov.1 j (mem_univ j)).1 h, h⟩⟩
    rw [hL, (hcov.1 j (mem_univ j)).2] at hpart
    have hEq : V'.filter (fun q => j ∈ miss q) = V'.filter (fun q => q ∉ L j) := by
      ext q; simp [miss]
    rw [hEq]; omega
  have hsum_miss : ∑ q ∈ V', (miss q).card = 56 := by
    simp only [miss, Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ j : Fin 7, ∑ q ∈ V', (if q ∉ L j then (1 : ℕ) else 0) = 8 := by
      intro j
      rw [← Finset.card_filter]
      have h := hcol_miss j
      have hEq : V'.filter (fun q => j ∈ miss q) = V'.filter (fun q => q ∉ L j) := by
        ext q; simp [miss]
      rw [← hEq]; exact h
    rw [Finset.sum_congr rfl fun j _ => this j]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rfl
  let s : Fin 7 → ℕ := fun j => (V'.filter fun q => miss q = {j}).card
  let e : Fin 7 → Fin 7 → ℕ := fun i j => if i = j then 0 else (V'.filter fun q => miss q = {i, j}).card
  have he_sym : ∀ i j, e i j = e j i := by
    intro i j
    by_cases h : i = j
    · subst h; simp [e]
    · simp only [e, h, Ne.symm h, ↓reduceIte]
      congr 1; ext q; simp [Finset.pair_comm]
  have hsum_s_le : ∑ j : Fin 7, s j ≤ 8 := by
    have h012 : ∀ q ∈ V', (miss q).card = 0 ∨ (miss q).card = 1 ∨ (miss q).card = 2 := by
      intro q hq; have := hmiss_le q hq; omega
    let V0 := V'.filter fun q => (miss q).card = 0
    let V1 := V'.filter fun q => (miss q).card = 1
    let V2 := V'.filter fun q => (miss q).card = 2
    have hcard_sum : V0.card + V1.card + V2.card = 32 := by
      have h := Finset.card_eq_sum_card_fiberwise (s := V') (f := fun q => (miss q).card)
        (t := ({0, 1, 2} : Finset ℕ)) (fun q hq => by
          have := h012 q hq
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
          exact this)
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 2 by decide,
        or_self, not_false_eq_true, ↓reduceIte] at h
      rw [hV'] at h
      change 32 = V0.card + (V1.card + V2.card) at h
      omega
    have hmiss_sum2 : V1.card + 2 * V2.card = 56 := by
      have h := Finset.sum_fiberwise_of_maps_to (s := V') (t := ({0, 1, 2} : Finset ℕ))
        (g := fun q => (miss q).card) (f := fun q => (miss q).card)
        (fun q hq => by
          have := h012 q hq
          simp only [Finset.mem_insert, Finset.mem_singleton]; exact this)
      rw [hsum_miss] at h
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 2 by decide,
        or_self, not_false_eq_true, ↓reduceIte] at h
      have hs0 : ∑ q ∈ V0, (miss q).card = 0 := Finset.sum_eq_zero fun q hq => (Finset.mem_filter.1 hq).2
      have hs1 : ∑ q ∈ V1, (miss q).card = V1.card := by
        calc ∑ q ∈ V1, (miss q).card = ∑ _q ∈ V1, 1 := Finset.sum_congr rfl fun q hq => (Finset.mem_filter.1 hq).2
          _ = V1.card := by simp
      have hs2 : ∑ q ∈ V2, (miss q).card = 2 * V2.card := by
        calc ∑ q ∈ V2, (miss q).card = ∑ _q ∈ V2, 2 := Finset.sum_congr rfl fun q hq => (Finset.mem_filter.1 hq).2
          _ = 2 * V2.card := by simp [Nat.mul_comm]
      change ∑ q ∈ V0, (miss q).card + (∑ q ∈ V1, (miss q).card + ∑ q ∈ V2, (miss q).card) = 56 at h
      rw [hs0, hs1, hs2] at h; omega
    have hV1_eq : V1.card = ∑ j : Fin 7, s j := by
      have hf : V1.card = ∑ j : Fin 7, (V1.filter fun q => miss q = {j}).card := by
        have hdisj : Set.PairwiseDisjoint (↑(univ : Finset (Fin 7))) (fun j => V1.filter fun q => miss q = {j}) := by
          intro i _ j _ hij
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro q hqi hqj
          have h1 := (Finset.mem_filter.1 hqi).2
          have h2 := (Finset.mem_filter.1 hqj).2
          have : ({i} : Finset (Fin 7)) = {j} := h1.symm.trans h2
          exact hij (Finset.singleton_injective this)
        rw [← Finset.card_biUnion hdisj]
        congr 1; ext q
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · intro hq
          obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (Finset.mem_filter.1 hq).2
          exact ⟨j, hq, hj⟩
        · rintro ⟨_, hq, _⟩; exact hq
      rw [hf]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (V1.filter fun q => miss q = {j}).card = (V'.filter fun q => miss q = {j}).card
      congr 1; ext q
      simp only [V1, Finset.mem_filter]
      exact ⟨fun ⟨⟨hq, _⟩, hm⟩ => ⟨hq, hm⟩, fun ⟨hq, hm⟩ => ⟨⟨hq, by simp [hm]⟩, hm⟩⟩
    omega
  have hdeg_eq : ∀ j : Fin 7, s j + ∑ k ∈ univ.erase j, e j k = 8 := by
    intro j
    have hS : V'.filter (fun q => j ∈ miss q) =
        (V'.filter fun q => miss q = {j}) ∪
        (univ.erase j).biUnion (fun k => V'.filter fun q => miss q = {j, k}) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase,
        Finset.mem_univ, and_true]
      constructor
      · rintro ⟨hq, hj⟩
        have hle := hmiss_le q hq
        have hpos : 0 < (miss q).card := Finset.card_pos.2 ⟨j, hj⟩
        rcases (show (miss q).card = 1 ∨ (miss q).card = 2 by omega) with h1 | h2
        · obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h1
          rw [hx, Finset.mem_singleton] at hj
          subst hj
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
            rw [hk, Finset.mem_singleton] at this
            exact Or.inr this
          · rintro (rfl | rfl)
            · exact hj
            · exact (Finset.mem_erase.1 (by rw [hk]; simp)).2
      · rintro (⟨hq, hm⟩ | ⟨k, _, hq, hm⟩)
        · exact ⟨hq, by simp [hm]⟩
        · exact ⟨hq, by simp [hm]⟩
    have hdisj_bi : Set.PairwiseDisjoint (↑(univ.erase j))
        (fun k => V'.filter fun q => miss q = {j, k}) := by
      intro k₁ hk₁ k₂ hk₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro q h1 h2
      have hm1 := (Finset.mem_filter.1 h1).2
      have hm2 := (Finset.mem_filter.1 h2).2
      have heq : ({j, k₁} : Finset (Fin 7)) = {j, k₂} := hm1.symm.trans hm2
      have : k₁ ∈ ({j, k₂} : Finset (Fin 7)) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact (Finset.mem_erase.1 (Finset.mem_coe.1 hk₁)).1 rfl
      · exact hne rfl
    have hdisj_top : Disjoint (V'.filter fun q => miss q = {j})
        ((univ.erase j).biUnion fun k => V'.filter fun q => miss q = {j, k}) := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      have hm1 := (Finset.mem_filter.1 h1).2
      obtain ⟨k, hk, hqk⟩ := Finset.mem_biUnion.1 h2
      have hm2 := (Finset.mem_filter.1 hqk).2
      have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
      have : ({j} : Finset (Fin 7)).card = ({j, k} : Finset (Fin 7)).card := by rw [← hm1, ← hm2]
      simp [hkj.symm] at this
    have hc := congrArg Finset.card hS
    rw [hcol_miss j, Finset.card_union_of_disjoint hdisj_top, Finset.card_biUnion hdisj_bi] at hc
    have hsum_e : ∑ k ∈ univ.erase j, e j k =
        ∑ k ∈ univ.erase j, (V'.filter fun q => miss q = {j, k}).card := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hne : j ≠ k := (Finset.mem_erase.1 hk).1.symm
      simp [e, hne]
    rw [hsum_e]
    exact hc.symm
  let adj : Fin 7 → Fin 7 → Prop := fun i j => i ≠ j ∧ 0 < e i j
  have hsymm : ∀ i j, adj i j → adj j i := fun i j ⟨hne, hp⟩ => ⟨hne.symm, by rw [he_sym]; exact hp⟩
  have hirr : ∀ i, ¬ adj i i := fun i ⟨h, _⟩ => h rfl
  have hnom : ∀ a b c d e' f : Fin 7,
      a ≠ b → a ≠ c → a ≠ d → a ≠ e' → a ≠ f →
      b ≠ c → b ≠ d → b ≠ e' → b ≠ f →
      c ≠ d → c ≠ e' → c ≠ f →
      d ≠ e' → d ≠ f → e' ≠ f →
      adj a b → adj c d → adj e' f → False := by
    intro a b c d e' f hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef h1 h2 h3
    -- Extract 3 points realizing {a,b}, {c,d}, {e',f}, plus 1 point missing the 7th block g!
    have ex_pt : ∀ i j, adj i j → ∃ q ∈ V', miss q = {i, j} := by
      intro i j ⟨hne, hp⟩
      simp only [e, hne, ↓reduceIte] at hp
      obtain ⟨q, hq⟩ := Finset.card_pos.1 hp
      exact ⟨q, (Finset.mem_filter.1 hq).1, (Finset.mem_filter.1 hq).2⟩
    obtain ⟨q1, hq1V, hq1m⟩ := ex_pt a b h1
    obtain ⟨q2, hq2V, hq2m⟩ := ex_pt c d h2
    obtain ⟨q3, hq3V, hq3m⟩ := ex_pt e' f h3
    have hcard6 : ({a, b, c, d, e', f} : Finset (Fin 7)).card = 6 := by
      simp [hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef]
    have hcard1 : (univ \ ({a, b, c, d, e', f} : Finset (Fin 7))).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcard6]
    obtain ⟨g, hgEq⟩ := Finset.card_eq_one.1 hcard1
    have hg_not : g ∉ ({a, b, c, d, e', f} : Finset (Fin 7)) :=
      (Finset.mem_sdiff.1 (by rw [hgEq]; simp)).2
    have hgc : (V'.filter fun q => g ∈ miss q).card = 8 := hcol_miss g
    obtain ⟨q4, hq4⟩ := Finset.card_pos.1 (by omega : 0 < (V'.filter fun q => g ∈ miss q).card)
    have hq4V : q4 ∈ V' := (Finset.mem_filter.1 hq4).1
    have hq4g : g ∈ miss q4 := (Finset.mem_filter.1 hq4).2
    let S : Finset α := {q1, q2, q3, q4}
    have hSV : S ⊆ V' := by
      intro x hx
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    obtain ⟨T, hST, hTV, hTc⟩ := extend_to_card hSV (by
      calc S.card ≤ 4 := Finset.card_le_four) (by omega)
    obtain ⟨j, _, hjT⟩ := hcov.2 T hTV hTc
    have hnot_mem : ∀ x ∈ S, j ∉ miss x := fun x hx hxm =>
      (Finset.mem_filter.1 hxm).2 (hjT (hST hx))
    have hja : j ≠ a := fun h => hnot_mem q1 (by simp [S]) (by simp [hq1m, h])
    have hjb : j ≠ b := fun h => hnot_mem q1 (by simp [S]) (by simp [hq1m, h])
    have hjc : j ≠ c := fun h => hnot_mem q2 (by simp [S]) (by simp [hq2m, h])
    have hjd : j ≠ d := fun h => hnot_mem q2 (by simp [S]) (by simp [hq2m, h])
    have hje : j ≠ e' := fun h => hnot_mem q3 (by simp [S]) (by simp [hq3m, h])
    have hjf : j ≠ f := fun h => hnot_mem q3 (by simp [S]) (by simp [hq3m, h])
    have hjg : j ≠ g := fun h => hnot_mem q4 (by simp [S]) (by simpa [h] using hq4g)
    have hj_in : j ∈ univ \ ({a, b, c, d, e', f} : Finset (Fin 7)) := by
      simp [hja, hjb, hjc, hjd, hje, hjf]
    rw [hgEq, Finset.mem_singleton] at hj_in
    exact hjg hj_in
  -- Apply no_three_matching_7 and rule out Cases 1, 2, 3 by degree counting!
  rcases no_three_matching_7 adj hsymm hirr hnom with
    ⟨u₁, u₂, hu12, hvc⟩ | ⟨u, I, hIc, huI, hI_only⟩ | ⟨x, y, hxy, hx_iso, hy_iso⟩ |
    ⟨a, T, U, hTc, hUc, haT, haU, hTU_disj, ha_iso, hTU_no⟩
  · -- Case 1: 40 ≤ 24 contradiction
    let I := (univ.erase u₁).erase u₂
    have hIc : I.card = 5 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hu12.symm, mem_univ _⟩),
          Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hrow : ∀ x ∈ I, s x + e x u₁ + e x u₂ = 8 := by
      intro x hx
      have hxu2 : x ≠ u₂ := (Finset.mem_erase.1 hx).1
      have hxu1 : x ≠ u₁ := (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1
      have hzero : ∀ k ∈ univ.erase x, k ≠ u₁ → k ≠ u₂ → e x k = 0 := by
        intro k hk hku1 hku2
        by_contra hnz
        have hpos : 0 < e x k := Nat.pos_of_ne_zero hnz
        have hne : x ≠ k := (Finset.mem_erase.1 hk).1.symm
        rcases hvc x k ⟨hne, hpos⟩ with rfl | rfl | rfl | rfl
        · exact hxu1 rfl
        · exact hxu2 rfl
        · exact hku1 rfl
        · exact hku2 rfl
      have hsub : ({u₁, u₂} : Finset (Fin 7)) ⊆ univ.erase x := by
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> exact Finset.mem_erase.2 ⟨by tauto, mem_univ _⟩
      have hsum_eq : ∑ k ∈ univ.erase x, e x k = e x u₁ + e x u₂ := by
        rw [← Finset.sum_subset hsub (fun k hk hnot => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          exact hzero k hk hnot.1 hnot.2), Finset.sum_pair hu12]
      have hd := hdeg_eq x; rw [hsum_eq] at hd; omega
    have h40 : ∑ x ∈ I, (s x + e x u₁ + e x u₂) = 40 := by
      rw [Finset.sum_congr rfl hrow]; simp [hIc]
    have hsI : ∑ x ∈ I, s x ≤ 8 :=
      (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans hsum_s_le
    have hu1_le : ∑ x ∈ I, e x u₁ ≤ 8 := by
      calc ∑ x ∈ I, e x u₁ = ∑ x ∈ I, e u₁ x := Finset.sum_congr rfl fun x _ => he_sym x u₁
        _ ≤ ∑ x ∈ univ.erase u₁, e u₁ x :=
            Finset.sum_le_sum_of_subset (fun x hx => Finset.mem_erase.2 ⟨(Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1, mem_univ _⟩)
        _ ≤ s u₁ + ∑ x ∈ univ.erase u₁, e u₁ x := Nat.le_add_left _ _
        _ = 8 := hdeg_eq u₁
    have hu2_le : ∑ x ∈ I, e x u₂ ≤ 8 := by
      calc ∑ x ∈ I, e x u₂ = ∑ x ∈ I, e u₂ x := Finset.sum_congr rfl fun x _ => he_sym x u₂
        _ ≤ ∑ x ∈ univ.erase u₂, e u₂ x :=
            Finset.sum_le_sum_of_subset (fun x hx => Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hx).1, mem_univ _⟩)
        _ ≤ s u₂ + ∑ x ∈ univ.erase u₂, e u₂ x := Nat.le_add_left _ _
        _ = 8 := hdeg_eq u₂
    simp only [Finset.sum_add_distrib] at h40
    omega
  · -- Case 2: 24 ≤ 16 contradiction
    have hrow : ∀ x ∈ I, s x + e x u = 8 := by
      intro x hx
      have hxu : x ≠ u := fun h => huI (h ▸ hx)
      have hzero : ∀ k ∈ univ.erase x, k ≠ u → e x k = 0 := by
        intro k hk hku
        by_contra hnz
        exact hku (hI_only x hx k ⟨(Finset.mem_erase.1 hk).1.symm, Nat.pos_of_ne_zero hnz⟩)
      have hsub : ({u} : Finset (Fin 7)) ⊆ univ.erase x :=
        Finset.singleton_subset_iff.2 (Finset.mem_erase.2 ⟨hxu.symm, mem_univ _⟩)
      have hsum_eq : ∑ k ∈ univ.erase x, e x k = e x u := by
        rw [← Finset.sum_subset hsub (fun k hk hnot =>
          hzero k hk (Finset.notMem_singleton.1 hnot)), Finset.sum_singleton]
      have hd := hdeg_eq x; rw [hsum_eq] at hd; exact hd
    have h24 : ∑ x ∈ I, (s x + e x u) = 24 := by
      rw [Finset.sum_congr rfl hrow]; simp [hIc]
    have hsI : ∑ x ∈ I, s x ≤ 8 :=
      (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans hsum_s_le
    have hu_le : ∑ x ∈ I, e x u ≤ 8 := by
      calc ∑ x ∈ I, e x u = ∑ x ∈ I, e u x := Finset.sum_congr rfl fun x _ => he_sym x u
        _ ≤ ∑ x ∈ univ.erase u, e u x :=
            Finset.sum_le_sum_of_subset (fun x hx => Finset.mem_erase.2 ⟨fun h => huI (h ▸ hx), mem_univ _⟩)
        _ ≤ s u + ∑ x ∈ univ.erase u, e u x := Nat.le_add_left _ _
        _ = 8 := hdeg_eq u
    simp only [Finset.sum_add_distrib] at h24
    omega
  · -- Case 3: two isolated vertices => s x + s y = 16 ≤ 8 contradiction
    have hiso_s : ∀ p : Fin 7, (∀ z, ¬ adj p z) → s p = 8 := by
      intro p hp
      have hzero : ∀ k ∈ univ.erase p, e p k = 0 := by
        intro k hk; by_contra hnz
        exact hp k ⟨(Finset.mem_erase.1 hk).1.symm, Nat.pos_of_ne_zero hnz⟩
      have hd := hdeg_eq p
      rw [Finset.sum_eq_zero hzero, add_zero] at hd; exact hd
    have hsx := hiso_s x hx_iso
    have hsy := hiso_s y hy_iso
    have hle : s x + s y ≤ ∑ j : Fin 7, s j := by
      rw [← Finset.sum_pair hxy]
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    omega
  · -- Case 4: unique link! a isolated (s a = 8), all other s j = 0, T & U are 4-multiplicity triangles!
    have hsa : s a = 8 := by
      have hzero : ∀ k ∈ univ.erase a, e a k = 0 := by
        intro k hk; by_contra hnz
        exact ha_iso k ⟨(Finset.mem_erase.1 hk).1.symm, Nat.pos_of_ne_zero hnz⟩
      have hd := hdeg_eq a
      rw [Finset.sum_eq_zero hzero, add_zero] at hd; exact hd
    have hs_other : ∀ j : Fin 7, j ≠ a → s j = 0 := by
      intro j hja
      have hle : s a + s j ≤ ∑ k : Fin 7, s k := by
        rw [← Finset.sum_pair hja.symm]
        exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      omega
    have hpart_univ : ∀ z : Fin 7, z = a ∨ z ∈ T ∨ z ∈ U := by
      have hcard_all : (insert a (T ∪ U)).card = 7 := by
        rw [Finset.card_insert_of_notMem (by simp [haT, haU]),
            Finset.card_union_of_disjoint hTU_disj, hTc, hUc]
      have hEq : insert a (T ∪ U) = univ := Finset.eq_univ_of_card _ (by simpa using hcard_all)
      intro z
      have hz : z ∈ insert a (T ∪ U) := by rw [hEq]; simp
      simpa using hz
    have hT_deg : ∀ j ∈ T, ∑ k ∈ T.erase j, e j k = 8 := by
      intro j hj
      have hja : j ≠ a := fun h => haT (h ▸ hj)
      have hsub : T.erase j ⊆ univ.erase j := Finset.erase_subset_erase j (Finset.subset_univ T)
      have hzero : ∀ k ∈ univ.erase j, k ∉ T.erase j → e j k = 0 := by
        intro k hk hnot
        have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
        have hkT : k ∉ T := fun h => hnot (Finset.mem_erase.2 ⟨hkj, h⟩)
        rcases hpart_univ k with rfl | h | hkU
        · by_contra hnz; exact ha_iso j ⟨hja.symm, by rw [he_sym]; exact Nat.pos_of_ne_zero hnz⟩
        · exact absurd h hkT
        · by_contra hnz; exact hTU_no j hj k hkU ⟨hkj.symm, Nat.pos_of_ne_zero hnz⟩
      have hd := hdeg_eq j
      rw [hs_other j hja, zero_add, ← Finset.sum_subset hsub hzero] at hd
      exact hd
    have hU_deg : ∀ j ∈ U, ∑ k ∈ U.erase j, e j k = 8 := by
      intro j hj
      have hja : j ≠ a := fun h => haU (h ▸ hj)
      have hsub : U.erase j ⊆ univ.erase j := Finset.erase_subset_erase j (Finset.subset_univ U)
      have hzero : ∀ k ∈ univ.erase j, k ∉ U.erase j → e j k = 0 := by
        intro k hk hnot
        have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
        have hkU : k ∉ U := fun h => hnot (Finset.mem_erase.2 ⟨hkj, h⟩)
        rcases hpart_univ k with rfl | hkT | h
        · by_contra hnz; exact ha_iso j ⟨hja.symm, by rw [he_sym]; exact Nat.pos_of_ne_zero hnz⟩
        · by_contra hnz; exact hTU_no k hkT j hj ⟨hkj, by rw [he_sym]; exact Nat.pos_of_ne_zero hnz⟩
        · exact absurd h hkU
      have hd := hdeg_eq j
      rw [hs_other j hja, zero_add, ← Finset.sum_subset hsub hzero] at hd
      exact hd
    have hT_4 := triangle_reg8_eq_4 e T hTc hT_deg he_sym
    have hU_4 := triangle_reg8_eq_4 e U hUc hU_deg he_sym
    obtain ⟨t₀, t₁, t₂, ht01, ht02, ht12, hTeq⟩ := Finset.card_eq_three.1 hTc
    obtain ⟨u₀, u₁, u₂, hu01, hu02, hu12, hUeq⟩ := Finset.card_eq_three.1 hUc
    let t : Fin 3 → Fin 7 := fun i => match i with | 0 => t₀ | 1 => t₁ | 2 => t₂
    let u : Fin 3 → Fin 7 := fun i => match i with | 0 => u₀ | 1 => u₁ | 2 => u₂
    have ht_mem : ∀ i : Fin 3, t i ∈ T := by intro i; fin_cases i <;> rw [hTeq] <;> simp [t]
    have hu_mem : ∀ i : Fin 3, u i ∈ U := by intro i; fin_cases i <;> rw [hUeq] <;> simp [u]
    have ht_inj : Function.Injective t := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [t] at hij <;> first | rfl | exact absurd hij ht01 | exact absurd hij ht01.symm | exact absurd hij ht02 | exact absurd hij ht02.symm | exact absurd hij ht12 | exact absurd hij ht12.symm
    have hu_inj : Function.Injective u := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [u] at hij <;> first | rfl | exact absurd hij hu01 | exact absurd hij hu01.symm | exact absurd hij hu02 | exact absurd hij hu02.symm | exact absurd hij hu12 | exact absurd hij hu12.symm
    have htu_ne : ∀ i j, t i ≠ u j := fun i j h =>
      Finset.disjoint_left.1 hTU_disj (ht_mem i) (h ▸ hu_mem j)
    let A : Finset α := V'.filter fun q => miss q = {a}
    let G : Fin 6 → Finset α := fun g => match g with
      | 0 => V'.filter fun q => miss q = {t 0, t 1}
      | 1 => V'.filter fun q => miss q = {t 0, t 2}
      | 2 => V'.filter fun q => miss q = {t 1, t 2}
      | 3 => V'.filter fun q => miss q = {u 0, u 1}
      | 4 => V'.filter fun q => miss q = {u 0, u 2}
      | 5 => V'.filter fun q => miss q = {u 1, u 2}
    have hG_card : ∀ g : Fin 6, (G g).card = 4 := by
      intro g
      fin_cases g
      · have := hT_4 (t 0) (ht_mem 0) (t 1) (ht_mem 1) ht01; simpa [e, t, ht01, G] using this
      · have := hT_4 (t 0) (ht_mem 0) (t 2) (ht_mem 2) ht02; simpa [e, t, ht02, G] using this
      · have := hT_4 (t 1) (ht_mem 1) (t 2) (ht_mem 2) ht12; simpa [e, t, ht12, G] using this
      · have := hU_4 (u 0) (hu_mem 0) (u 1) (hu_mem 1) hu01; simpa [e, u, hu01, G] using this
      · have := hU_4 (u 0) (hu_mem 0) (u 2) (hu_mem 2) hu02; simpa [e, u, hu02, G] using this
      · have := hU_4 (u 1) (hu_mem 1) (u 2) (hu_mem 2) hu12; simpa [e, u, hu12, G] using this
    let gpair : Fin 6 → Finset (Fin 7) := fun g => match g with
      | 0 => {t 0, t 1} | 1 => {t 0, t 2} | 2 => {t 1, t 2}
      | 3 => {u 0, u 1} | 4 => {u 0, u 2} | 5 => {u 1, u 2}
    have hG_miss : ∀ g q, q ∈ G g → miss q = gpair g := by
      intro g q hq; fin_cases g <;> exact (Finset.mem_filter.1 hq).2
    have hgp_card2 : ∀ g, (gpair g).card = 2 := by
      intro g; fin_cases g <;> simp [gpair, t, u, ht01, ht02, ht12, hu01, hu02, hu12]
    have hgp_inj : Function.Injective gpair := by
      let emb : Fin 6 → Fin 7 := fun i =>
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
          ({emb i₁, emb i₂} : Finset (Fin 7)) = {emb j₁, emb j₂} →
          (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁) := by
        intro i₁ i₂ j₁ j₂ hne heq
        have h1 : emb i₁ ∈ ({emb j₁, emb j₂} : Finset (Fin 7)) := by rw [← heq]; simp
        have h2 : emb i₂ ∈ ({emb j₁, emb j₂} : Finset (Fin 7)) := by rw [← heq]; simp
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
      intro g₁ g₂ hne
      rw [Finset.disjoint_left]
      intro q h1 h2
      exact hne (hgp_inj ((hG_miss g₁ q h1).symm.trans (hG_miss g₂ q h2)))
    have hAG_disj : ∀ g, Disjoint A (G g) := by
      intro g
      rw [Finset.disjoint_left]
      intro q hA hG
      have h1 := (Finset.mem_filter.1 hA).2
      have h2 := hG_miss g q hG
      have hc : (miss q).card = 1 := by simp [h1]
      rw [h2, hgp_card2 g] at hc; omega
    have hG_sub : ∀ g, G g ⊆ V' := by intro g; fin_cases g <;> exact Finset.filter_subset _ V'
    have hA_sub : A ⊆ V' := Finset.filter_subset _ V'
    have hunion_eq : A ∪ univ.biUnion G = V' := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · exact Finset.union_subset hA_sub (Finset.biUnion_subset.2 fun g _ => hG_sub g)
      · rw [Finset.card_union_of_disjoint (by rw [Finset.disjoint_biUnion_right]; intro g _; exact hAG_disj g),
            Finset.card_biUnion (fun g₁ _ g₂ _ hne => hG_disj g₁ g₂ hne), hV']
        have hsumG : ∑ g : Fin 6, (G g).card = 24 := by
          rw [Finset.sum_congr rfl fun g _ => hG_card g]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          rfl
        change A.card + ∑ g : Fin 6, (G g).card ≥ 32
        rw [hsumG]
        have : A.card = 8 := hsa
        omega
    refine ⟨a, A, G, t, u, hA_sub, hsa, fun g => ⟨hG_sub g, hG_card g⟩, hAG_disj, hG_disj,
      hunion_eq, ht_inj, hu_inj,
      fun i h => haT (h ▸ ht_mem i), fun i h => haU (h ▸ hu_mem i), htu_ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q hq j; have hm := (Finset.mem_filter.1 hq).2
      have : j ∈ miss q ↔ j = a := by simp [hm]
      simpa [miss] using this
    · intro q hq j; have hm := hG_miss 0 q hq
      have : j ∈ miss q ↔ j = t 0 ∨ j = t 1 := by simp [hm, gpair]
      simpa [miss] using this
    · intro q hq j; have hm := hG_miss 1 q hq
      have : j ∈ miss q ↔ j = t 0 ∨ j = t 2 := by simp [hm, gpair]
      simpa [miss] using this
    · intro q hq j; have hm := hG_miss 2 q hq
      have : j ∈ miss q ↔ j = t 1 ∨ j = t 2 := by simp [hm, gpair]
      simpa [miss] using this
    · intro q hq j; have hm := hG_miss 3 q hq
      have : j ∈ miss q ↔ j = u 0 ∨ j = u 1 := by simp [hm, gpair]
      simpa [miss] using this
    · intro q hq j; have hm := hG_miss 4 q hq
      have : j ∈ miss q ↔ j = u 0 ∨ j = u 2 := by simp [hm, gpair]
      simpa [miss] using this
    · intro q hq j; have hm := hG_miss 5 q hq
      have : j ∈ miss q ↔ j = u 1 ∨ j = u 2 := by simp [hm, gpair]
      simpa [miss] using this

/-! ## Step 4: Main Theorem — No 10-block `(33, 25, 5)`-covering exists -/

/-- Helper: pick the third distinct element of `Fin 3`. -/
private theorem third_fin3 (f₁ f₂ : Fin 3) (h : f₁ ≠ f₂) :
    ∃ f₃ : Fin 3, f₃ ≠ f₁ ∧ f₃ ≠ f₂ ∧ ∀ f : Fin 3, f = f₁ ∨ f = f₂ ∨ f = f₃ := by
  fin_cases f₁ <;> fin_cases f₂ <;> first
    | exact absurd rfl h
    | exact ⟨2, by decide, by decide, fun f => by fin_cases f <;> decide⟩
    | exact ⟨1, by decide, by decide, fun f => by fin_cases f <;> decide⟩
    | exact ⟨0, by decide, by decide, fun f => by fin_cases f <;> decide⟩

/-- Helper: pick a second distinct class in `{0,1,2}` or `{3,4,5}` matching `g`. -/
private theorem partner_class (g : Fin 6) : ∃ g' : Fin 6, g' ≠ g ∧ (g.val < 3 ↔ g'.val < 3) := by
  fin_cases g
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨4, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩

private theorem fin3_no_fourth (f₁ f₂ f₃ f : Fin 3)
    (h12 : f₁ ≠ f₂) (h13 : f₁ ≠ f₃) (h23 : f₂ ≠ f₃)
    (hf1 : f ≠ f₁) (hf2 : f ≠ f₂) (hf3 : f ≠ f₃) : False := by
  fin_cases f₁ <;> fin_cases f₂ <;> fin_cases f₃ <;> fin_cases f <;> simp_all

private theorem fin3_all_mem {P : Fin 3 → Prop} (f₁ f₂ f₃ : Fin 3)
    (h12 : f₁ ≠ f₂) (h13 : f₁ ≠ f₃) (h23 : f₂ ≠ f₃)
    (h1 : P f₁) (h2 : P f₂) (h3 : P f₃) : P 0 ∧ P 1 ∧ P 2 := by
  fin_cases f₁ <;> fin_cases f₂ <;> fin_cases f₃ <;> simp_all

private theorem fin3_sum_perm (g : Fin 3 → ℕ) (f₁ f₂ f₃ : Fin 3)
    (h12 : f₁ ≠ f₂) (h13 : f₁ ≠ f₃) (h23 : f₂ ≠ f₃) :
    g f₁ + g f₂ + g f₃ = g 0 + g 1 + g 2 := by
  have h12v : f₁.val ≠ f₂.val := fun h => h12 (Fin.ext h)
  have h13v : f₁.val ≠ f₃.val := fun h => h13 (Fin.ext h)
  have h23v : f₂.val ≠ f₃.val := fun h => h23 (Fin.ext h)
  have hf1 : f₁ = 0 ∨ f₁ = 1 ∨ f₁ = 2 := by omega
  have hf2 : f₂ = 0 ∨ f₂ = 1 ∨ f₂ = 2 := by omega
  have hf3 : f₃ = 0 ∨ f₃ = 1 ∨ f₃ = 2 := by omega
  rcases hf1 with rfl | rfl | rfl <;> rcases hf2 with rfl | rfl | rfl <;>
    rcases hf3 with rfl | rfl | rfl <;> omega

set_option maxHeartbeats 800000 in
/-- **Main Theorem**: `C(33, 25, 5) ≥ 11` — no 10-block `(33, 25, 5)`-covering design exists. -/
theorem C33_25_5_no_covering_10 (B : Fin 10 → Finset (Fin 33))
    (hB : ∀ j, (B j).card = 25)
    (hcov : ∀ S : Finset (Fin 33), S.card = 5 → ∃ j, S ⊆ B j) : False := by
  classical
  have hcov' : IsCovering (univ : Finset (Fin 33)) 25 5 (univ : Finset (Fin 10)) B :=
    ⟨fun j _ => ⟨Finset.subset_univ _, hB j⟩, fun S _ hSc => by
      obtain ⟨j, hj⟩ := hcov S hSc; exact ⟨j, mem_univ j, hj⟩⟩
  have hdeg7 := point_deg_ge_7 (by simp : (univ : Finset (Fin 33)).card = 33) hcov'
  obtain ⟨p₀, _, hp₀_deg⟩ := exists_deg_7 (by simp : (univ : Finset (Fin 33)).card = 33)
    (by simp : (univ : Finset (Fin 10)).card = 10) hcov'
  let V' : Finset (Fin 33) := univ.erase p₀
  have hV' : V'.card = 32 := by rw [Finset.card_erase_of_mem (mem_univ p₀)]; simp
  let Flink : Finset (Fin 10) := univ.filter fun j => p₀ ∈ B j
  let Ffree : Finset (Fin 10) := univ.filter fun j => p₀ ∉ B j
  have hFlink_c : Flink.card = 7 := hp₀_deg
  have hFfree_c : Ffree.card = 3 := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin 10))) (p := fun j => p₀ ∈ B j)
    change Flink.card + Ffree.card = 10 at this; omega
  let eL : Fin 7 ≃ Flink := reindexFinset hFlink_c
  let eF : Fin 3 ≃ Ffree := reindexFinset hFfree_c
  let L : Fin 7 → Finset (Fin 33) := fun j => (B (eL j).1).erase p₀
  let F : Fin 3 → Finset (Fin 33) := fun f => B (eF f).1
  have hlcov_raw := link_covering hcov' (mem_univ p₀)
  have hLcov : IsCovering V' 24 4 univ L := by
    constructor
    · intro j _
      have := hlcov_raw.1 (eL j).1 (eL j).2
      exact ⟨this.1, this.2⟩
    · intro S hSV hSc
      obtain ⟨j, hjF, hjS⟩ := hlcov_raw.2 S hSV hSc
      exact ⟨eL.symm ⟨j, hjF⟩, mem_univ _, by simpa [L] using hjS⟩
  obtain ⟨a, A, G, t, u, hA_sub, hAc, hG_prop, hAG_disj, hG_disj, hunion,
    ht_inj, hu_inj, hta, hua, htu, hAmiss, hG0, hG1, hG2, hG3, hG4, hG5⟩ :=
    link_32_24_4_7_unique V' hV' L hLcov
  -- Define miss sets M f := V' \ F f for the 3 free blocks
  let M : Fin 3 → Finset (Fin 33) := fun f => V' \ F f
  have hM_sub : ∀ f, M f ⊆ V' := fun f => Finset.sdiff_subset
  have hM_card : ∀ f, (M f).card = 7 := by
    intro f
    have hFV : F f ⊆ V' := by
      intro q hq
      have hp_not : p₀ ∉ F f := (Finset.mem_filter.1 (eF f).2).2
      exact Finset.mem_erase.2 ⟨fun h => hp_not (h ▸ hq), mem_univ _⟩
    rw [Finset.card_sdiff_of_subset hFV, hV', hB (eF f).1]
  -- Every block j : Fin 10 is either in Flink (eL _) or Ffree (eF _)
  have hblock_split : ∀ j : Fin 10, (∃ i : Fin 7, j = (eL i).1) ∨ (∃ f : Fin 3, j = (eF f).1) := by
    intro j
    by_cases hj : p₀ ∈ B j
    · exact Or.inl ⟨eL.symm ⟨j, Finset.mem_filter.2 ⟨mem_univ _, hj⟩⟩, by simp⟩
    · exact Or.inr ⟨eF.symm ⟨j, Finset.mem_filter.2 ⟨mem_univ _, hj⟩⟩, by simp⟩
  -- For any point q ∈ V', count how many link blocks + free blocks contain q
  have hdeg_split : ∀ q ∈ V',
      (univ.filter fun i : Fin 7 => q ∈ L i).card + (univ.filter fun f : Fin 3 => q ∈ F f).card ≥ 7 := by
    intro q hq
    have h7 := hdeg7 q (mem_univ _)
    have hqp : q ≠ p₀ := (Finset.mem_erase.1 hq).1
    have hpart : (univ.filter fun j : Fin 10 => q ∈ B j).card =
        (Flink.filter fun j => q ∈ B j).card + (Ffree.filter fun j => q ∈ B j).card := by
      have hU : univ.filter (fun j : Fin 10 => q ∈ B j) =
          (Flink.filter fun j => q ∈ B j) ∪ (Ffree.filter fun j => q ∈ B j) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, Flink, Ffree]
        tauto
      rw [hU, Finset.card_union_of_disjoint]
      rw [Finset.disjoint_left]; intro j h1 h2
      exact (Finset.mem_filter.1 (Finset.mem_filter.1 h2).1).2 (Finset.mem_filter.1 (Finset.mem_filter.1 h1).1).2
    have hLc : (Flink.filter fun j => q ∈ B j).card = (univ.filter fun i : Fin 7 => q ∈ L i).card := by
      refine Finset.card_bij (fun j hj => eL.symm ⟨j, (Finset.mem_filter.1 hj).1⟩) ?_ ?_ ?_
      · intro j hj; simp [L, hqp, (Finset.mem_filter.1 hj).2]
      · intro j₁ hj₁ j₂ hj₂ h
        have := congrArg (fun x => (eL x).1) h; simpa using this
      · intro i hi
        refine ⟨(eL i).1, Finset.mem_filter.2 ⟨(eL i).2, (Finset.mem_erase.1 (Finset.mem_filter.1 hi).2).2⟩, by simp⟩
    have hFc : (Ffree.filter fun j => q ∈ B j).card = (univ.filter fun f : Fin 3 => q ∈ F f).card := by
      refine Finset.card_bij (fun j hj => eF.symm ⟨j, (Finset.mem_filter.1 hj).1⟩) ?_ ?_ ?_
      · intro j hj; simp [F, (Finset.mem_filter.1 hj).2]
      · intro j₁ hj₁ j₂ hj₂ h
        have := congrArg (fun x => (eF x).1) h; simpa using this
      · intro f hf
        exact ⟨(eF f).1, Finset.mem_filter.2 ⟨(eF f).2, (Finset.mem_filter.1 hf).2⟩, by simp⟩
    omega
  -- Every q ∈ A misses ≤ 2 free blocks; every q ∈ G g misses ≤ 1 free block!
  have hA_no_all3 : ∀ q ∈ A, ¬ (q ∈ M 0 ∧ q ∈ M 1 ∧ q ∈ M 2) := by
    intro q hq ⟨h0, h1, h2⟩
    have hqV := hA_sub hq
    have hLc : (univ.filter fun i : Fin 7 => q ∈ L i).card = 6 := by
      have : (univ.filter fun i : Fin 7 => q ∈ L i) = univ.erase a := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        have := hAmiss q hq i; tauto
      rw [this, Finset.card_erase_of_mem (mem_univ a)]; simp
    have hFc : (univ.filter fun f : Fin 3 => q ∈ F f).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f _
      fin_cases f
      · exact (Finset.mem_sdiff.1 h0).2
      · exact (Finset.mem_sdiff.1 h1).2
      · exact (Finset.mem_sdiff.1 h2).2
    have := hdeg_split q hqV; omega
  have hG_link_deg : ∀ g : Fin 6, ∀ q ∈ G g, (univ.filter fun i : Fin 7 => q ∈ L i).card = 5 := by
    intro g q hq
    have pair_card : ∀ x y : Fin 7, x ≠ y → (univ.erase x |>.erase y).card = 5 := by
      intro x y hne
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne.symm, mem_univ _⟩),
          Finset.card_erase_of_mem (mem_univ _)]; simp
    fin_cases g
    · have : (univ.filter fun i : Fin 7 => q ∈ L i) = (univ.erase (t 0)).erase (t 1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        have := hG0 q hq i; tauto
      rw [this]; exact pair_card _ _ (fun h => by have := ht_inj h; omega)
    · have : (univ.filter fun i : Fin 7 => q ∈ L i) = (univ.erase (t 0)).erase (t 2) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        have := hG1 q hq i; tauto
      rw [this]; exact pair_card _ _ (fun h => by have := ht_inj h; omega)
    · have : (univ.filter fun i : Fin 7 => q ∈ L i) = (univ.erase (t 1)).erase (t 2) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        have := hG2 q hq i; tauto
      rw [this]; exact pair_card _ _ (fun h => by have := ht_inj h; omega)
    · have : (univ.filter fun i : Fin 7 => q ∈ L i) = (univ.erase (u 0)).erase (u 1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        have := hG3 q hq i; tauto
      rw [this]; exact pair_card _ _ (fun h => by have := hu_inj h; omega)
    · have : (univ.filter fun i : Fin 7 => q ∈ L i) = (univ.erase (u 0)).erase (u 2) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        have := hG4 q hq i; tauto
      rw [this]; exact pair_card _ _ (fun h => by have := hu_inj h; omega)
    · have : (univ.filter fun i : Fin 7 => q ∈ L i) = (univ.erase (u 1)).erase (u 2) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        have := hG5 q hq i; tauto
      rw [this]; exact pair_card _ _ (fun h => by have := hu_inj h; omega)
  have hG_miss_disj : ∀ g : Fin 6, ∀ f₁ f₂ : Fin 3, f₁ ≠ f₂ →
      Disjoint (M f₁ ∩ G g) (M f₂ ∩ G g) := by
    intro g f₁ f₂ hne
    rw [Finset.disjoint_left]
    intro q h1 h2
    have hqG := (Finset.mem_inter.1 h1).2
    have hqV := (hG_prop g).1 hqG
    have hLc := hG_link_deg g q hqG
    have hF1 : q ∉ F f₁ := (Finset.mem_sdiff.1 (Finset.mem_inter.1 h1).1).2
    have hF2 : q ∉ F f₂ := (Finset.mem_sdiff.1 (Finset.mem_inter.1 h2).1).2
    have hF_le : (univ.filter fun f : Fin 3 => q ∈ F f).card ≤ 1 := by
      obtain ⟨f₃, h31, h32, hall⟩ := third_fin3 f₁ f₂ hne
      have hsub : (univ.filter fun f : Fin 3 => q ∈ F f) ⊆ {f₃} := by
        intro f hf
        have hqf := (Finset.mem_filter.1 hf).2
        rw [Finset.mem_singleton]
        rcases hall f with rfl | rfl | rfl
        · exact absurd hqf hF1
        · exact absurd hqf hF2
        · rfl
      calc (univ.filter fun f : Fin 3 => q ∈ F f).card ≤ ({f₃} : Finset (Fin 3)).card := Finset.card_le_card hsub
        _ = 1 := rfl
    have := hdeg_split q hqV; omega
  -- Helper: any 5-tuple (qA, x1, x2, y1, y2) with qA ∈ A, x1 ∈ G g1, x2 ∈ G g2 (g1 ≠ g2 in 0..2),
  -- y1 ∈ G g3, y2 ∈ G g4 (g3 ≠ g4 in 3..5) must be contained in some free block F f!
  have h5_hit : ∀ qA x1 x2 y1 y2 (g1 g2 g3 g4 : Fin 6),
      qA ∈ A → x1 ∈ G g1 → x2 ∈ G g2 → y1 ∈ G g3 → y2 ∈ G g4 →
      g1 ≠ g2 → g1.val < 3 → g2.val < 3 →
      g3 ≠ g4 → 3 ≤ g3.val → 3 ≤ g4.val →
      ∃ f : Fin 3, qA ∉ M f ∧ x1 ∉ M f ∧ x2 ∉ M f ∧ y1 ∉ M f ∧ y2 ∉ M f := by
    intro qA x1 x2 y1 y2 g1 g2 g3 g4 hqA hx1 hx2 hy1 hy2 h12 hg1 hg2 h34 hg3 hg4
    have hdisj_pt : ∀ c₁ c₂ q₁ q₂, c₁ ≠ c₂ → q₁ ∈ G c₁ → q₂ ∈ G c₂ → q₁ ≠ q₂ :=
      fun c₁ c₂ q₁ q₂ hc h1 h2 heq => Finset.disjoint_left.1 (hG_disj c₁ c₂ hc) h1 (heq ▸ h2)
    have hA_ne : ∀ c q, q ∈ G c → qA ≠ q :=
      fun c q hq heq => Finset.disjoint_left.1 (hAG_disj c) hqA (heq ▸ hq)
    have h13 : g1 ≠ g3 := by intro h; rw [h] at hg1; omega
    have h14 : g1 ≠ g4 := by intro h; rw [h] at hg1; omega
    have h23 : g2 ≠ g3 := by intro h; rw [h] at hg2; omega
    have h24 : g2 ≠ g4 := by intro h; rw [h] at hg2; omega
    let S : Finset (Fin 33) := {qA, x1, x2, y1, y2}
    have hSc : S.card = 5 := by
      simp [S, hA_ne g1 x1 hx1, hA_ne g2 x2 hx2, hA_ne g3 y1 hy1, hA_ne g4 y2 hy2,
        hdisj_pt g1 g2 x1 x2 h12 hx1 hx2, hdisj_pt g1 g3 x1 y1 h13 hx1 hy1,
        hdisj_pt g1 g4 x1 y2 h14 hx1 hy2, hdisj_pt g2 g3 x2 y1 h23 hx2 hy1,
        hdisj_pt g2 g4 x2 y2 h24 hx2 hy2, hdisj_pt g3 g4 y1 y2 h34 hy1 hy2]
    obtain ⟨j, hjS⟩ := hcov S hSc
    rcases hblock_split j with ⟨i, rfl⟩ | ⟨f, rfl⟩
    · exfalso
      have hmiss_all : ∀ x ∈ S, x ∈ B (eL i).1 → x ∈ L i := fun x hx hB' =>
        Finset.mem_erase.2 ⟨(Finset.mem_erase.1 (by
          have : x ∈ V' := by
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl
            · exact hA_sub hqA
            · exact (hG_prop g1).1 hx1
            · exact (hG_prop g2).1 hx2
            · exact (hG_prop g3).1 hy1
            · exact (hG_prop g4).1 hy2
          exact this)).1, hB'⟩
      have hqA_L : qA ∈ L i := hmiss_all qA (by simp [S]) (hjS (by simp [S]))
      have hx1_L : x1 ∈ L i := hmiss_all x1 (by simp [S]) (hjS (by simp [S]))
      have hx2_L : x2 ∈ L i := hmiss_all x2 (by simp [S]) (hjS (by simp [S]))
      have hy1_L : y1 ∈ L i := hmiss_all y1 (by simp [S]) (hjS (by simp [S]))
      have hy2_L : y2 ∈ L i := hmiss_all y2 (by simp [S]) (hjS (by simp [S]))
      have hia : i ≠ a := fun h => ((hAmiss qA hqA i).2 h) hqA_L
      have hT_hit : ∀ g x, g.val < 3 → x ∈ G g → x ∈ L i →
          (g = 0 → i ≠ t 0 ∧ i ≠ t 1) ∧ (g = 1 → i ≠ t 0 ∧ i ≠ t 2) ∧ (g = 2 → i ≠ t 1 ∧ i ≠ t 2) := by
        intro g x _ hx hxL
        refine ⟨fun hg => ?_, fun hg => ?_, fun hg => ?_⟩
        · subst hg; have := hG0 x hx i; exact ⟨fun h => this.2 (Or.inl h) hxL, fun h => this.2 (Or.inr h) hxL⟩
        · subst hg; have := hG1 x hx i; exact ⟨fun h => this.2 (Or.inl h) hxL, fun h => this.2 (Or.inr h) hxL⟩
        · subst hg; have := hG2 x hx i; exact ⟨fun h => this.2 (Or.inl h) hxL, fun h => this.2 (Or.inr h) hxL⟩
      have hU_hit : ∀ g y, 3 ≤ g.val → y ∈ G g → y ∈ L i →
          (g = 3 → i ≠ u 0 ∧ i ≠ u 1) ∧ (g = 4 → i ≠ u 0 ∧ i ≠ u 2) ∧ (g = 5 → i ≠ u 1 ∧ i ≠ u 2) := by
        intro g y _ hy hyL
        refine ⟨fun hg => ?_, fun hg => ?_, fun hg => ?_⟩
        · subst hg; have := hG3 y hy i; exact ⟨fun h => this.2 (Or.inl h) hyL, fun h => this.2 (Or.inr h) hyL⟩
        · subst hg; have := hG4 y hy i; exact ⟨fun h => this.2 (Or.inl h) hyL, fun h => this.2 (Or.inr h) hyL⟩
        · subst hg; have := hG5 y hy i; exact ⟨fun h => this.2 (Or.inl h) hyL, fun h => this.2 (Or.inr h) hyL⟩
      have hi_not_t : i ≠ t 0 ∧ i ≠ t 1 ∧ i ≠ t 2 := by
        have r1 := hT_hit g1 x1 hg1 hx1 hx1_L
        have r2 := hT_hit g2 x2 hg2 hx2 hx2_L
        have g1o : g1 = 0 ∨ g1 = 1 ∨ g1 = 2 := by
          rcases (show g1.val = 0 ∨ g1.val = 1 ∨ g1.val = 2 by omega) with h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Fin.ext h))
        have g2o : g2 = 0 ∨ g2 = 1 ∨ g2 = 2 := by
          rcases (show g2.val = 0 ∨ g2.val = 1 ∨ g2.val = 2 by omega) with h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Fin.ext h))
        rcases g1o with h1 | h1 | h1 <;> rcases g2o with h2 | h2 | h2
        · exact absurd (h1.trans h2.symm) h12
        · exact ⟨(r1.1 h1).1, (r1.1 h1).2, (r2.2.1 h2).2⟩
        · exact ⟨(r1.1 h1).1, (r1.1 h1).2, (r2.2.2 h2).2⟩
        · exact ⟨(r2.1 h2).1, (r2.1 h2).2, (r1.2.1 h1).2⟩
        · exact absurd (h1.trans h2.symm) h12
        · exact ⟨(r1.2.1 h1).1, (r2.2.2 h2).1, (r1.2.1 h1).2⟩
        · exact ⟨(r2.1 h2).1, (r2.1 h2).2, (r1.2.2 h1).2⟩
        · exact ⟨(r2.2.1 h2).1, (r1.2.2 h1).1, (r1.2.2 h1).2⟩
        · exact absurd (h1.trans h2.symm) h12
      have hi_not_u : i ≠ u 0 ∧ i ≠ u 1 ∧ i ≠ u 2 := by
        have r3 := hU_hit g3 y1 hg3 hy1 hy1_L
        have r4 := hU_hit g4 y2 hg4 hy2 hy2_L
        have g3o : g3 = 3 ∨ g3 = 4 ∨ g3 = 5 := by
          rcases (show g3.val = 3 ∨ g3.val = 4 ∨ g3.val = 5 by omega) with h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Fin.ext h))
        have g4o : g4 = 3 ∨ g4 = 4 ∨ g4 = 5 := by
          rcases (show g4.val = 3 ∨ g4.val = 4 ∨ g4.val = 5 by omega) with h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Fin.ext h))
        rcases g3o with h1 | h1 | h1 <;> rcases g4o with h2 | h2 | h2
        · exact absurd (h1.trans h2.symm) h34
        · exact ⟨(r3.1 h1).1, (r3.1 h1).2, (r4.2.1 h2).2⟩
        · exact ⟨(r3.1 h1).1, (r3.1 h1).2, (r4.2.2 h2).2⟩
        · exact ⟨(r4.1 h2).1, (r4.1 h2).2, (r3.2.1 h1).2⟩
        · exact absurd (h1.trans h2.symm) h34
        · exact ⟨(r3.2.1 h1).1, (r4.2.2 h2).1, (r3.2.1 h1).2⟩
        · exact ⟨(r4.1 h2).1, (r4.1 h2).2, (r3.2.2 h1).2⟩
        · exact ⟨(r4.2.1 h2).1, (r3.2.2 h1).1, (r3.2.2 h1).2⟩
        · exact absurd (h1.trans h2.symm) h34
      have hcard7 : ({a, t 0, t 1, t 2, u 0, u 1, u 2} : Finset (Fin 7)).card = 7 := by
        simp [fun k => (hta k).symm, fun k => (hua k).symm, htu,
          show t 0 ≠ t 1 from fun h => by have := ht_inj h; omega,
          show t 0 ≠ t 2 from fun h => by have := ht_inj h; omega,
          show t 1 ≠ t 2 from fun h => by have := ht_inj h; omega,
          show u 0 ≠ u 1 from fun h => by have := hu_inj h; omega,
          show u 0 ≠ u 2 from fun h => by have := hu_inj h; omega,
          show u 1 ≠ u 2 from fun h => by have := hu_inj h; omega]
      have hEqU : ({a, t 0, t 1, t 2, u 0, u 1, u 2} : Finset (Fin 7)) = univ :=
        Finset.eq_univ_of_card _ (by simpa using hcard7)
      have hi_in : i ∈ ({a, t 0, t 1, t 2, u 0, u 1, u 2} : Finset (Fin 7)) := by rw [hEqU]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi_in
      tauto
    · refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
      · exact fun h => (Finset.mem_sdiff.1 h).2 (hjS (by simp [S]))
      · exact fun h => (Finset.mem_sdiff.1 h).2 (hjS (by simp [S]))
      · exact fun h => (Finset.mem_sdiff.1 h).2 (hjS (by simp [S]))
      · exact fun h => (Finset.mem_sdiff.1 h).2 (hjS (by simp [S]))
      · exact fun h => (Finset.mem_sdiff.1 h).2 (hjS (by simp [S]))
  -- Pick arbitrary element from any G g
  have hG_ne : ∀ g : Fin 6, ∃ q, q ∈ G g := fun g =>
    Finset.card_pos.1 (by rw [(hG_prop g).2]; decide)
  -- Helper: extend any pair of distinct classes (g₁ ≠ g₂) to a valid 5-tuple with qA ∈ A!
  have hR1b : ∀ f₁ f₂ f₃ : Fin 3, f₁ ≠ f₂ → f₁ ≠ f₃ → f₂ ≠ f₃ →
      (M f₁ ∩ A).Nonempty →
      ∀ g₁ g₂ : Fin 6, g₁ ≠ g₂ →
      ¬ ((M f₂ ∩ G g₁).Nonempty ∧ (M f₃ ∩ G g₂).Nonempty) := by
    intro f₁ f₂ f₃ h12 h13 h23 ⟨qA, hqA_m⟩ g₁ g₂ hg12 ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩
    have hqA1 : qA ∈ M f₁ := (Finset.mem_inter.1 hqA_m).1
    have hqA : qA ∈ A := (Finset.mem_inter.1 hqA_m).2
    have hp1m : p1 ∈ M f₂ := (Finset.mem_inter.1 hp1).1
    have hp1G : p1 ∈ G g₁ := (Finset.mem_inter.1 hp1).2
    have hp2m : p2 ∈ M f₃ := (Finset.mem_inter.1 hp2).1
    have hp2G : p2 ∈ G g₂ := (Finset.mem_inter.1 hp2).2
    have hfinish : ∀ x1 x2 y1 y2 c1 c2 c3 c4,
        x1 ∈ G c1 → x2 ∈ G c2 → y1 ∈ G c3 → y2 ∈ G c4 →
        c1 ≠ c2 → c1.val < 3 → c2.val < 3 → c3 ≠ c4 → 3 ≤ c3.val → 3 ≤ c4.val →
        (p1 = x1 ∨ p1 = x2 ∨ p1 = y1 ∨ p1 = y2) →
        (p2 = x1 ∨ p2 = x2 ∨ p2 = y1 ∨ p2 = y2) → False := by
      intro x1 x2 y1 y2 c1 c2 c3 c4 hx1 hx2 hy1 hy2 hc12 hc1 hc2 hc34 hc3 hc4 h1in h2in
      obtain ⟨f, hqf, hx1f, hx2f, hy1f, hy2f⟩ :=
        h5_hit qA x1 x2 y1 y2 c1 c2 c3 c4 hqA hx1 hx2 hy1 hy2 hc12 hc1 hc2 hc34 hc3 hc4
      have hf1 : f ≠ f₁ := fun h => hqf (h ▸ hqA1)
      have hf2 : f ≠ f₂ := fun h => by rcases h1in with rfl | rfl | rfl | rfl <;> exact absurd (h ▸ hp1m) (by assumption)
      have hf3 : f ≠ f₃ := fun h => by rcases h2in with rfl | rfl | rfl | rfl <;> exact absurd (h ▸ hp2m) (by assumption)
      exact fin3_no_fourth f₁ f₂ f₃ f (by assumption) (by assumption) (by assumption) hf1 hf2 hf3
    by_cases h1t : g₁.val < 3 <;> by_cases h2t : g₂.val < 3
    · obtain ⟨y1, hy1⟩ := hG_ne 3; obtain ⟨y2, hy2⟩ := hG_ne 4
      exact hfinish p1 p2 y1 y2 g₁ g₂ 3 4 hp1G hp2G hy1 hy2 hg12 h1t h2t (by decide) (by decide) (by decide) (Or.inl rfl) (Or.inr (Or.inl rfl))
    · obtain ⟨g1', hg1'_ne, hg1'_s⟩ := partner_class g₁
      obtain ⟨g2', hg2'_ne, hg2'_s⟩ := partner_class g₂
      obtain ⟨x2, hx2⟩ := hG_ne g1'; obtain ⟨y2, hy2⟩ := hG_ne g2'
      exact hfinish p1 x2 p2 y2 g₁ g1' g₂ g2' hp1G hx2 hp2G hy2 hg1'_ne.symm h1t (hg1'_s.1 h1t) hg2'_ne.symm (by omega) (by have := hg2'_s.not.1 h2t; omega) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl)))
    · obtain ⟨g1', hg1'_ne, hg1'_s⟩ := partner_class g₁
      obtain ⟨g2', hg2'_ne, hg2'_s⟩ := partner_class g₂
      obtain ⟨x2, hx2⟩ := hG_ne g2'; obtain ⟨y2, hy2⟩ := hG_ne g1'
      exact hfinish p2 x2 p1 y2 g₂ g2' g₁ g1' hp2G hx2 hp1G hy2 hg2'_ne.symm h2t (hg2'_s.1 h2t) hg1'_ne.symm (by omega) (by have := hg1'_s.not.1 h1t; omega) (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl)
    · obtain ⟨x1, hx1⟩ := hG_ne 0; obtain ⟨x2, hx2⟩ := hG_ne 1
      exact hfinish x1 x2 p1 p2 0 1 g₁ g₂ hx1 hx2 hp1G hp2G (by decide) (by decide) (by decide) hg12 (by omega) (by omega) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
  -- Rule (R1a): if qA ∈ M f₁ ∩ M f₂, then M f₃ ∩ G_all = ∅!
  let G_all : Finset (Fin 33) := univ.biUnion G
  have hR1a : ∀ f₁ f₂ f₃ : Fin 3, f₁ ≠ f₂ → f₁ ≠ f₃ → f₂ ≠ f₃ →
      (M f₁ ∩ M f₂ ∩ A).Nonempty → M f₃ ∩ G_all = ∅ := by
    intro f₁ f₂ f₃ h12 h13 h23 ⟨qA, hqA_in⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have hqA1 : qA ∈ M f₁ := (Finset.mem_inter.1 (Finset.mem_inter.1 hqA_in).1).1
    have hqA2 : qA ∈ M f₂ := (Finset.mem_inter.1 (Finset.mem_inter.1 hqA_in).1).2
    have hqA : qA ∈ A := (Finset.mem_inter.1 hqA_in).2
    have hpm : p ∈ M f₃ := (Finset.mem_inter.1 hp).1
    obtain ⟨g, _, hpg⟩ := Finset.mem_biUnion.1 (Finset.mem_inter.1 hp).2
    obtain ⟨g', hg'_ne, hg'_s⟩ := partner_class g
    obtain ⟨p', hp'⟩ := hG_ne g'
    by_cases hgt : g.val < 3
    · obtain ⟨y1, hy1⟩ := hG_ne 3; obtain ⟨y2, hy2⟩ := hG_ne 4
      obtain ⟨f, hqf, hpf, _, _, _⟩ :=
        h5_hit qA p p' y1 y2 g g' 3 4 hqA hpg hp' hy1 hy2 hg'_ne.symm hgt (hg'_s.1 hgt) (by decide) (by decide) (by decide)
      have hf1 : f ≠ f₁ := fun h => hqf (h ▸ hqA1)
      have hf2 : f ≠ f₂ := fun h => hqf (h ▸ hqA2)
      have hf3 : f ≠ f₃ := fun h => hpf (h ▸ hpm)
      exact fin3_no_fourth f₁ f₂ f₃ f (by assumption) (by assumption) (by assumption) hf1 hf2 hf3
    · obtain ⟨x1, hx1⟩ := hG_ne 0; obtain ⟨x2, hx2⟩ := hG_ne 1
      obtain ⟨f, hqf, _, _, hpf, _⟩ :=
        h5_hit qA x1 x2 p p' 0 1 g g' hqA hx1 hx2 hpg hp' (by decide) (by decide) (by decide) hg'_ne.symm (by omega) (by have := hg'_s.not.1 hgt; omega)
      have hf1 : f ≠ f₁ := fun h => hqf (h ▸ hqA1)
      have hf2 : f ≠ f₂ := fun h => hqf (h ▸ hqA2)
      have hf3 : f ≠ f₃ := fun h => hpf (h ▸ hpm)
      exact fin3_no_fourth f₁ f₂ f₃ f (by assumption) (by assumption) (by assumption) hf1 hf2 hf3
  -- Define a f := |M f ∩ A|, b f := |M f ∩ G_all|, so a f + b f = 7.
  let a_cnt : Fin 3 → ℕ := fun f => (M f ∩ A).card
  let b_cnt : Fin 3 → ℕ := fun f => (M f ∩ G_all).card
  have hab_sum : ∀ f : Fin 3, a_cnt f + b_cnt f = 7 := by
    intro f
    have hdisj : Disjoint (M f ∩ A) (M f ∩ G_all) :=
      (by rw [Finset.disjoint_biUnion_right]; intro g _; exact hAG_disj g : Disjoint A G_all).mono
        Finset.inter_subset_right Finset.inter_subset_right
    have hU : (M f ∩ A) ∪ (M f ∩ G_all) = M f := by
      ext q; simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        have hv : q ∈ A ∪ G_all := by rw [hunion]; exact hM_sub f h
        rcases Finset.mem_union.1 hv with hA | hG
        · exact Or.inl ⟨h, hA⟩
        · exact Or.inr ⟨h, hG⟩
    rw [← Finset.card_union_of_disjoint hdisj, hU, hM_card f]
  have hb_sum_classes : ∀ f : Fin 3, b_cnt f = ∑ g : Fin 6, (M f ∩ G g).card := by
    intro f
    have hU : M f ∩ G_all = univ.biUnion (fun g => M f ∩ G g) := by
      ext q; simp [G_all]
    rw [show b_cnt f = (M f ∩ G_all).card from rfl, hU, Finset.card_biUnion]
    intro g₁ _ g₂ _ hne
    exact (hG_disj g₁ g₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
  have htwo_classes : ∀ f : Fin 3, 5 ≤ b_cnt f →
      ∃ g₁ g₂ : Fin 6, g₁ ≠ g₂ ∧ (M f ∩ G g₁).Nonempty ∧ (M f ∩ G g₂).Nonempty := by
    intro f hb
    by_contra hno; push Not at hno
    have hsum := hb_sum_classes f
    by_cases hex : ∃ g₀ : Fin 6, (M f ∩ G g₀).Nonempty
    · obtain ⟨g₀, hg₀⟩ := hex
      have hzero : ∀ g ∈ (univ : Finset (Fin 6)), g ≠ g₀ → (M f ∩ G g).card = 0 := by
        intro g _ hne
        exact Finset.card_eq_zero.2 (hno g₀ g hne.symm hg₀)
      rw [Finset.sum_eq_single g₀ hzero (by simp)] at hsum
      have hle4 : (M f ∩ G g₀).card ≤ 4 :=
        (Finset.card_le_card Finset.inter_subset_right).trans (by rw [(hG_prop g₀).2])
      omega
    · push Not at hex
      have : ∑ g : Fin 6, (M f ∩ G g).card = 0 :=
        Finset.sum_eq_zero fun g _ => Finset.card_eq_zero.2 (hex g)
      omega
  have hGall_disj : ∀ f₁ f₂ : Fin 3, f₁ ≠ f₂ → Disjoint (M f₁ ∩ G_all) (M f₂ ∩ G_all) := by
    intro f₁ f₂ hne
    rw [Finset.disjoint_left]
    intro q h1 h2
    obtain ⟨g, _, hqg⟩ := Finset.mem_biUnion.1 (Finset.mem_inter.1 h1).2
    exact Finset.disjoint_left.1 (hG_miss_disj g f₁ f₂ hne)
      (Finset.mem_inter.2 ⟨(Finset.mem_inter.1 h1).1, hqg⟩)
      (Finset.mem_inter.2 ⟨(Finset.mem_inter.1 h2).1, hqg⟩)
  -- Case split on whether two M f share a point in A
  by_cases hshare : ∃ f₁ f₂ : Fin 3, f₁ ≠ f₂ ∧ (M f₁ ∩ M f₂ ∩ A).Nonempty
  · -- Case 1: M f₁ ∩ M f₂ ∩ A nonempty => M f₃ ∩ G_all = ∅ => a f₃ = 7 => a f₁, a f₂ ≤ 1 => b f₁, b f₂ ≥ 6
    obtain ⟨f₁, f₂, h12, hne⟩ := hshare
    obtain ⟨f₃, h31, h32, _⟩ := third_fin3 f₁ f₂ h12
    have hE3 := hR1a f₁ f₂ f₃ h12 h31.symm h32.symm hne
    have hb3 : b_cnt f₃ = 0 := by change (M f₃ ∩ G_all).card = 0; simp [hE3]
    have ha3 : a_cnt f₃ = 7 := by have := hab_sum f₃; omega
    have hle_other : ∀ f : Fin 3, f ≠ f₃ → a_cnt f ≤ 1 := by
      intro f hf
      have hsub : M f ∩ A ⊆ A \ (M f₃ ∩ A) := by
        intro q hq
        refine Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 hq).2, fun h3 => ?_⟩
        have hqA := (Finset.mem_inter.1 hq).2
        have hqf := (Finset.mem_inter.1 hq).1
        have hq3 := (Finset.mem_inter.1 h3).1
        have hrem : M f₁ ∩ A ⊆ A ∧ M f₂ ∩ A ⊆ A := ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
        -- If f = f₁ and q ∈ M f₁ ∩ M f₃, we get M f₂ ∩ G_all = ∅ -> a f₂ = 7 -> contradiction!
        -- Wait: simpler! Since M f₁ ∩ M f₂ ∩ A ≠ ∅, pick q* ∈ M f₁ ∩ M f₂ ∩ A; q* ∉ M f₃ (by hA_no_all3)!
        -- Wait: we only know q* ∉ M f₃, so |A \ (M f₃ ∩ A)| = 1, and every q ∈ M f₁ ∩ A with q ∈ M f₃ ∩ A
        -- gives M f₂ ∩ G_all = ∅ -> a f₂ = 7 -> b f₂ = 0 -> M f₃ ∪ M f₂? Actually apply hR1a to (f, f₃, other)!
        obtain ⟨other, ho1, ho2, _⟩ := third_fin3 f f₃ hf
        have hEo := hR1a f f₃ other hf ho1.symm ho2.symm ⟨q, Finset.mem_inter.2 ⟨Finset.mem_inter.2 ⟨hqf, hq3⟩, hqA⟩⟩
        have hbo : b_cnt other = 0 := by change (M other ∩ G_all).card = 0; simp [hEo]
        have hao : a_cnt other = 7 := by have := hab_sum other; omega
        -- Now A has size 8, M f₃ ∩ A size 7, M other ∩ A size 7 => overlap ≥ 6!
        -- Wait: any q ∈ M f₃ ∩ M other ∩ A forces M f ∩ G_all = ∅ (a f = 7), so all 3 M's have size 7 in A (sum 21 > 2*8 = 16)!
        have hover : 6 ≤ (M f₃ ∩ A ∩ (M other ∩ A)).card := by
          have := Finset.card_union_add_card_inter (M f₃ ∩ A) (M other ∩ A)
          have hule : ((M f₃ ∩ A) ∪ (M other ∩ A)).card ≤ 8 :=
            (Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)).trans (by rw [hAc])
          have h1 : (M f₃ ∩ A).card = 7 := ha3
          have h2 : (M other ∩ A).card = 7 := hao
          omega
        obtain ⟨q2, hq2⟩ := Finset.card_pos.1 (by omega : 0 < (M f₃ ∩ A ∩ (M other ∩ A)).card)
        have hq2_3 : q2 ∈ M f₃ := (Finset.mem_inter.1 (Finset.mem_inter.1 hq2).1).1
        have hq2_o : q2 ∈ M other := (Finset.mem_inter.1 (Finset.mem_inter.1 hq2).2).1
        have hq2_A : q2 ∈ A := (Finset.mem_inter.1 (Finset.mem_inter.1 hq2).1).2
        have hEf := hR1a f₃ other f ho2.symm hf.symm ho1 ⟨q2, Finset.mem_inter.2 ⟨Finset.mem_inter.2 ⟨hq2_3, hq2_o⟩, hq2_A⟩⟩
        have hbf : b_cnt f = 0 := by change (M f ∩ G_all).card = 0; simp [hEf]
        have haf : a_cnt f = 7 := by have := hab_sum f; omega
        -- 3 subsets of size 7 in an 8-element set MUST have a common element!
        have hcommon : 0 < ((M f₃ ∩ A) ∩ (M other ∩ A) ∩ (M f ∩ A)).card := by
          have := Finset.card_union_add_card_inter ((M f₃ ∩ A) ∩ (M other ∩ A)) (M f ∩ A)
          have hule : (((M f₃ ∩ A) ∩ (M other ∩ A)) ∪ (M f ∩ A)).card ≤ 8 :=
            (Finset.card_le_card (Finset.union_subset (Finset.inter_subset_left.trans Finset.inter_subset_right) Finset.inter_subset_right)).trans (by rw [hAc])
          have h3 : (M f ∩ A).card = 7 := haf
          omega
        obtain ⟨q3, hq3⟩ := Finset.card_pos.1 hcommon
        have h3_A : q3 ∈ A := (Finset.mem_inter.1 (Finset.mem_inter.1 (Finset.mem_inter.1 hq3).1).1).2
        have h3_3 : q3 ∈ M f₃ := (Finset.mem_inter.1 (Finset.mem_inter.1 (Finset.mem_inter.1 hq3).1).1).1
        have h3_o : q3 ∈ M other := (Finset.mem_inter.1 (Finset.mem_inter.1 (Finset.mem_inter.1 hq3).1).2).1
        have h3_f : q3 ∈ M f := (Finset.mem_inter.1 (Finset.mem_inter.1 hq3).2).1
        exact hA_no_all3 q3 h3_A
          (fin3_all_mem (P := fun x => q3 ∈ M x) f f₃ other hf ho1.symm ho2.symm h3_f h3_3 h3_o)
      have hsub_c : (M f ∩ A).card ≤ (A \ (M f₃ ∩ A)).card := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hAc] at hsub_c
      change a_cnt f ≤ 8 - a_cnt f₃ at hsub_c
      omega
    have ha1 := hle_other f₁ h31.symm
    have ha2 := hle_other f₂ h32.symm
    have hb1 : 6 ≤ b_cnt f₁ := by have := hab_sum f₁; omega
    have hb2 : 6 ≤ b_cnt f₂ := by have := hab_sum f₂; omega
    obtain ⟨g1, g2, hg12, h1ne, h2ne⟩ := htwo_classes f₁ (by omega)
    obtain ⟨h1, h2, hh12, hh1ne, hh2ne⟩ := htwo_classes f₂ (by omega)
    have hqA3 : (M f₃ ∩ A).Nonempty := Finset.card_pos.1 (by change 0 < a_cnt f₃; omega)
    by_cases hgh : g1 = h1
    · exact hR1b f₃ f₁ f₂ h31 h32 h12 hqA3 g1 h2 (hgh ▸ hh12) ⟨h1ne, hh2ne⟩
    · exact hR1b f₃ f₁ f₂ h31 h32 h12 hqA3 g1 h1 hgh ⟨h1ne, hh1ne⟩
  · -- Case 2: M 0 ∩ A, M 1 ∩ A, M 2 ∩ A pairwise disjoint => a 0 + a 1 + a 2 ≤ 8
    push Not at hshare
    have ha_disj : ∀ f₁ f₂ : Fin 3, f₁ ≠ f₂ → Disjoint (M f₁ ∩ A) (M f₂ ∩ A) := by
      intro f₁ f₂ hne
      rw [Finset.disjoint_left]
      intro q h1 h2
      have hemp := hshare f₁ f₂ hne
      have : q ∈ M f₁ ∩ M f₂ ∩ A :=
        Finset.mem_inter.2 ⟨Finset.mem_inter.2 ⟨(Finset.mem_inter.1 h1).1, (Finset.mem_inter.1 h2).1⟩, (Finset.mem_inter.1 h1).2⟩
      simp [hemp] at this
    have ha_sum_le : a_cnt 0 + a_cnt 1 + a_cnt 2 ≤ 8 := by
      have hcard : (univ.biUnion fun f : Fin 3 => M f ∩ A).card ≤ 8 :=
        (Finset.card_le_card (Finset.biUnion_subset.2 fun f _ => Finset.inter_subset_right)).trans (by rw [hAc])
      rw [Finset.card_biUnion (fun f₁ _ f₂ _ hne => ha_disj f₁ f₂ hne), Fin.sum_univ_three] at hcard
      exact hcard
    by_cases hposA : ∃ f₁ : Fin 3, 0 < a_cnt f₁
    · -- Subcase 2a: some f₁ has a f₁ > 0
      obtain ⟨f₁, hf₁⟩ := hposA
      have hqA1 : (M f₁ ∩ A).Nonempty := Finset.card_pos.1 hf₁
      obtain ⟨f₂, f₃, h23, h12, h13⟩ : ∃ f₂ f₃ : Fin 3, f₂ ≠ f₃ ∧ f₁ ≠ f₂ ∧ f₁ ≠ f₃ := by
        fin_cases f₁
        · exact ⟨1, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 1, by decide, by decide, by decide⟩
      by_cases hb2 : b_cnt f₂ = 0
      · have ha2 : a_cnt f₂ = 7 := by have := hab_sum f₂; omega
        have hsum3 : a_cnt f₁ + a_cnt f₂ + a_cnt f₃ ≤ 8 := by
          have hperm := fin3_sum_perm a_cnt f₁ f₂ f₃ h12 h13 h23; omega
        have ha1 : a_cnt f₁ = 1 := by omega
        have ha3 : a_cnt f₃ = 0 := by omega
        have hb1 : b_cnt f₁ = 6 := by have := hab_sum f₁; omega
        have hb3 : b_cnt f₃ = 7 := by have := hab_sum f₃; omega
        have hqA2 : (M f₂ ∩ A).Nonempty := Finset.card_pos.1 (by change 0 < a_cnt f₂; omega)
        obtain ⟨g1, g2, hg12, h1ne, h2ne⟩ := htwo_classes f₁ (by omega)
        obtain ⟨h1, _, _, hh1ne, _⟩ := htwo_classes f₃ (by omega)
        by_cases hgh : g1 = h1
        · exact hR1b f₂ f₁ f₃ h12.symm h23 h13 hqA2 g2 h1 (fun h => hg12 (hgh.trans h.symm)) ⟨h2ne, hh1ne⟩
        · exact hR1b f₂ f₁ f₃ h12.symm h23 h13 hqA2 g1 h1 hgh ⟨h1ne, hh1ne⟩
      · by_cases hb3 : b_cnt f₃ = 0
        · have ha3 : a_cnt f₃ = 7 := by have := hab_sum f₃; omega
          have hsum3 : a_cnt f₁ + a_cnt f₂ + a_cnt f₃ ≤ 8 := by
            have hperm := fin3_sum_perm a_cnt f₁ f₂ f₃ h12 h13 h23; omega
          have ha1 : a_cnt f₁ = 1 := by omega
          have ha2 : a_cnt f₂ = 0 := by omega
          have hb1 : b_cnt f₁ = 6 := by have := hab_sum f₁; omega
          have hb2' : b_cnt f₂ = 7 := by have := hab_sum f₂; omega
          have hqA3 : (M f₃ ∩ A).Nonempty := Finset.card_pos.1 (by change 0 < a_cnt f₃; omega)
          obtain ⟨g1, g2, hg12, h1ne, h2ne⟩ := htwo_classes f₁ (by omega)
          obtain ⟨h1, _, _, hh1ne, _⟩ := htwo_classes f₂ (by omega)
          by_cases hgh : g1 = h1
          · exact hR1b f₃ f₁ f₂ h13.symm h23.symm h12 hqA3 g2 h1 (fun h => hg12 (hgh.trans h.symm)) ⟨h2ne, hh1ne⟩
          · exact hR1b f₃ f₁ f₂ h13.symm h23.symm h12 hqA3 g1 h1 hgh ⟨h1ne, hh1ne⟩
        · -- Both b f₂ > 0 and b f₃ > 0: (R1b) forces both M f₂ ∩ G_all and M f₃ ∩ G_all into ONE class g₀!
          obtain ⟨p2, hp2⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hb2)
          obtain ⟨g₀, _, hpg₀⟩ := Finset.mem_biUnion.1 (Finset.mem_inter.1 hp2).2
          have h2_in : (M f₂ ∩ G g₀).Nonempty := ⟨p2, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hp2).1, hpg₀⟩⟩
          have h3_sub : M f₃ ∩ G_all ⊆ G g₀ := by
            intro q hq
            obtain ⟨g, _, hqg⟩ := Finset.mem_biUnion.1 (Finset.mem_inter.1 hq).2
            by_cases hg : g = g₀
            · exact hg ▸ hqg
            · exact absurd ⟨h2_in, ⟨q, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hq).1, hqg⟩⟩⟩
                (hR1b f₁ f₂ f₃ h12 h13 h23 hqA1 g₀ g (Ne.symm hg))
          obtain ⟨p3, hp3⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hb3)
          have h3_in : (M f₃ ∩ G g₀).Nonempty := ⟨p3, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hp3).1, h3_sub hp3⟩⟩
          have h2_sub : M f₂ ∩ G_all ⊆ G g₀ := by
            intro q hq
            obtain ⟨g, _, hqg⟩ := Finset.mem_biUnion.1 (Finset.mem_inter.1 hq).2
            by_cases hg : g = g₀
            · exact hg ▸ hqg
            · exact absurd ⟨⟨q, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hq).1, hqg⟩⟩, h3_in⟩
                (hR1b f₁ f₂ f₃ h12 h13 h23 hqA1 g g₀ hg)
          have hsum_le4 : b_cnt f₂ + b_cnt f₃ ≤ 4 := by
            rw [show b_cnt f₂ = (M f₂ ∩ G_all).card from rfl,
                show b_cnt f₃ = (M f₃ ∩ G_all).card from rfl,
                ← Finset.card_union_of_disjoint (hGall_disj f₂ f₃ h23)]
            exact (Finset.card_le_card (Finset.union_subset h2_sub h3_sub)).trans (by rw [(hG_prop g₀).2])
          have ha2_eq := hab_sum f₂
          have ha3_eq := hab_sum f₃
          have hperm := fin3_sum_perm a_cnt f₁ f₂ f₃ h12 h13 h23; omega
    · -- Subcase 2b: a 0 = a 1 = a 2 = 0 => b 0 = b 1 = b 2 = 7!
      push Not at hposA
      have hb7 : ∀ f : Fin 3, b_cnt f = 7 := by
        intro f; have := hab_sum f; have := hposA f; omega
      let T_all : Finset (Fin 33) := G 0 ∪ G 1 ∪ G 2
      let U_all : Finset (Fin 33) := G 3 ∪ G 4 ∪ G 5
      have hTU_eq : T_all ∪ U_all = G_all := by
        ext q; simp only [T_all, U_all, G_all, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro (((h | h) | h) | ((h | h) | h))
          · exact ⟨0, h⟩
          · exact ⟨1, h⟩
          · exact ⟨2, h⟩
          · exact ⟨3, h⟩
          · exact ⟨4, h⟩
          · exact ⟨5, h⟩
        · rintro ⟨g, hg⟩; fin_cases g
          · exact Or.inl (Or.inl (Or.inl hg))
          · exact Or.inl (Or.inl (Or.inr hg))
          · exact Or.inl (Or.inr hg)
          · exact Or.inr (Or.inl (Or.inl hg))
          · exact Or.inr (Or.inl (Or.inr hg))
          · exact Or.inr (Or.inr hg)
      have hTU_d : Disjoint T_all U_all := by
        rw [Finset.disjoint_left]; intro q hT hU
        simp only [T_all, U_all, Finset.mem_union] at hT hU
        rcases hT with (h1 | h1) | h1 <;> rcases hU with (h2 | h2) | h2
        · exact Finset.disjoint_left.1 (hG_disj 0 3 (by decide)) h1 h2
        · exact Finset.disjoint_left.1 (hG_disj 0 4 (by decide)) h1 h2
        · exact Finset.disjoint_left.1 (hG_disj 0 5 (by decide)) h1 h2
        · exact Finset.disjoint_left.1 (hG_disj 1 3 (by decide)) h1 h2
        · exact Finset.disjoint_left.1 (hG_disj 1 4 (by decide)) h1 h2
        · exact Finset.disjoint_left.1 (hG_disj 1 5 (by decide)) h1 h2
        · exact Finset.disjoint_left.1 (hG_disj 2 3 (by decide)) h1 h2
        · exact Finset.disjoint_left.1 (hG_disj 2 4 (by decide)) h1 h2
        · exact Finset.disjoint_left.1 (hG_disj 2 5 (by decide)) h1 h2
      have hT_card : T_all.card = 12 := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hG_disj 0 2 (by decide), hG_disj 1 2 (by decide)⟩),
            Finset.card_union_of_disjoint (hG_disj 0 1 (by decide)),
            (hG_prop 0).2, (hG_prop 1).2, (hG_prop 2).2]
      have hU_card : U_all.card = 12 := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hG_disj 3 5 (by decide), hG_disj 4 5 (by decide)⟩),
            Finset.card_union_of_disjoint (hG_disj 3 4 (by decide)),
            (hG_prop 3).2, (hG_prop 4).2, (hG_prop 5).2]
      have hsub_T : ∀ f : Fin 3, M f ∩ T_all ⊆ M f ∩ G_all := fun f q hq =>
        Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hq).1, by rw [← hTU_eq]; exact Finset.mem_union_left _ (Finset.mem_inter.1 hq).2⟩
      have hsub_U : ∀ f : Fin 3, M f ∩ U_all ⊆ M f ∩ G_all := fun f q hq =>
        Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hq).1, by rw [← hTU_eq]; exact Finset.mem_union_right _ (Finset.mem_inter.1 hq).2⟩
      have htot_TU : ∑ f : Fin 3, ((M f ∩ T_all).card + (M f ∩ U_all).card) = 21 := by
        have : ∀ f : Fin 3, (M f ∩ T_all).card + (M f ∩ U_all).card = 7 := by
          intro f
          rw [← Finset.card_union_of_disjoint (hTU_d.mono Finset.inter_subset_right Finset.inter_subset_right)]
          have hEq : (M f ∩ T_all) ∪ (M f ∩ U_all) = M f ∩ G_all := by
            rw [← Finset.inter_union_distrib_left, hTU_eq]
          rw [hEq]; exact hb7 f
        rw [Finset.sum_congr rfl fun f _ => this f]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        rfl
      rw [Finset.sum_add_distrib] at htot_TU
      have hT_sum_ge : 9 ≤ ∑ f : Fin 3, (M f ∩ T_all).card := by
        have hU_disj : Set.PairwiseDisjoint (↑(univ : Finset (Fin 3))) (fun f => M f ∩ U_all) :=
          fun f₁ _ f₂ _ hne => (hGall_disj f₁ f₂ hne).mono (hsub_U f₁) (hsub_U f₂)
        have hU_sum_le : ∑ f : Fin 3, (M f ∩ U_all).card ≤ 12 := by
          rw [← Finset.card_biUnion hU_disj]
          exact (Finset.card_le_card (Finset.biUnion_subset.2 fun f _ => Finset.inter_subset_right)).trans (by rw [hU_card])
        omega
      have hU_sum_ge : 9 ≤ ∑ f : Fin 3, (M f ∩ U_all).card := by
        have hT_disj : Set.PairwiseDisjoint (↑(univ : Finset (Fin 3))) (fun f => M f ∩ T_all) :=
          fun f₁ _ f₂ _ hne => (hGall_disj f₁ f₂ hne).mono (hsub_T f₁) (hsub_T f₂)
        have hT_sum_le : ∑ f : Fin 3, (M f ∩ T_all).card ≤ 12 := by
          rw [← Finset.card_biUnion hT_disj]
          exact (Finset.card_le_card (Finset.biUnion_subset.2 fun f _ => Finset.inter_subset_right)).trans (by rw [hT_card])
        omega
      -- Pick f₁ hitting T_all, and f₂ ≠ f₁ hitting U_all (since each M f has size 7 < 9, at least 2 f's hit U_all)
      have ex_T : ∃ f₁ : Fin 3, (M f₁ ∩ T_all).Nonempty := by
        by_contra hno; push Not at hno
        have : ∑ f : Fin 3, (M f ∩ T_all).card = 0 :=
          Finset.sum_eq_zero fun f _ => Finset.card_eq_zero.2 (hno f)
        omega
      obtain ⟨f₁, p₁, hp₁⟩ := ex_T
      have ex_U : ∃ f₂ : Fin 3, f₂ ≠ f₁ ∧ (M f₂ ∩ U_all).Nonempty := by
        by_contra hno; push Not at hno
        have hzero : ∀ f ∈ (univ : Finset (Fin 3)), f ≠ f₁ → (M f ∩ U_all).card = 0 :=
          fun f _ hne => Finset.card_eq_zero.2 (hno f hne)
        rw [Finset.sum_eq_single f₁ hzero (by simp)] at hU_sum_ge
        have hle7 : (M f₁ ∩ U_all).card ≤ 7 := (Finset.card_le_card Finset.inter_subset_left).trans (by rw [hM_card f₁])
        omega
      obtain ⟨f₂, h21, p₂, hp₂⟩ := ex_U
      obtain ⟨f₃, h31, h32, _⟩ := third_fin3 f₁ f₂ h21.symm
      have hp₁m : p₁ ∈ M f₁ := (Finset.mem_inter.1 hp₁).1
      have hp₂m : p₂ ∈ M f₂ := (Finset.mem_inter.1 hp₂).1
      have ex_g1 : ∃ g₁ : Fin 6, g₁.val < 3 ∧ p₁ ∈ G g₁ := by
        have := (Finset.mem_inter.1 hp₁).2
        simp only [T_all, Finset.mem_union] at this
        rcases this with (h | h) | h
        · exact ⟨0, by decide, h⟩
        · exact ⟨1, by decide, h⟩
        · exact ⟨2, by decide, h⟩
      have ex_g2 : ∃ g₂ : Fin 6, 3 ≤ g₂.val ∧ p₂ ∈ G g₂ := by
        have := (Finset.mem_inter.1 hp₂).2
        simp only [U_all, Finset.mem_union] at this
        rcases this with (h | h) | h
        · exact ⟨3, by decide, h⟩
        · exact ⟨4, by decide, h⟩
        · exact ⟨5, by decide, h⟩
      obtain ⟨g₁, hg1_t, hp₁G⟩ := ex_g1
      obtain ⟨g₂, hg2_u, hp₂G⟩ := ex_g2
      have hg12 : g₁ ≠ g₂ := fun h => by rw [h] at hg1_t; omega
      -- Since M f₁ hits G g₁ and M f₂ hits G g₂, |M f₃ ∩ (G g₁ ∪ G g₂)| ≤ 3 + 3 = 6 < 7 = |M f₃ ∩ G_all|!
      have hc1 : (M f₃ ∩ G g₁).card ≤ 3 := by
        have hd := hG_miss_disj g₁ f₁ f₃ h31.symm
        have hu : ((M f₁ ∩ G g₁) ∪ (M f₃ ∩ G g₁)).card ≤ 4 :=
          (Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)).trans (by rw [(hG_prop g₁).2])
        rw [Finset.card_union_of_disjoint hd] at hu
        have hpos1 : 1 ≤ (M f₁ ∩ G g₁).card := Finset.card_pos.2 ⟨p₁, Finset.mem_inter.2 ⟨hp₁m, hp₁G⟩⟩
        omega
      have hc2 : (M f₃ ∩ G g₂).card ≤ 3 := by
        have hd := hG_miss_disj g₂ f₂ f₃ h32.symm
        have hu : ((M f₂ ∩ G g₂) ∪ (M f₃ ∩ G g₂)).card ≤ 4 :=
          (Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)).trans (by rw [(hG_prop g₂).2])
        rw [Finset.card_union_of_disjoint hd] at hu
        have hpos2 : 1 ≤ (M f₂ ∩ G g₂).card := Finset.card_pos.2 ⟨p₂, Finset.mem_inter.2 ⟨hp₂m, hp₂G⟩⟩
        omega
      have hsub_ne : ¬ (M f₃ ∩ G_all ⊆ (M f₃ ∩ G g₁) ∪ (M f₃ ∩ G g₂)) := by
        intro hsub
        have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hb3' : (M f₃ ∩ G_all).card = 7 := hb7 f₃
        omega
      obtain ⟨p₃, hp₃_in, hp₃_not⟩ := Finset.not_subset.1 hsub_ne
      have hp₃m : p₃ ∈ M f₃ := (Finset.mem_inter.1 hp₃_in).1
      obtain ⟨g₃, _, hp₃G⟩ := Finset.mem_biUnion.1 (Finset.mem_inter.1 hp₃_in).2
      have hg31 : g₃ ≠ g₁ := fun h => hp₃_not (Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hp₃m, h ▸ hp₃G⟩))
      have hg32 : g₃ ≠ g₂ := fun h => hp₃_not (Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hp₃m, h ▸ hp₃G⟩))
      -- Pick any qA ∈ A (|A| = 8 > 0) and apply h5_hit!
      obtain ⟨qA, hqA⟩ := Finset.card_pos.1 (by omega : 0 < A.card)
      by_cases hg3_t : g₃.val < 3
      · obtain ⟨g2', hg2'_ne, hg2'_s⟩ := partner_class g₂
        obtain ⟨y2, hy2⟩ := hG_ne g2'
        obtain ⟨f, _, hp1f, hp3f, hp2f, _⟩ :=
          h5_hit qA p₁ p₃ p₂ y2 g₁ g₃ g₂ g2' hqA hp₁G hp₃G hp₂G hy2 hg31.symm hg1_t hg3_t hg2'_ne.symm (by omega) (by have := hg2'_s.not.1 (by omega); omega)
        have hf1 : f ≠ f₁ := fun h => hp1f (h ▸ hp₁m)
        have hf2 : f ≠ f₂ := fun h => hp2f (h ▸ hp₂m)
        have hf3 : f ≠ f₃ := fun h => hp3f (h ▸ hp₃m)
        exact fin3_no_fourth f₁ f₂ f₃ f h21.symm h31.symm h32.symm hf1 hf2 hf3
      · obtain ⟨g1', hg1'_ne, hg1'_s⟩ := partner_class g₁
        obtain ⟨x2, hx2⟩ := hG_ne g1'
        obtain ⟨f, _, hp1f, _, hp2f, hp3f⟩ :=
          h5_hit qA p₁ x2 p₂ p₃ g₁ g1' g₂ g₃ hqA hp₁G hx2 hp₂G hp₃G hg1'_ne.symm hg1_t (hg1'_s.1 hg1_t) hg32.symm (by omega) (by omega)
        have hf1 : f ≠ f₁ := fun h => hp1f (h ▸ hp₁m)
        have hf2 : f ≠ f₂ := fun h => hp2f (h ▸ hp₂m)
        have hf3 : f ≠ f₃ := fun h => hp3f (h ▸ hp₃m)
        exact fin3_no_fourth f₁ f₂ f₃ f h21.symm h31.symm h32.symm hf1 hf2 hf3

#print axioms C33_25_5_no_covering_10

end CoveringDesign.C33_25_5
