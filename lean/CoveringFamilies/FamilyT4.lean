import CoveringFamilies.LinkClassification

/-!
# Family I: Sharp Infinite Lower Bound `C(6m + 1, 4m + 1, 4) ≥ 11` for all `m ≥ 3`

Pure Lean 4 kernel-verified proof beating the Schönheim bound `9` by `+2`:
* `covering_lb_11_t4`: `∀ m ≥ 3, C(6m + 1, 4m + 1, 4) ≥ 11`
* `C19_13_4_ge_11` (`m = 3`)
* `C25_17_4_ge_11` (`m = 4`, replaces `arXiv:2610.31696`'s DRAT proof)
* `C31_21_4_ge_11` (`m = 5`, closes `ljcr-c-31-21-4` with zero SAT/DRAT dependency!)
* `C37_25_4_ge_11` (`m = 6`)

Proof uses the elementary **Double-Hit Side-Isolation** lemma on the unique
`K₃ ⊔ K₃ × m` link of a degree-6 anchor point. Sharp at `m = 2` (`C(13, 9, 4) = 10`,
see `CoveringFamilies.Sharpness`).

Zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, strictly standard Lean axioms.
-/

namespace CoveringDesign.Families

open Finset CoveringDesign

/-! ## Step 1: Schönheim chain for `(6m + 1, 4m + 1, 4)` -/

theorem lb_t4_step1 {α ι : Type*} [DecidableEq α] {m : ℕ} (hm : 1 ≤ m)
    {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 6 * m - 2) (hcov : IsCovering V (4 * m - 2) 1 F B) : 2 ≤ F.card := by
  have h := covering_t1 hcov
  by_contra hlt
  have hle : F.card ≤ 1 := by omega
  have hmul := Nat.mul_le_mul_right (4 * m - 2) hle
  omega

theorem lb_t4_step2 {α ι : Type*} [DecidableEq α] [DecidableEq ι] {m : ℕ} (hm : 1 ≤ m)
    {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 6 * m - 1) (hcov : IsCovering V (4 * m - 1) 2 F B) : 4 ≤ F.card := by
  have hdeg : ∀ p ∈ V, 2 ≤ (F.filter fun j => p ∈ B j).card := by
    intro p hp
    have hl := link_covering hcov hp
    have hVp : (V.erase p).card = 6 * m - 2 := by rw [Finset.card_erase_of_mem hp, hV]; omega
    exact lb_t4_step1 hm hVp (by simpa [show 4 * m - 1 - 1 = 4 * m - 2 by omega] using hl)
  have h := schonheim_step hcov hdeg
  by_contra hlt
  have hle : F.card ≤ 3 := by omega
  have hmul := Nat.mul_le_mul_right (4 * m - 1) hle
  omega

theorem lb_t4_step3 {α ι : Type*} [DecidableEq α] [DecidableEq ι] {m : ℕ} (hm : 1 ≤ m)
    {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 6 * m) (hcov : IsCovering V (4 * m) 3 F B) : 6 ≤ F.card := by
  have hdeg : ∀ p ∈ V, 4 ≤ (F.filter fun j => p ∈ B j).card := by
    intro p hp
    have hl := link_covering hcov hp
    have hVp : (V.erase p).card = 6 * m - 1 := by rw [Finset.card_erase_of_mem hp, hV]
    exact lb_t4_step2 hm hVp (by simpa [show 4 * m - 1 = 4 * m - 1 from rfl] using hl)
  have h := schonheim_step hcov hdeg
  by_contra hlt
  have hle : F.card ≤ 5 := by omega
  have hmul := Nat.mul_le_mul_right (4 * m) hle
  omega

theorem point_deg_ge_6_t4 {α ι : Type*} [DecidableEq α] [DecidableEq ι] {m : ℕ} (hm : 1 ≤ m)
    {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 6 * m + 1) (hcov : IsCovering V (4 * m + 1) 4 F B) :
    ∀ p ∈ V, 6 ≤ (F.filter fun j => p ∈ B j).card := by
  intro p hp
  have hl := link_covering hcov hp
  have hVp : (V.erase p).card = 6 * m := by rw [Finset.card_erase_of_mem hp, hV]; omega
  exact lb_t4_step3 hm hVp (by simpa using hl)

theorem exists_deg_6_t4 {α ι : Type*} [DecidableEq α] [DecidableEq ι] {m : ℕ} (hm : 2 ≤ m)
    {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 6 * m + 1) (hF : F.card = 10) (hcov : IsCovering V (4 * m + 1) 4 F B) :
    ∃ p ∈ V, (F.filter fun j => p ∈ B j).card = 6 := by
  refine exists_exact_deg hcov (point_deg_ge_6_t4 (by omega) hV hcov) ?_
  rw [hF, hV]; omega

/-! ## Step 2: Small `Fin 3` / `Fin 4` helpers -/

private lemma other_two_fin3 (a : Fin 3) : ∃ b c : Fin 3, b ≠ a ∧ c ≠ a ∧ b ≠ c := by
  fin_cases a
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

private lemma other_two_fin4 {f₀ f₁ : Fin 4} (h01 : f₀ ≠ f₁) :
    ∃ f₂ f₃ : Fin 4, f₂ ≠ f₀ ∧ f₂ ≠ f₁ ∧ f₃ ≠ f₀ ∧ f₃ ≠ f₁ ∧ f₂ ≠ f₃ := by
  fin_cases f₀ <;> fin_cases f₁
  all_goals first
    | exact absurd rfl h01
    | exact ⟨2, 3, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨0, 3, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide⟩

private lemma fin4_no_fifth {a b c d x : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) (hxd : x ≠ d) : False := by
  have h5 : ({a, b, c, d, x} : Finset (Fin 4)).card = 5 := by
    simp [hab, hac, had, hbc, hbd, hcd, hxa.symm, hxb.symm, hxc.symm, hxd.symm]
  have hle : ({a, b, c, d, x} : Finset (Fin 4)).card ≤ 4 := by
    simpa using Finset.card_le_univ ({a, b, c, d, x} : Finset (Fin 4))
  omega

private lemma fin4_all_three_imp_fourth_not {f₀ f₁ f₂ f₃ : Fin 4}
    (h01 : f₀ ≠ f₁) (h02 : f₀ ≠ f₂) (h03 : f₀ ≠ f₃)
    (h12 : f₁ ≠ f₂) (h13 : f₁ ≠ f₃) (h23 : f₂ ≠ f₃)
    {P : Fin 4 → Prop} (h0 : P f₀) (h1 : P f₁) (h2 : P f₂) (h3 : P f₃) (f : Fin 4) : P f := by
  by_contra hnf
  have hne0 : f ≠ f₀ := fun h => hnf (h ▸ h0)
  have hne1 : f ≠ f₁ := fun h => hnf (h ▸ h1)
  have hne2 : f ≠ f₂ := fun h => hnf (h ▸ h2)
  have hne3 : f ≠ f₃ := fun h => hnf (h ▸ h3)
  exact fin4_no_fifth h01 h02 h03 h12 h13 h23 hne0 hne1 hne2 hne3

private lemma card_mult_le_two_not_mem {α : Type*} [DecidableEq α]
    {M : Fin 4 → Finset α} {x : α}
    (hmult : (univ.filter fun f : Fin 4 => x ∈ M f).card ≤ 2)
    {f₀ f₁ f : Fin 4} (h01 : f₀ ≠ f₁) (hf0 : f ≠ f₀) (hf1 : f ≠ f₁)
    (h0 : x ∈ M f₀) (h1 : x ∈ M f₁) : x ∉ M f := by
  intro hf
  have hsub : ({f₀, f₁, f} : Finset (Fin 4)) ⊆ univ.filter fun i : Fin 4 => x ∈ M i := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hi with rfl | rfl | rfl <;> assumption
  have h3 : ({f₀, f₁, f} : Finset (Fin 4)).card = 3 := by
    simp [h01, hf0.symm, hf1.symm]
  have hle := Finset.card_le_card hsub
  omega

/-! ## Step 3: Double-Hit Side-Isolation Lemma -/

private theorem double_hit_side_isolation {α : Type*} [DecidableEq α] {m : ℕ} (hm : 2 ≤ m)
    (Gs Gt : Fin 3 → Finset α)
    (hGs_card : ∀ a, (Gs a).card = m) (hGt_card : ∀ b, (Gt b).card = m)
    (_hGs_disj : ∀ a₁ a₂, a₁ ≠ a₂ → Disjoint (Gs a₁) (Gs a₂))
    (_hGt_disj : ∀ b₁ b₂, b₁ ≠ b₂ → Disjoint (Gt b₁) (Gt b₂))
    (hST_disj : ∀ a b, Disjoint (Gs a) (Gt b))
    (M : Fin 4 → Finset α)
    (hM_sub : ∀ f, M f ⊆ (univ.biUnion Gs) ∪ (univ.biUnion Gt))
    (hM_card : ∀ f, (M f).card = 2 * m - 1)
    (hmult : ∀ q ∈ (univ.biUnion Gs) ∪ (univ.biUnion Gt),
      (univ.filter fun f : Fin 4 => q ∈ M f).card ≤ 2)
    (h4_hit : ∀ (a₁ a₂ b₁ b₂ : Fin 3) (q₁ q₂ q₃ q₄ : α),
      a₁ ≠ a₂ → b₁ ≠ b₂ → q₁ ∈ Gs a₁ → q₂ ∈ Gs a₂ → q₃ ∈ Gt b₁ → q₄ ∈ Gt b₂ →
      ∃ f : Fin 4, q₁ ∉ M f ∧ q₂ ∉ M f ∧ q₃ ∉ M f ∧ q₄ ∉ M f)
    {f₀ f₁ f₂ f₃ : Fin 4}
    (h01 : f₀ ≠ f₁) (h02 : f₀ ≠ f₂) (h03 : f₀ ≠ f₃)
    (h12 : f₁ ≠ f₂) (h13 : f₁ ≠ f₃) (h23 : f₂ ≠ f₃)
    {a₀ : Fin 3} {x : α} (hx_in : x ∈ Gs a₀) (hx0 : x ∈ M f₀) (hx1 : x ∈ M f₁) :
    M f₂ ⊆ univ.biUnion Gs ∧ M f₃ ⊆ univ.biUnion Gs := by
  let S_all : Finset α := univ.biUnion Gs
  let T_all : Finset α := univ.biUnion Gt
  have hx_U : x ∈ S_all ∪ T_all :=
    Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨a₀, mem_univ a₀, hx_in⟩)
  have hx_not2 : x ∉ M f₂ :=
    card_mult_le_two_not_mem (hmult x hx_U) h01 h02.symm h12.symm hx0 hx1
  have hx_not3 : x ∉ M f₃ :=
    card_mult_le_two_not_mem (hmult x hx_U) h01 h03.symm h13.symm hx0 hx1
  -- Sublemma 1: if f hits T_all, then the paired index f' misses S_all \ Gs a₀
  have hsub1 : ∀ (i j : Fin 4),
      (i = f₂ ∧ j = f₃ ∨ i = f₃ ∧ j = f₂) →
      (M i ∩ T_all).Nonempty →
      ∀ a : Fin 3, a ≠ a₀ → M j ∩ Gs a = ∅ := by
    intro i j hij ⟨q, hq⟩ a ha
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have hqi : q ∈ M i := (Finset.mem_inter.1 hq).1
    obtain ⟨b₁, _, hqb₁⟩ := Finset.mem_biUnion.1 (Finset.mem_inter.1 hq).2
    have hpj : p ∈ M j := (Finset.mem_inter.1 hp).1
    have hpa : p ∈ Gs a := (Finset.mem_inter.1 hp).2
    obtain ⟨b₂, _, hb₂ne, _⟩ : ∃ b₂ b₃ : Fin 3, b₂ ≠ b₁ ∧ b₃ ≠ b₁ := by
      obtain ⟨b₂, b₃, h2, h3, _⟩ := other_two_fin3 b₁; exact ⟨b₂, b₃, h2, h3⟩
    obtain ⟨q', hq'⟩ := Finset.card_pos.1 (by rw [hGt_card b₂]; omega : 0 < (Gt b₂).card)
    obtain ⟨f, h1, h2, h3, h4⟩ := h4_hit a₀ a b₁ b₂ x p q q' ha.symm hb₂ne.symm hx_in hpa hqb₁ hq'
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hall := fin4_all_three_imp_fourth_not h01 h02 h03 h12 h13 h23
        (P := fun k => x ∈ M k ∨ p ∈ M k ∨ q ∈ M k)
        (Or.inl hx0) (Or.inl hx1) (Or.inr (Or.inr hqi)) (Or.inr (Or.inl hpj)) f
      rcases hall with h | h | h
      · exact h1 h
      · exact h2 h
      · exact h3 h
    · have hall := fin4_all_three_imp_fourth_not h01 h02 h03 h12 h13 h23
        (P := fun k => x ∈ M k ∨ p ∈ M k ∨ q ∈ M k)
        (Or.inl hx0) (Or.inl hx1) (Or.inr (Or.inl hpj)) (Or.inr (Or.inr hqi)) f
      rcases hall with h | h | h
      · exact h1 h
      · exact h2 h
      · exact h3 h
  -- Sublemma 2: f₂ and f₃ cannot hit distinct classes in Gt
  have hsub2 : ∀ b₁ b₂ : Fin 3, b₁ ≠ b₂ →
      ¬ ((M f₂ ∩ Gt b₁).Nonempty ∧ (M f₃ ∩ Gt b₂).Nonempty) := by
    intro b₁ b₂ hne ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩
    obtain ⟨a₁, _, ha₁ne, _⟩ := other_two_fin3 a₀
    obtain ⟨p, hp⟩ := Finset.card_pos.1 (by rw [hGs_card a₁]; omega : 0 < (Gs a₁).card)
    obtain ⟨f, h1, _, h3, h4⟩ := h4_hit a₀ a₁ b₁ b₂ x p q₁ q₂ ha₁ne.symm hne hx_in hp
      (Finset.mem_inter.1 hq₁).2 (Finset.mem_inter.1 hq₂).2
    have hq1_2 : q₁ ∈ M f₂ := (Finset.mem_inter.1 hq₁).1
    have hq2_3 : q₂ ∈ M f₃ := (Finset.mem_inter.1 hq₂).1
    have hall := fin4_all_three_imp_fourth_not h01 h02 h03 h12 h13 h23
      (P := fun k => x ∈ M k ∨ q₁ ∈ M k ∨ q₂ ∈ M k)
      (Or.inl hx0) (Or.inl hx1) (Or.inr (Or.inl hq1_2)) (Or.inr (Or.inr hq2_3)) f
    rcases hall with h | h | h
    · exact h1 h
    · exact h3 h
    · exact h4 h
  -- Helper: M i ⊆ S_all when M i ∩ T_all = ∅
  have hsub_of_empty : ∀ i : Fin 4, M i ∩ T_all = ∅ → M i ⊆ S_all := by
    intro i hemp q hq
    rcases Finset.mem_union.1 (hM_sub i hq) with hS | hT
    · exact hS
    · have : q ∈ M i ∩ T_all := Finset.mem_inter.2 ⟨hq, hT⟩
      simp [hemp] at this
  -- Case split on whether f₂, f₃ hit T_all
  by_cases h2T : (M f₂ ∩ T_all).Nonempty
  · by_cases h3T : (M f₃ ∩ T_all).Nonempty
    · -- Both hit T_all: force M f₂ = M f₃ = (Gs a₀).erase x ∪ Gt b₀, then M f₀ ⊆ Gs a₀, contradiction!
      exfalso
      obtain ⟨q₂, hq₂⟩ := h2T
      obtain ⟨b₀, _, hq₂b⟩ := Finset.mem_biUnion.1 (Finset.mem_inter.1 hq₂).2
      have h2b : (M f₂ ∩ Gt b₀).Nonempty := ⟨q₂, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hq₂).1, hq₂b⟩⟩
      have h3_only_b₀ : ∀ b : Fin 3, b ≠ b₀ → M f₃ ∩ Gt b = ∅ := by
        intro b hb
        rw [Finset.eq_empty_iff_forall_notMem]
        intro q hq
        exact hsub2 b₀ b hb.symm ⟨h2b, ⟨q, hq⟩⟩
      obtain ⟨q₃, hq₃⟩ := h3T
      obtain ⟨b₃, _, hq₃b⟩ := Finset.mem_biUnion.1 (Finset.mem_inter.1 hq₃).2
      have hb3_eq : b₃ = b₀ := by
        by_contra hne
        have : q₃ ∈ M f₃ ∩ Gt b₃ := Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hq₃).1, hq₃b⟩
        simp [h3_only_b₀ b₃ hne] at this
      rw [hb3_eq] at hq₃b
      have h3b : (M f₃ ∩ Gt b₀).Nonempty := ⟨q₃, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hq₃).1, hq₃b⟩⟩
      have h2_only_b₀ : ∀ b : Fin 3, b ≠ b₀ → M f₂ ∩ Gt b = ∅ := by
        intro b hb
        rw [Finset.eq_empty_iff_forall_notMem]
        intro q hq
        exact hsub2 b b₀ hb ⟨⟨q, hq⟩, h3b⟩
      let Target : Finset α := (Gs a₀).erase x ∪ Gt b₀
      have hTarget_card : Target.card = 2 * m - 1 := by
        have hd : Disjoint ((Gs a₀).erase x) (Gt b₀) :=
          (hST_disj a₀ b₀).mono (Finset.erase_subset x (Gs a₀)) Subset.rfl
        rw [Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem hx_in, hGs_card a₀, hGt_card b₀]
        omega
      have h2_sub_T : M f₂ ⊆ Target := by
        intro q hq
        rcases Finset.mem_union.1 (hM_sub f₂ hq) with hS | hT
        · obtain ⟨a, _, hqa⟩ := Finset.mem_biUnion.1 hS
          by_cases ha : a = a₀
          · subst ha
            exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨fun h => hx_not2 (h ▸ hq), hqa⟩)
          · have he := hsub1 f₃ f₂ (Or.inr ⟨rfl, rfl⟩) ⟨q₃, hq₃⟩ a ha
            have : q ∈ M f₂ ∩ Gs a := Finset.mem_inter.2 ⟨hq, hqa⟩
            simp [he] at this
        · obtain ⟨b, _, hqb⟩ := Finset.mem_biUnion.1 hT
          by_cases hb : b = b₀
          · subst hb; exact Finset.mem_union_right _ hqb
          · have : q ∈ M f₂ ∩ Gt b := Finset.mem_inter.2 ⟨hq, hqb⟩
            simp [h2_only_b₀ b hb] at this
      have h3_sub_T : M f₃ ⊆ Target := by
        intro q hq
        rcases Finset.mem_union.1 (hM_sub f₃ hq) with hS | hT
        · obtain ⟨a, _, hqa⟩ := Finset.mem_biUnion.1 hS
          by_cases ha : a = a₀
          · subst ha
            exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨fun h => hx_not3 (h ▸ hq), hqa⟩)
          · have he := hsub1 f₂ f₃ (Or.inl ⟨rfl, rfl⟩) ⟨q₂, hq₂⟩ a ha
            have : q ∈ M f₃ ∩ Gs a := Finset.mem_inter.2 ⟨hq, hqa⟩
            simp [he] at this
        · obtain ⟨b, _, hqb⟩ := Finset.mem_biUnion.1 hT
          by_cases hb : b = b₀
          · subst hb; exact Finset.mem_union_right _ hqb
          · have : q ∈ M f₃ ∩ Gt b := Finset.mem_inter.2 ⟨hq, hqb⟩
            simp [h3_only_b₀ b hb] at this
      have h2_eq : M f₂ = Target := Finset.eq_of_subset_of_card_le h2_sub_T (by rw [hTarget_card, hM_card f₂])
      have h3_eq : M f₃ = Target := Finset.eq_of_subset_of_card_le h3_sub_T (by rw [hTarget_card, hM_card f₃])
      obtain ⟨y, hy⟩ := Finset.card_pos.1 (by rw [hGt_card b₀]; omega : 0 < (Gt b₀).card)
      have hy2 : y ∈ M f₂ := h2_eq.symm ▸ Finset.mem_union_right _ hy
      have hy3 : y ∈ M f₃ := h3_eq.symm ▸ Finset.mem_union_right _ hy
      have h0_sub : M f₀ ⊆ Gs a₀ := by
        intro q hq
        rcases Finset.mem_union.1 (hM_sub f₀ hq) with hS | hT
        · obtain ⟨a, _, hqa⟩ := Finset.mem_biUnion.1 hS
          by_cases ha : a = a₀
          · exact ha ▸ hqa
          · obtain ⟨b₁, _, hb₁ne, _⟩ := other_two_fin3 b₀
            obtain ⟨y', hy'⟩ := Finset.card_pos.1 (by rw [hGt_card b₁]; omega : 0 < (Gt b₁).card)
            obtain ⟨f, h1, h2, h3, _⟩ := h4_hit a₀ a b₀ b₁ x q y y' (Ne.symm ha) hb₁ne.symm hx_in hqa hy hy'
            have hall := fin4_all_three_imp_fourth_not h01 h02 h03 h12 h13 h23
              (P := fun k => x ∈ M k ∨ q ∈ M k ∨ y ∈ M k)
              (Or.inr (Or.inl hq)) (Or.inl hx1) (Or.inr (Or.inr hy2)) (Or.inr (Or.inr hy3)) f
            rcases hall with h | h | h
            · exact absurd h h1
            · exact absurd h h2
            · exact absurd h h3
        · obtain ⟨b, _, hqb⟩ := Finset.mem_biUnion.1 hT
          by_cases hb : b = b₀
          · rw [hb] at hqb
            have hq_U : q ∈ S_all ∪ T_all := Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b₀, mem_univ b₀, hqb⟩)
            have hnot0 : q ∉ M f₀ :=
              card_mult_le_two_not_mem (hmult q hq_U) h23 h02 h03
                (h2_eq.symm ▸ Finset.mem_union_right _ hqb)
                (h3_eq.symm ▸ Finset.mem_union_right _ hqb)
            exact absurd hq hnot0
          · obtain ⟨a₁, _, ha₁ne, _⟩ := other_two_fin3 a₀
            obtain ⟨p', hp'⟩ := Finset.card_pos.1 (by rw [hGs_card a₁]; omega : 0 < (Gs a₁).card)
            obtain ⟨f, h1, _, h3, h4⟩ := h4_hit a₀ a₁ b₀ b x p' y q ha₁ne.symm (Ne.symm hb) hx_in hp' hy hqb
            have hall := fin4_all_three_imp_fourth_not h01 h02 h03 h12 h13 h23
              (P := fun k => x ∈ M k ∨ y ∈ M k ∨ q ∈ M k)
              (Or.inr (Or.inr hq)) (Or.inl hx1) (Or.inr (Or.inl hy2)) (Or.inr (Or.inl hy3)) f
            rcases hall with h | h | h
            · exact absurd h h1
            · exact absurd h h3
            · exact absurd h h4
      have hle := Finset.card_le_card h0_sub
      rw [hM_card f₀, hGs_card a₀] at hle
      omega
    · -- f₂ hits T_all, f₃ misses T_all: forces M f₃ ⊆ Gs a₀, contradiction!
      exfalso
      have h3_empty : M f₃ ∩ T_all = ∅ := Finset.not_nonempty_iff_eq_empty.1 h3T
      have h3_sub : M f₃ ⊆ Gs a₀ := by
        intro q hq
        obtain ⟨a, _, hqa⟩ := Finset.mem_biUnion.1 (hsub_of_empty f₃ h3_empty hq)
        by_cases ha : a = a₀
        · exact ha ▸ hqa
        · have he := hsub1 f₂ f₃ (Or.inl ⟨rfl, rfl⟩) h2T a ha
          have : q ∈ M f₃ ∩ Gs a := Finset.mem_inter.2 ⟨hq, hqa⟩
          simp [he] at this
      have hle := Finset.card_le_card h3_sub
      rw [hM_card f₃, hGs_card a₀] at hle
      omega
  · by_cases h3T : (M f₃ ∩ T_all).Nonempty
    · -- f₃ hits T_all, f₂ misses T_all: forces M f₂ ⊆ Gs a₀, contradiction!
      exfalso
      have h2_empty : M f₂ ∩ T_all = ∅ := Finset.not_nonempty_iff_eq_empty.1 h2T
      have h2_sub : M f₂ ⊆ Gs a₀ := by
        intro q hq
        obtain ⟨a, _, hqa⟩ := Finset.mem_biUnion.1 (hsub_of_empty f₂ h2_empty hq)
        by_cases ha : a = a₀
        · exact ha ▸ hqa
        · have he := hsub1 f₃ f₂ (Or.inr ⟨rfl, rfl⟩) h3T a ha
          have : q ∈ M f₂ ∩ Gs a := Finset.mem_inter.2 ⟨hq, hqa⟩
          simp [he] at this
      have hle := Finset.card_le_card h2_sub
      rw [hM_card f₂, hGs_card a₀] at hle
      omega
    · -- Neither hits T_all: both lie in S_all!
      exact ⟨hsub_of_empty f₂ (Finset.not_nonempty_iff_eq_empty.1 h2T),
             hsub_of_empty f₃ (Finset.not_nonempty_iff_eq_empty.1 h3T)⟩

/-! ## Step 4: Main Theorem `C(6m + 1, 4m + 1, 4) ≥ 11` for all `m ≥ 3` -/

set_option maxHeartbeats 800000 in
theorem no_covering_10_t4_exact {α : Type*} [DecidableEq α] {m : ℕ} (hm : 3 ≤ m)
    {V : Finset α} (hV : V.card = 6 * m + 1)
    (B : Fin 10 → Finset α) (hcov : IsCovering V (4 * m + 1) 4 univ B) : False := by
  classical
  have hdeg6 := point_deg_ge_6_t4 (by omega) hV hcov
  obtain ⟨p₀, hp₀V, hp₀_deg⟩ := exists_deg_6_t4 (by omega) hV (by simp) hcov
  let V' : Finset α := V.erase p₀
  have hV' : V'.card = 6 * m := by rw [Finset.card_erase_of_mem hp₀V, hV]; omega
  let Flink : Finset (Fin 10) := univ.filter fun j => p₀ ∈ B j
  let Ffree : Finset (Fin 10) := univ.filter fun j => p₀ ∉ B j
  have hFlink_c : Flink.card = 6 := hp₀_deg
  have hFfree_c : Ffree.card = 4 := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin 10))) (p := fun j => p₀ ∈ B j)
    change Flink.card + Ffree.card = 10 at this; omega
  let eL : Fin 6 ≃ Flink := reindexFinset hFlink_c
  let eF : Fin 4 ≃ Ffree := reindexFinset hFfree_c
  let L : Fin 6 → Finset α := fun j => (B (eL j).1).erase p₀
  let F : Fin 4 → Finset α := fun f => B (eF f).1
  have hlcov_raw := link_covering hcov hp₀V
  have hLcov : IsCovering V' (4 * m) 3 univ L := by
    refine ⟨fun j _ => by simpa [L] using hlcov_raw.1 (eL j).1 (eL j).2, fun S hSV hSc => ?_⟩
    obtain ⟨j, hjF, hjS⟩ := hlcov_raw.2 S hSV hSc
    exact ⟨eL.symm ⟨j, hjF⟩, mem_univ _, by simpa [L] using hjS⟩
  have hLdeg : ∀ q ∈ V', 4 ≤ (univ.filter fun j : Fin 6 => q ∈ L j).card := by
    intro q hq
    have hl := link_covering hLcov hq
    have hVp : (V'.erase q).card = 6 * m - 1 := by rw [Finset.card_erase_of_mem hq, hV']
    exact lb_t4_step2 (by omega) hVp (by simpa using hl)
  obtain ⟨_, t, u, _, G, _, ht_inj, hu_inj, _, _, htu_ne, _, hG_prop, _, hG_disj, _, hunion,
    _, hG0, hG1, hG2, hG3, hG4, hG5⟩ :=
    unique_link_structure (r := 6) (m := m) (by decide) (by omega) V' (by simpa using hV') L
      (by simpa using hLcov) (by simpa using hLdeg)
  have hunionG : univ.biUnion G = V' := by simpa using hunion
  let Gt : Fin 3 → Finset α := ![G 0, G 1, G 2]
  let Gu : Fin 3 → Finset α := ![G 3, G 4, G 5]
  let T_all : Finset α := univ.biUnion Gt
  let U_all : Finset α := univ.biUnion Gu
  have hTU_eq : T_all ∪ U_all = V' := by
    rw [← hunionG]; ext q
    simp only [T_all, U_all, Gt, Gu, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨a, ha⟩ | ⟨b, hb⟩)
      · fin_cases a
        · exact ⟨0, ha⟩
        · exact ⟨1, ha⟩
        · exact ⟨2, ha⟩
      · fin_cases b
        · exact ⟨3, hb⟩
        · exact ⟨4, hb⟩
        · exact ⟨5, hb⟩
    · rintro ⟨g, hg⟩
      fin_cases g
      · exact Or.inl ⟨0, hg⟩
      · exact Or.inl ⟨1, hg⟩
      · exact Or.inl ⟨2, hg⟩
      · exact Or.inr ⟨0, hg⟩
      · exact Or.inr ⟨1, hg⟩
      · exact Or.inr ⟨2, hg⟩
  have hGt_card : ∀ a, (Gt a).card = m := by intro a; fin_cases a <;> exact (hG_prop _).2
  have hGu_card : ∀ b, (Gu b).card = m := by intro b; fin_cases b <;> exact (hG_prop _).2
  have hGt_disj : ∀ a₁ a₂, a₁ ≠ a₂ → Disjoint (Gt a₁) (Gt a₂) := by
    intro a₁ a₂ hne; fin_cases a₁ <;> fin_cases a₂ <;> first | exact absurd rfl hne | exact hG_disj _ _ (by decide)
  have hGu_disj : ∀ b₁ b₂, b₁ ≠ b₂ → Disjoint (Gu b₁) (Gu b₂) := by
    intro b₁ b₂ hne; fin_cases b₁ <;> fin_cases b₂ <;> first | exact absurd rfl hne | exact hG_disj _ _ (by decide)
  have hTU_disj : ∀ a b, Disjoint (Gt a) (Gu b) := by
    intro a b; fin_cases a <;> fin_cases b <;> exact hG_disj _ _ (by decide)
  let M : Fin 4 → Finset α := fun f => V' \ F f
  have hM_sub_TU : ∀ f, M f ⊆ T_all ∪ U_all := fun f => by rw [hTU_eq]; exact Finset.sdiff_subset
  have hM_sub_UT : ∀ f, M f ⊆ U_all ∪ T_all := fun f => by rw [Finset.union_comm, hTU_eq]; exact Finset.sdiff_subset
  have hM_card : ∀ f, (M f).card = 2 * m - 1 := by
    intro f
    have hFp : p₀ ∉ F f := (Finset.mem_filter.1 (eF f).2).2
    have hFsub : F f ⊆ V' := fun q hq =>
      Finset.mem_erase.2 ⟨fun h => hFp (h ▸ hq), (hcov.1 (eF f).1 (mem_univ _)).1 hq⟩
    have hFcard : (F f).card = 4 * m + 1 := (hcov.1 (eF f).1 (mem_univ _)).2
    rw [Finset.card_sdiff_of_subset hFsub, hV', hFcard]; omega
  -- Every q ∈ V' has link degree 4 and total degree ≥ 6, hence misses ≤ 2 free blocks
  have hmult_V' : ∀ q ∈ V', (univ.filter fun f : Fin 4 => q ∈ M f).card ≤ 2 := by
    intro q hq
    have hqV : q ∈ V := (Finset.mem_erase.1 hq).2
    have hqp : q ≠ p₀ := (Finset.mem_erase.1 hq).1
    have h6 := hdeg6 q hqV
    have hF_add : (univ.filter fun f : Fin 4 => q ∈ F f).card +
        (univ.filter fun f : Fin 4 => q ∈ M f).card = 4 := by
      have hEq : (univ.filter fun f : Fin 4 => q ∈ M f) = (univ.filter fun f : Fin 4 => q ∉ F f) := by
        ext f; simp [M, hq]
      rw [hEq]
      exact Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin 4))) (p := fun f => q ∈ F f)
    have hL_eq4 : (univ.filter fun j : Fin 6 => q ∈ L j).card = 4 := by
      have pair_c : ∀ x y : Fin 6, x ≠ y → ((univ.erase x).erase y).card = 4 := by
        intro x y hne
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne.symm, mem_univ _⟩),
            Finset.card_erase_of_mem (mem_univ _)]; simp
      obtain ⟨g, _, hqg⟩ := Finset.mem_biUnion.1 (hunionG.symm ▸ hq)
      fin_cases g
      · have hEq : (univ.filter fun j : Fin 6 => q ∈ L j) = (univ.erase (t 0)).erase (t 1) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; have := hG0 q hqg j; tauto
        rw [hEq]; exact pair_c _ _ (fun h => by have := ht_inj h; omega)
      · have hEq : (univ.filter fun j : Fin 6 => q ∈ L j) = (univ.erase (t 0)).erase (t 2) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; have := hG1 q hqg j; tauto
        rw [hEq]; exact pair_c _ _ (fun h => by have := ht_inj h; omega)
      · have hEq : (univ.filter fun j : Fin 6 => q ∈ L j) = (univ.erase (t 1)).erase (t 2) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; have := hG2 q hqg j; tauto
        rw [hEq]; exact pair_c _ _ (fun h => by have := ht_inj h; omega)
      · have hEq : (univ.filter fun j : Fin 6 => q ∈ L j) = (univ.erase (u 0)).erase (u 1) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; have := hG3 q hqg j; tauto
        rw [hEq]; exact pair_c _ _ (fun h => by have := hu_inj h; omega)
      · have hEq : (univ.filter fun j : Fin 6 => q ∈ L j) = (univ.erase (u 0)).erase (u 2) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; have := hG4 q hqg j; tauto
        rw [hEq]; exact pair_c _ _ (fun h => by have := hu_inj h; omega)
      · have hEq : (univ.filter fun j : Fin 6 => q ∈ L j) = (univ.erase (u 1)).erase (u 2) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; have := hG5 q hqg j; tauto
        rw [hEq]; exact pair_c _ _ (fun h => by have := hu_inj h; omega)
    have hsplit : (univ.filter fun j : Fin 10 => q ∈ B j).card =
        (univ.filter fun j : Fin 6 => q ∈ L j).card +
        (univ.filter fun f : Fin 4 => q ∈ F f).card := by
      have hU : univ.filter (fun j : Fin 10 => q ∈ B j) =
          (Flink.filter fun j => q ∈ B j) ∪ (Ffree.filter fun j => q ∈ B j) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, Flink, Ffree]; tauto
      rw [hU, Finset.card_union_of_disjoint]
      · congr 1
        · refine Finset.card_bij (fun j hj => eL.symm ⟨j, (Finset.mem_filter.1 hj).1⟩) ?_ ?_ ?_
          · intro j hj; simp [L, hqp, (Finset.mem_filter.1 hj).2]
          · intro _ _ _ _ h; simpa using congrArg (fun x => (eL x).1) h
          · intro i hi; exact ⟨(eL i).1, Finset.mem_filter.2 ⟨(eL i).2, (Finset.mem_erase.1 (Finset.mem_filter.1 hi).2).2⟩, by simp⟩
        · refine Finset.card_bij (fun j hj => eF.symm ⟨j, (Finset.mem_filter.1 hj).1⟩) ?_ ?_ ?_
          · intro j hj; simp [F, (Finset.mem_filter.1 hj).2]
          · intro _ _ _ _ h; simpa using congrArg (fun x => (eF x).1) h
          · intro f hf; exact ⟨(eF f).1, Finset.mem_filter.2 ⟨(eF f).2, (Finset.mem_filter.1 hf).2⟩, by simp⟩
      · rw [Finset.disjoint_left]; intro j h1 h2
        exact (Finset.mem_filter.1 (Finset.mem_filter.1 h2).1).2 (Finset.mem_filter.1 (Finset.mem_filter.1 h1).1).2
    omega
  -- Coverage of uncovered 4-tuples (two from T, two from U)
  have h4_hit_TU : ∀ (a₁ a₂ b₁ b₂ : Fin 3) (q₁ q₂ q₃ q₄ : α),
      a₁ ≠ a₂ → b₁ ≠ b₂ → q₁ ∈ Gt a₁ → q₂ ∈ Gt a₂ → q₃ ∈ Gu b₁ → q₄ ∈ Gu b₂ →
      ∃ f : Fin 4, q₁ ∉ M f ∧ q₂ ∉ M f ∧ q₃ ∉ M f ∧ q₄ ∉ M f := by
    intro a₁ a₂ b₁ b₂ q₁ q₂ q₃ q₄ ha hb hq1 hq2 hq3 hq4
    have hq1V : q₁ ∈ V' := by rw [← hTU_eq]; exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨a₁, mem_univ _, hq1⟩)
    have hq2V : q₂ ∈ V' := by rw [← hTU_eq]; exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨a₂, mem_univ _, hq2⟩)
    have hq3V : q₃ ∈ V' := by rw [← hTU_eq]; exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b₁, mem_univ _, hq3⟩)
    have hq4V : q₄ ∈ V' := by rw [← hTU_eq]; exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b₂, mem_univ _, hq4⟩)
    have h12 : q₁ ≠ q₂ := fun h => Finset.disjoint_left.1 (hGt_disj a₁ a₂ ha) hq1 (h ▸ hq2)
    have h34 : q₃ ≠ q₄ := fun h => Finset.disjoint_left.1 (hGu_disj b₁ b₂ hb) hq3 (h ▸ hq4)
    have h13 : q₁ ≠ q₃ := fun h => Finset.disjoint_left.1 (hTU_disj a₁ b₁) hq1 (h ▸ hq3)
    have h14 : q₁ ≠ q₄ := fun h => Finset.disjoint_left.1 (hTU_disj a₁ b₂) hq1 (h ▸ hq4)
    have h23 : q₂ ≠ q₃ := fun h => Finset.disjoint_left.1 (hTU_disj a₂ b₁) hq2 (h ▸ hq3)
    have h24 : q₂ ≠ q₄ := fun h => Finset.disjoint_left.1 (hTU_disj a₂ b₂) hq2 (h ▸ hq4)
    let S : Finset α := {q₁, q₂, q₃, q₄}
    have hSV : S ⊆ V := by
      intro x hx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact (Finset.mem_erase.1 (by assumption)).2
    have hSc : S.card = 4 := by simp [S, h12, h13, h14, h23, h24, h34]
    obtain ⟨j, _, hjS⟩ := hcov.2 S hSV hSc
    by_cases hjp : p₀ ∈ B j
    · exfalso
      let i : Fin 6 := eL.symm ⟨j, Finset.mem_filter.2 ⟨mem_univ _, hjp⟩⟩
      have hBi : ∀ q ∈ V', q ∈ B j → q ∈ L i := fun q hq hqB =>
        Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hq).1, by simpa [i] using hqB⟩
      have h1L := hBi q₁ hq1V (hjS (by simp [S]))
      have h2L := hBi q₂ hq2V (hjS (by simp [S]))
      have h3L := hBi q₃ hq3V (hjS (by simp [S]))
      have h4L := hBi q₄ hq4V (hjS (by simp [S]))
      have ht_no : i ≠ t 0 ∧ i ≠ t 1 ∧ i ≠ t 2 := by
        fin_cases a₁ <;> fin_cases a₂
        · exact absurd rfl ha
        · have r1 := (hG0 q₁ hq1 i).1 h1L; have r2 := (hG1 q₂ hq2 i).1 h2L; exact ⟨r1.1, r1.2, r2.2⟩
        · have r1 := (hG0 q₁ hq1 i).1 h1L; have r2 := (hG2 q₂ hq2 i).1 h2L; exact ⟨r1.1, r1.2, r2.2⟩
        · have r1 := (hG1 q₁ hq1 i).1 h1L; have r2 := (hG0 q₂ hq2 i).1 h2L; exact ⟨r1.1, r2.2, r1.2⟩
        · exact absurd rfl ha
        · have r1 := (hG1 q₁ hq1 i).1 h1L; have r2 := (hG2 q₂ hq2 i).1 h2L; exact ⟨r1.1, r2.1, r1.2⟩
        · have r1 := (hG2 q₁ hq1 i).1 h1L; have r2 := (hG0 q₂ hq2 i).1 h2L; exact ⟨r2.1, r1.1, r1.2⟩
        · have r1 := (hG2 q₁ hq1 i).1 h1L; have r2 := (hG1 q₂ hq2 i).1 h2L; exact ⟨r2.1, r1.1, r1.2⟩
        · exact absurd rfl ha
      have hu_no : i ≠ u 0 ∧ i ≠ u 1 ∧ i ≠ u 2 := by
        fin_cases b₁ <;> fin_cases b₂
        · exact absurd rfl hb
        · have r3 := (hG3 q₃ hq3 i).1 h3L; have r4 := (hG4 q₄ hq4 i).1 h4L; exact ⟨r3.1, r3.2, r4.2⟩
        · have r3 := (hG3 q₃ hq3 i).1 h3L; have r4 := (hG5 q₄ hq4 i).1 h4L; exact ⟨r3.1, r3.2, r4.2⟩
        · have r3 := (hG4 q₃ hq3 i).1 h3L; have r4 := (hG3 q₄ hq4 i).1 h4L; exact ⟨r3.1, r4.2, r3.2⟩
        · exact absurd rfl hb
        · have r3 := (hG4 q₃ hq3 i).1 h3L; have r4 := (hG5 q₄ hq4 i).1 h4L; exact ⟨r3.1, r4.1, r3.2⟩
        · have r3 := (hG5 q₃ hq3 i).1 h3L; have r4 := (hG3 q₄ hq4 i).1 h4L; exact ⟨r4.1, r3.1, r3.2⟩
        · have r3 := (hG5 q₃ hq3 i).1 h3L; have r4 := (hG4 q₄ hq4 i).1 h4L; exact ⟨r4.1, r3.1, r3.2⟩
        · exact absurd rfl hb
      have hcard6 : ({t 0, t 1, t 2, u 0, u 1, u 2} : Finset (Fin 6)).card = 6 := by
        simp [htu_ne,
          show t 0 ≠ t 1 from fun h => by have := ht_inj h; omega,
          show t 0 ≠ t 2 from fun h => by have := ht_inj h; omega,
          show t 1 ≠ t 2 from fun h => by have := ht_inj h; omega,
          show u 0 ≠ u 1 from fun h => by have := hu_inj h; omega,
          show u 0 ≠ u 2 from fun h => by have := hu_inj h; omega,
          show u 1 ≠ u 2 from fun h => by have := hu_inj h; omega]
      have hEqU : ({t 0, t 1, t 2, u 0, u 1, u 2} : Finset (Fin 6)) = univ :=
        Finset.eq_univ_of_card _ (by simpa using hcard6)
      have hi : i ∈ ({t 0, t 1, t 2, u 0, u 1, u 2} : Finset (Fin 6)) := by rw [hEqU]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with h | h | h | h | h | h
      · exact ht_no.1 h
      · exact ht_no.2.1 h
      · exact ht_no.2.2 h
      · exact hu_no.1 h
      · exact hu_no.2.1 h
      · exact hu_no.2.2 h
    · let f : Fin 4 := eF.symm ⟨j, Finset.mem_filter.2 ⟨mem_univ _, hjp⟩⟩
      have hF_eq : F f = B j := by simp [F, f]
      exact ⟨f,
        fun hm => (Finset.mem_sdiff.1 hm).2 (hF_eq.symm ▸ hjS (by simp [S])),
        fun hm => (Finset.mem_sdiff.1 hm).2 (hF_eq.symm ▸ hjS (by simp [S])),
        fun hm => (Finset.mem_sdiff.1 hm).2 (hF_eq.symm ▸ hjS (by simp [S])),
        fun hm => (Finset.mem_sdiff.1 hm).2 (hF_eq.symm ▸ hjS (by simp [S]))⟩
  have h4_hit_UT : ∀ (b₁ b₂ a₁ a₂ : Fin 3) (q₁ q₂ q₃ q₄ : α),
      b₁ ≠ b₂ → a₁ ≠ a₂ → q₁ ∈ Gu b₁ → q₂ ∈ Gu b₂ → q₃ ∈ Gt a₁ → q₄ ∈ Gt a₂ →
      ∃ f : Fin 4, q₁ ∉ M f ∧ q₂ ∉ M f ∧ q₃ ∉ M f ∧ q₄ ∉ M f := by
    intro b₁ b₂ a₁ a₂ q₁ q₂ q₃ q₄ hb ha hq1 hq2 hq3 hq4
    obtain ⟨f, h3, h4, h1, h2⟩ := h4_hit_TU a₁ a₂ b₁ b₂ q₃ q₄ q₁ q₂ ha hb hq3 hq4 hq1 hq2
    exact ⟨f, h1, h2, h3, h4⟩
  -- Step A: Double counting finds a double-hit point x ∈ M f₀ ∩ M f₁
  have hsum_mult : ∑ q ∈ V', (univ.filter fun f : Fin 4 => q ∈ M f).card = 8 * m - 4 := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ f : Fin 4, ∑ q ∈ V', (if q ∈ M f then (1 : ℕ) else 0) = 2 * m - 1 := by
      intro f
      rw [← Finset.card_filter]
      have hEq : V'.filter (fun q => q ∈ M f) = M f := by
        ext q; simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_sdiff.1 h).1, h⟩⟩
      rw [hEq, hM_card f]
    rw [Finset.sum_congr rfl fun f _ => hinner f, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]; omega
  have hex_dbl : ∃ x ∈ V', 2 ≤ (univ.filter fun f : Fin 4 => x ∈ M f).card := by
    by_contra hno; push Not at hno
    have hle : ∑ q ∈ V', (univ.filter fun f : Fin 4 => q ∈ M f).card ≤ V'.card := by
      calc ∑ q ∈ V', (univ.filter fun f : Fin 4 => q ∈ M f).card
          ≤ ∑ _q ∈ V', 1 := Finset.sum_le_sum fun q hq => by have := hno q hq; omega
        _ = V'.card := by simp
    omega
  obtain ⟨x, hxV', hx_ge2⟩ := hex_dbl
  obtain ⟨f₀, hf₀, f₁, hf₁, h01⟩ := Finset.one_lt_card.1 (by omega : 1 < (univ.filter fun f : Fin 4 => x ∈ M f).card)
  have hx0 : x ∈ M f₀ := (Finset.mem_filter.1 hf₀).2
  have hx1 : x ∈ M f₁ := (Finset.mem_filter.1 hf₁).2
  obtain ⟨f₂, f₃, h20, h21, h30, h31, h23⟩ := other_two_fin4 h01
  -- Step B: Isolate all four M f into the side containing x, then double-count contradiction!
  have finish_side : ∀ (Side : Finset α), Side.card = 3 * m → (∀ f : Fin 4, M f ⊆ Side) → False := by
    intro Side hSide_card hAll
    have hsum_Side : ∑ f : Fin 4, (M f).card = ∑ q ∈ Side, (univ.filter fun f : Fin 4 => q ∈ M f).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.card_filter]
      have hEq : Side.filter (fun q => q ∈ M f) = M f := by
        ext q; simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hAll f h, h⟩⟩
      rw [hEq]
    have hLHS : ∑ f : Fin 4, (M f).card = 8 * m - 4 := by
      rw [Finset.sum_congr rfl fun f _ => hM_card f, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]; omega
    have hRHS : ∑ q ∈ Side, (univ.filter fun f : Fin 4 => q ∈ M f).card ≤ 6 * m := by
      calc ∑ q ∈ Side, (univ.filter fun f : Fin 4 => q ∈ M f).card
          ≤ ∑ _q ∈ Side, 2 := Finset.sum_le_sum fun q _ => by
            by_cases hqV : q ∈ V'
            · exact hmult_V' q hqV
            · have hz : (univ.filter fun f : Fin 4 => q ∈ M f) = ∅ := by
                ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
                exact fun hm => hqV (Finset.mem_sdiff.1 hm).1
              simp [hz]
        _ = 6 * m := by rw [Finset.sum_const, smul_eq_mul, hSide_card]; ring
    omega
  have hT_card : T_all.card = 3 * m := by
    rw [Finset.card_biUnion (fun a₁ _ a₂ _ hne => hGt_disj a₁ a₂ hne),
        Finset.sum_congr rfl fun a _ => hGt_card a, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
  have hU_card : U_all.card = 3 * m := by
    rw [Finset.card_biUnion (fun b₁ _ b₂ _ hne => hGu_disj b₁ b₂ hne),
        Finset.sum_congr rfl fun b _ => hGu_card b, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
  have hall_from_pair : ∀ (Gs Gt : Fin 3 → Finset α)
      (hGs_c : ∀ a, (Gs a).card = m) (hGt_c : ∀ b, (Gt b).card = m)
      (hGs_d : ∀ a₁ a₂, a₁ ≠ a₂ → Disjoint (Gs a₁) (Gs a₂))
      (hGt_d : ∀ b₁ b₂, b₁ ≠ b₂ → Disjoint (Gt b₁) (Gt b₂))
      (hST_d : ∀ a b, Disjoint (Gs a) (Gt b))
      (hsub : ∀ f, M f ⊆ (univ.biUnion Gs) ∪ (univ.biUnion Gt))
      (hmult' : ∀ q ∈ (univ.biUnion Gs) ∪ (univ.biUnion Gt), (univ.filter fun f : Fin 4 => q ∈ M f).card ≤ 2)
      (hhit : ∀ (a₁ a₂ b₁ b₂ : Fin 3) (q₁ q₂ q₃ q₄ : α),
        a₁ ≠ a₂ → b₁ ≠ b₂ → q₁ ∈ Gs a₁ → q₂ ∈ Gs a₂ → q₃ ∈ Gt b₁ → q₄ ∈ Gt b₂ →
        ∃ f : Fin 4, q₁ ∉ M f ∧ q₂ ∉ M f ∧ q₃ ∉ M f ∧ q₄ ∉ M f)
      (a₀ : Fin 3), x ∈ Gs a₀ → False := by
    intro Gs Gt hGs_c hGt_c hGs_d hGt_d hST_d hsub hmult' hhit a₀ hxa
    have ⟨h2S, h3S⟩ := double_hit_side_isolation (by omega) Gs Gt hGs_c hGt_c hGs_d hGt_d hST_d
      M hsub hM_card hmult' hhit h01 h20.symm h30.symm h21.symm h31.symm h23 hxa hx0 hx1
    have hS_card : (univ.biUnion Gs).card = 3 * m := by
      rw [Finset.card_biUnion (fun a₁ _ a₂ _ hne => hGs_d a₁ a₂ hne),
          Finset.sum_congr rfl fun a _ => hGs_c a, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
    have hI_pos : 0 < (M f₂ ∩ M f₃).card := by
      have hu := Finset.card_union_add_card_inter (M f₂) (M f₃)
      have hle : (M f₂ ∪ M f₃).card ≤ 3 * m :=
        (Finset.card_le_card (Finset.union_subset h2S h3S)).trans (by rw [hS_card])
      rw [hM_card f₂, hM_card f₃] at hu; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.1 hI_pos
    have hy2 : y ∈ M f₂ := (Finset.mem_inter.1 hy).1
    have hy3 : y ∈ M f₃ := (Finset.mem_inter.1 hy).2
    obtain ⟨ay, _, hya⟩ := Finset.mem_biUnion.1 (h2S hy2)
    have ⟨h0S, h1S⟩ := double_hit_side_isolation (by omega) Gs Gt hGs_c hGt_c hGs_d hGt_d hST_d
      M hsub hM_card hmult' hhit h23 h20 h21 h30 h31 h01 hya hy2 hy3
    exact finish_side (univ.biUnion Gs) hS_card
      (fin4_all_three_imp_fourth_not h01 h20.symm h30.symm h21.symm h31.symm h23
        (P := fun f => M f ⊆ univ.biUnion Gs) h0S h1S h2S h3S)
  rcases Finset.mem_union.1 (hTU_eq.symm ▸ hxV') with hxT | hxU
  · obtain ⟨a₀, _, hxa⟩ := Finset.mem_biUnion.1 hxT
    exact hall_from_pair Gt Gu hGt_card hGu_card hGt_disj hGu_disj hTU_disj hM_sub_TU
      (by rwa [hTU_eq]) h4_hit_TU a₀ hxa
  · obtain ⟨b₀, _, hxb⟩ := Finset.mem_biUnion.1 hxU
    exact hall_from_pair Gu Gt hGu_card hGt_card hGu_disj hGt_disj
      (fun b a => (hTU_disj a b).symm) hM_sub_UT
      (by rwa [Finset.union_comm, hTU_eq]) h4_hit_UT b₀ hxb

/-- **Family I Theorem**: For every `m ≥ 3`, `C(6m + 1, 4m + 1, 4) ≥ 11` (beating the
Schönheim bound `9` by `+2`). Sharp at `m = 2` (`C(13, 9, 4) = 10`). -/
theorem covering_lb_11_t4 {α ι : Type*} [DecidableEq α] {m : ℕ} (hm : 3 ≤ m)
    {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 6 * m + 1) (hcov : IsCovering V (4 * m + 1) 4 F B) : 11 ≤ F.card := by
  by_contra hlt
  obtain ⟨B', hcov'⟩ := pad_covering hcov (by decide) (by omega) (by omega : F.card ≤ 10)
  exact no_covering_10_t4_exact hm hV B' hcov'

theorem C19_13_4_ge_11 {α ι : Type*} [DecidableEq α] {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 19) (hcov : IsCovering V 13 4 F B) : 11 ≤ F.card :=
  covering_lb_11_t4 (m := 3) (by decide) hV hcov

theorem C25_17_4_ge_11 {α ι : Type*} [DecidableEq α] {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 25) (hcov : IsCovering V 17 4 F B) : 11 ≤ F.card :=
  covering_lb_11_t4 (m := 4) (by decide) hV hcov

theorem C31_21_4_ge_11 {α ι : Type*} [DecidableEq α] {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 31) (hcov : IsCovering V 21 4 F B) : 11 ≤ F.card :=
  covering_lb_11_t4 (m := 5) (by decide) hV hcov

theorem C37_25_4_ge_11 {α ι : Type*} [DecidableEq α] {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 37) (hcov : IsCovering V 25 4 F B) : 11 ≤ F.card :=
  covering_lb_11_t4 (m := 6) (by decide) hV hcov

end CoveringDesign.Families
