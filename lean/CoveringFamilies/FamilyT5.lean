import CoveringFamilies.LinkClassification

/-!
# Family II: Sharp Infinite Lower Bound `C(8m + 1, 6m + 1, 5) ≥ 11` for all `m ≥ 2`

Pure Lean 4 kernel-verified proof beating the Schönheim bound `10` by `+1`:
* `covering_lb_11_t5`: `∀ m ≥ 2, C(8m + 1, 6m + 1, 5) ≥ 11`
* `C17_13_5_ge_11` (`m = 2`)
* `C25_19_5_ge_11` (`m = 3`)
* `C33_25_5_ge_11` (`m = 4`, generalizes `ljcr-c-33-25-5` in `C33_25_5_Lower.lean`)
* `C41_31_5_ge_11` (`m = 5`)

Sharp at `m = 1` (`C(9, 7, 5) ≤ 9 ≤ 10`, see `CoveringFamilies.Sharpness`).

Zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, strictly standard Lean axioms.
-/

namespace CoveringDesign.Families

open Finset CoveringDesign

/-! ## Step 1: Schönheim chain for `(8m + 1, 6m + 1, 5)` -/

theorem lb_t5_step1 {α ι : Type*} [DecidableEq α] {m : ℕ} (hm : 1 ≤ m)
    {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 8 * m - 3) (hcov : IsCovering V (6 * m - 3) 1 F B) : 2 ≤ F.card := by
  have h := covering_t1 hcov
  by_contra hlt
  have hle : F.card ≤ 1 := by omega
  have hmul := Nat.mul_le_mul_right (6 * m - 3) hle
  omega

theorem lb_t5_step2 {α ι : Type*} [DecidableEq α] [DecidableEq ι] {m : ℕ} (hm : 1 ≤ m)
    {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 8 * m - 2) (hcov : IsCovering V (6 * m - 2) 2 F B) : 3 ≤ F.card := by
  have hdeg : ∀ p ∈ V, 2 ≤ (F.filter fun j => p ∈ B j).card := by
    intro p hp
    have hl := link_covering hcov hp
    have hVp : (V.erase p).card = 8 * m - 3 := by rw [Finset.card_erase_of_mem hp, hV]; omega
    exact lb_t5_step1 hm hVp (by simpa [show 6 * m - 2 - 1 = 6 * m - 3 by omega] using hl)
  have h := schonheim_step hcov hdeg
  by_contra hlt
  have hle : F.card ≤ 2 := by omega
  have hmul := Nat.mul_le_mul_right (6 * m - 2) hle
  omega

theorem lb_t5_step3 {α ι : Type*} [DecidableEq α] [DecidableEq ι] {m : ℕ} (hm : 1 ≤ m)
    {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 8 * m - 1) (hcov : IsCovering V (6 * m - 1) 3 F B) : 5 ≤ F.card := by
  have hdeg : ∀ p ∈ V, 3 ≤ (F.filter fun j => p ∈ B j).card := by
    intro p hp
    have hl := link_covering hcov hp
    have hVp : (V.erase p).card = 8 * m - 2 := by rw [Finset.card_erase_of_mem hp, hV]; omega
    exact lb_t5_step2 hm hVp (by simpa [show 6 * m - 1 - 1 = 6 * m - 2 by omega] using hl)
  have h := schonheim_step hcov hdeg
  by_contra hlt
  have hle : F.card ≤ 4 := by omega
  have hmul := Nat.mul_le_mul_right (6 * m - 1) hle
  omega

theorem lb_t5_step4 {α ι : Type*} [DecidableEq α] [DecidableEq ι] {m : ℕ} (hm : 1 ≤ m)
    {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 8 * m) (hcov : IsCovering V (6 * m) 4 F B) : 7 ≤ F.card := by
  have hdeg : ∀ p ∈ V, 5 ≤ (F.filter fun j => p ∈ B j).card := by
    intro p hp
    have hl := link_covering hcov hp
    have hVp : (V.erase p).card = 8 * m - 1 := by rw [Finset.card_erase_of_mem hp, hV]
    exact lb_t5_step3 hm hVp (by simpa using hl)
  have h := schonheim_step hcov hdeg
  by_contra hlt
  have hle : F.card ≤ 6 := by omega
  have hmul := Nat.mul_le_mul_right (6 * m) hle
  omega

theorem point_deg_ge_7_t5 {α ι : Type*} [DecidableEq α] [DecidableEq ι] {m : ℕ} (hm : 1 ≤ m)
    {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 8 * m + 1) (hcov : IsCovering V (6 * m + 1) 5 F B) :
    ∀ p ∈ V, 7 ≤ (F.filter fun j => p ∈ B j).card := by
  intro p hp
  have hl := link_covering hcov hp
  have hVp : (V.erase p).card = 8 * m := by rw [Finset.card_erase_of_mem hp, hV]; omega
  exact lb_t5_step4 hm hVp (by simpa using hl)

theorem exists_deg_7_t5 {α ι : Type*} [DecidableEq α] [DecidableEq ι] {m : ℕ} (hm : 1 ≤ m)
    {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 8 * m + 1) (hF : F.card = 10) (hcov : IsCovering V (6 * m + 1) 5 F B) :
    ∃ p ∈ V, (F.filter fun j => p ∈ B j).card = 7 := by
  refine exists_exact_deg hcov (point_deg_ge_7_t5 hm hV hcov) ?_
  rw [hF, hV]; omega

/-! ## Step 2: Small `Fin 3` / `Fin 6` helpers -/

private lemma third_fin3 (a b : Fin 3) (hab : a ≠ b) :
    ∃ c : Fin 3, c ≠ a ∧ c ≠ b ∧ ∀ x : Fin 3, x = a ∨ x = b ∨ x = c := by
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · exact ⟨2, by decide, by decide, fun x => by fin_cases x <;> decide⟩
  · exact ⟨1, by decide, by decide, fun x => by fin_cases x <;> decide⟩
  · exact ⟨2, by decide, by decide, fun x => by fin_cases x <;> decide⟩
  · exact absurd rfl hab
  · exact ⟨0, by decide, by decide, fun x => by fin_cases x <;> decide⟩
  · exact ⟨1, by decide, by decide, fun x => by fin_cases x <;> decide⟩
  · exact ⟨0, by decide, by decide, fun x => by fin_cases x <;> decide⟩
  · exact absurd rfl hab

private lemma fin3_no_fourth (a b c d : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c) : False := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

private lemma fin3_all_mem {P : Fin 3 → Prop} (a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : P a) (hb : P b) (hc : P c) :
    ∀ x : Fin 3, P x := by
  intro x
  by_contra hnx
  exact fin3_no_fourth a b c x hab hac hbc (fun h => hnx (h ▸ ha)) (fun h => hnx (h ▸ hb)) (fun h => hnx (h ▸ hc))

private lemma fin3_sum_perm (g : Fin 3 → ℕ) (a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    g a + g b + g c = g 0 + g 1 + g 2 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all <;> omega

private lemma partner_class (g : Fin 6) : ∃ g' : Fin 6, g' ≠ g ∧ (g'.val < 3 ↔ g.val < 3) := by
  fin_cases g
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨4, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩

/-! ## Step 3: Main Theorem `C(8m + 1, 6m + 1, 5) ≥ 11` for all `m ≥ 2` -/

set_option maxHeartbeats 800000 in
theorem no_covering_10_t5_exact {α : Type*} [DecidableEq α] {m : ℕ} (hm : 2 ≤ m)
    {V : Finset α} (hV : V.card = 8 * m + 1)
    (B : Fin 10 → Finset α) (hcov : IsCovering V (6 * m + 1) 5 univ B) : False := by
  classical
  have hdeg7 := point_deg_ge_7_t5 (by omega) hV hcov
  obtain ⟨p₀, hp₀V, hp₀_deg⟩ := exists_deg_7_t5 (by omega) hV (by simp) hcov
  let V' : Finset α := V.erase p₀
  have hV' : V'.card = 8 * m := by rw [Finset.card_erase_of_mem hp₀V, hV]; omega
  let Flink : Finset (Fin 10) := univ.filter fun j => p₀ ∈ B j
  let Ffree : Finset (Fin 10) := univ.filter fun j => p₀ ∉ B j
  have hFlink_c : Flink.card = 7 := hp₀_deg
  have hFfree_c : Ffree.card = 3 := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin 10))) (p := fun j => p₀ ∈ B j)
    change Flink.card + Ffree.card = 10 at this; omega
  let eL : Fin 7 ≃ Flink := reindexFinset hFlink_c
  let eF : Fin 3 ≃ Ffree := reindexFinset hFfree_c
  let L : Fin 7 → Finset α := fun j => (B (eL j).1).erase p₀
  let F : Fin 3 → Finset α := fun f => B (eF f).1
  have hlcov_raw := link_covering hcov hp₀V
  have hLcov : IsCovering V' (6 * m) 4 univ L := by
    refine ⟨fun j _ => by simpa [L] using hlcov_raw.1 (eL j).1 (eL j).2, fun S hSV hSc => ?_⟩
    obtain ⟨j, hjF, hjS⟩ := hlcov_raw.2 S hSV hSc
    exact ⟨eL.symm ⟨j, hjF⟩, mem_univ _, by simpa [L] using hjS⟩
  have hLdeg : ∀ q ∈ V', 5 ≤ (univ.filter fun j : Fin 7 => q ∈ L j).card := by
    intro q hq
    have hl := link_covering hLcov hq
    have hVp : (V'.erase q).card = 8 * m - 1 := by rw [Finset.card_erase_of_mem hq, hV']
    exact lb_t5_step3 (by omega) hVp (by simpa using hl)
  obtain ⟨iso, t, u, A_arr, G, _, ht_inj, hu_inj, hiso_t, hiso_u, htu_ne, hA_arr, hG_prop, _, hG_disj, hAG_disj',
    hunion, hA_char, hG0, hG1, hG2, hG3, hG4, hG5⟩ :=
    unique_link_structure (r := 7) (m := m) (by decide) (by omega) V' (by simpa using hV') L
      (by simpa using hLcov) (by simpa using hLdeg)
  let a0 : Fin 7 := iso ⟨0, by decide⟩
  let A : Finset α := A_arr ⟨0, by decide⟩
  have hAc : A.card = 2 * m := (hA_arr ⟨0, by decide⟩).2
  have hA_sub : A ⊆ V' := (hA_arr ⟨0, by decide⟩).1
  have hA_L : ∀ q ∈ A, ∀ j : Fin 7, q ∈ L j ↔ j ≠ a0 := hA_char ⟨0, by decide⟩
  have hAG_disj : ∀ g : Fin 6, Disjoint A (G g) := hAG_disj' ⟨0, by decide⟩
  have hA_t : ∀ i : Fin 3, a0 ≠ t i := hiso_t ⟨0, by decide⟩
  have hA_u : ∀ i : Fin 3, a0 ≠ u i := hiso_u ⟨0, by decide⟩
  let G_all : Finset α := univ.biUnion G
  have hAG_union : A ∪ G_all = V' := by
    have hA_eq : univ.biUnion A_arr = A := by
      ext q; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, A]
      exact ⟨fun ⟨i, hi⟩ => by have : i = ⟨0, by decide⟩ := Fin.ext (by omega); exact this ▸ hi,
             fun h => ⟨⟨0, by decide⟩, h⟩⟩
    rwa [hA_eq] at hunion
  have hAG_all_disj : Disjoint A G_all := by
    rw [Finset.disjoint_left]; intro q hqA hqG
    obtain ⟨g, _, hqg⟩ := Finset.mem_biUnion.1 hqG
    exact Finset.disjoint_left.1 (hAG_disj g) hqA hqg
  have hG_all_card : G_all.card = 6 * m := by
    rw [Finset.card_biUnion (fun g₁ _ g₂ _ hne => hG_disj g₁ g₂ hne),
        Finset.sum_congr rfl fun g _ => (hG_prop g).2, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
  let M : Fin 3 → Finset α := fun f => V' \ F f
  have hM_card : ∀ f : Fin 3, (M f).card = 2 * m - 1 := by
    intro f
    have hFp : p₀ ∉ F f := (Finset.mem_filter.1 (eF f).2).2
    have hFsub : F f ⊆ V' := fun q hq =>
      Finset.mem_erase.2 ⟨fun h => hFp (h ▸ hq), (hcov.1 (eF f).1 (mem_univ _)).1 hq⟩
    have hFcard : (F f).card = 6 * m + 1 := (hcov.1 (eF f).1 (mem_univ _)).2
    rw [Finset.card_sdiff_of_subset hFsub, hV', hFcard]; omega
  -- Helper: split total degree of q ∈ V' into link degree and free degree
  have hdeg_split : ∀ q ∈ V',
      7 ≤ (univ.filter fun j : Fin 7 => q ∈ L j).card + (univ.filter fun f : Fin 3 => q ∈ F f).card := by
    intro q hq
    have hqV : q ∈ V := (Finset.mem_erase.1 hq).2
    have hqp : q ≠ p₀ := (Finset.mem_erase.1 hq).1
    have h7 := hdeg7 q hqV
    have hsplit : (univ.filter fun j : Fin 10 => q ∈ B j).card =
        (univ.filter fun j : Fin 7 => q ∈ L j).card +
        (univ.filter fun f : Fin 3 => q ∈ F f).card := by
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
  -- Every q ∈ A misses at most 2 free blocks
  have hA_no_all3 : ∀ q ∈ A, ¬ (∀ f : Fin 3, q ∈ M f) := by
    intro q hq hall
    have hqV' : q ∈ V' := hA_sub hq
    have hsp := hdeg_split q hqV'
    have hL6 : (univ.filter fun j : Fin 7 => q ∈ L j).card = 6 := by
      have hEq : (univ.filter fun j : Fin 7 => q ∈ L j) = univ.erase a0 := by
        ext j; simp [hA_L q hq j]
      rw [hEq, Finset.card_erase_of_mem (mem_univ _)]; simp
    have hF0 : (univ.filter fun f : Fin 3 => q ∈ F f).card = 0 := by
      refine Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2 fun f hf => ?_)
      exact (Finset.mem_sdiff.1 (hall f)).2 (Finset.mem_filter.1 hf).2
    omega
  -- Every q ∈ G g misses at most 1 free block => M f₁ ∩ G g and M f₂ ∩ G g are disjoint
  have hG_miss_disj : ∀ (g : Fin 6) (f₁ f₂ : Fin 3), f₁ ≠ f₂ →
      Disjoint (M f₁ ∩ G g) (M f₂ ∩ G g) := by
    intro g f₁ f₂ hne
    rw [Finset.disjoint_left]
    intro q h1 h2
    have hqg : q ∈ G g := (Finset.mem_inter.1 h1).2
    have hqV' : q ∈ V' := (hG_prop g).1 hqg
    have hsp := hdeg_split q hqV'
    have hL5 : (univ.filter fun j : Fin 7 => q ∈ L j).card = 5 := by
      have pair_c : ∀ x y : Fin 7, x ≠ y → ((univ.erase x).erase y).card = 5 := by
        intro x y hne'
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne'.symm, mem_univ _⟩),
            Finset.card_erase_of_mem (mem_univ _)]; simp
      fin_cases g
      · have hEq : (univ.filter fun j : Fin 7 => q ∈ L j) = (univ.erase (t 0)).erase (t 1) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; have := hG0 q hqg j; tauto
        rw [hEq]; exact pair_c _ _ (fun h => by have := ht_inj h; omega)
      · have hEq : (univ.filter fun j : Fin 7 => q ∈ L j) = (univ.erase (t 0)).erase (t 2) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; have := hG1 q hqg j; tauto
        rw [hEq]; exact pair_c _ _ (fun h => by have := ht_inj h; omega)
      · have hEq : (univ.filter fun j : Fin 7 => q ∈ L j) = (univ.erase (t 1)).erase (t 2) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; have := hG2 q hqg j; tauto
        rw [hEq]; exact pair_c _ _ (fun h => by have := ht_inj h; omega)
      · have hEq : (univ.filter fun j : Fin 7 => q ∈ L j) = (univ.erase (u 0)).erase (u 1) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; have := hG3 q hqg j; tauto
        rw [hEq]; exact pair_c _ _ (fun h => by have := hu_inj h; omega)
      · have hEq : (univ.filter fun j : Fin 7 => q ∈ L j) = (univ.erase (u 0)).erase (u 2) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; have := hG4 q hqg j; tauto
        rw [hEq]; exact pair_c _ _ (fun h => by have := hu_inj h; omega)
      · have hEq : (univ.filter fun j : Fin 7 => q ∈ L j) = (univ.erase (u 1)).erase (u 2) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; have := hG5 q hqg j; tauto
        rw [hEq]; exact pair_c _ _ (fun h => by have := hu_inj h; omega)
    have hnot1 : q ∉ F f₁ := (Finset.mem_sdiff.1 (Finset.mem_inter.1 h1).1).2
    have hnot2 : q ∉ F f₂ := (Finset.mem_sdiff.1 (Finset.mem_inter.1 h2).1).2
    have hF_le1 : (univ.filter fun f : Fin 3 => q ∈ F f).card ≤ 1 := by
      have hsub : (univ.filter fun f : Fin 3 => q ∈ F f) ⊆ (univ.erase f₁).erase f₂ := by
        intro f hf
        have hqF := (Finset.mem_filter.1 hf).2
        exact Finset.mem_erase.2 ⟨fun h => hnot2 (h ▸ hqF),
          Finset.mem_erase.2 ⟨fun h => hnot1 (h ▸ hqF), mem_univ f⟩⟩
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne.symm, mem_univ _⟩),
          Finset.card_erase_of_mem (mem_univ _)]; simp
    omega
  -- Every uncovered 5-tuple {qA, x1, x2, y1, y2} must lie in some free block F f
  have h5_hit : ∀ (qA x1 x2 y1 y2 : α) (g1 g2 h1 h2 : Fin 6),
      qA ∈ A → x1 ∈ G g1 → x2 ∈ G g2 → y1 ∈ G h1 → y2 ∈ G h2 →
      g1 ≠ g2 → g1.val < 3 → g2.val < 3 →
      h1 ≠ h2 → 3 ≤ h1.val → 3 ≤ h2.val →
      ∃ f : Fin 3, qA ∉ M f ∧ x1 ∉ M f ∧ x2 ∉ M f ∧ y1 ∉ M f ∧ y2 ∉ M f := by
    intro qA x1 x2 y1 y2 g1 g2 h1 h2 hqA hx1 hx2 hy1 hy2 hg12 hg1_t hg2_t hh12 hh1_u hh2_u
    have hg1h1 : g1 ≠ h1 := fun h => by rw [h] at hg1_t; omega
    have hg1h2 : g1 ≠ h2 := fun h => by rw [h] at hg1_t; omega
    have hg2h1 : g2 ≠ h1 := fun h => by rw [h] at hg2_t; omega
    have hg2h2 : g2 ≠ h2 := fun h => by rw [h] at hg2_t; omega
    have hdisj_pt : ∀ {a b : α} {ga gb : Fin 6}, ga ≠ gb → a ∈ G ga → b ∈ G gb → a ≠ b :=
      fun hne ha hb heq => Finset.disjoint_left.1 (hG_disj _ _ hne) ha (heq ▸ hb)
    have hdisj_AG : ∀ {a : α} {g : Fin 6}, qA ∈ A → a ∈ G g → qA ≠ a :=
      fun hA ha heq => Finset.disjoint_left.1 (hAG_disj _) hA (heq ▸ ha)
    let S : Finset α := {qA, x1, x2, y1, y2}
    have hSc : S.card = 5 := by
      simp [S, hdisj_AG hqA hx1, hdisj_AG hqA hx2, hdisj_AG hqA hy1, hdisj_AG hqA hy2,
        hdisj_pt hg12 hx1 hx2, hdisj_pt hg1h1 hx1 hy1, hdisj_pt hg1h2 hx1 hy2,
        hdisj_pt hg2h1 hx2 hy1, hdisj_pt hg2h2 hx2 hy2, hdisj_pt hh12 hy1 hy2]
    have hSV : S ⊆ V := by
      intro z hz; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact (Finset.mem_erase.1 (hA_sub hqA)).2
      · exact (Finset.mem_erase.1 ((hG_prop g1).1 hx1)).2
      · exact (Finset.mem_erase.1 ((hG_prop g2).1 hx2)).2
      · exact (Finset.mem_erase.1 ((hG_prop h1).1 hy1)).2
      · exact (Finset.mem_erase.1 ((hG_prop h2).1 hy2)).2
    obtain ⟨j, _, hjS⟩ := hcov.2 S hSV hSc
    by_cases hjp : p₀ ∈ B j
    · exfalso
      let i : Fin 7 := eL.symm ⟨j, Finset.mem_filter.2 ⟨mem_univ _, hjp⟩⟩
      have hBi : ∀ z ∈ V', z ∈ B j → z ∈ L i := fun z hz hzB =>
        Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hz).1, by simpa [i] using hzB⟩
      have hiA := hBi qA (hA_sub hqA) (hjS (by simp [S]))
      have hi_x1 := hBi x1 ((hG_prop g1).1 hx1) (hjS (by simp [S]))
      have hi_x2 := hBi x2 ((hG_prop g2).1 hx2) (hjS (by simp [S]))
      have hi_y1 := hBi y1 ((hG_prop h1).1 hy1) (hjS (by simp [S]))
      have hi_y2 := hBi y2 ((hG_prop h2).1 hy2) (hjS (by simp [S]))
      have hia0 : i ≠ a0 := (hA_L qA hqA i).1 hiA
      have hT_no : ∀ z g, g.val < 3 → z ∈ G g → z ∈ L i →
          (g = 0 → i ≠ t 0 ∧ i ≠ t 1) ∧ (g = 1 → i ≠ t 0 ∧ i ≠ t 2) ∧ (g = 2 → i ≠ t 1 ∧ i ≠ t 2) := by
        intro z g _ hzg hzL
        exact ⟨fun h => (hG0 z (h ▸ hzg) i).1 hzL,
               fun h => (hG1 z (h ▸ hzg) i).1 hzL,
               fun h => (hG2 z (h ▸ hzg) i).1 hzL⟩
      have hU_no : ∀ z g, 3 ≤ g.val → z ∈ G g → z ∈ L i →
          (g = 3 → i ≠ u 0 ∧ i ≠ u 1) ∧ (g = 4 → i ≠ u 0 ∧ i ≠ u 2) ∧ (g = 5 → i ≠ u 1 ∧ i ≠ u 2) := by
        intro z g _ hzg hzL
        exact ⟨fun h => (hG3 z (h ▸ hzg) i).1 hzL,
               fun h => (hG4 z (h ▸ hzg) i).1 hzL,
               fun h => (hG5 z (h ▸ hzg) i).1 hzL⟩
      have ht_all : i ≠ t 0 ∧ i ≠ t 1 ∧ i ≠ t 2 := by
        have r1 := hT_no x1 g1 hg1_t hx1 hi_x1
        have r2 := hT_no x2 g2 hg2_t hx2 hi_x2
        fin_cases g1 <;> fin_cases g2 <;> dsimp only at r1 r2 hg12 hg1_t hg2_t
        all_goals first
          | exact absurd rfl hg12
          | exact ⟨(r1.1 rfl).1, (r1.1 rfl).2, (r2.2.1 rfl).2⟩
          | exact ⟨(r1.1 rfl).1, (r1.1 rfl).2, (r2.2.2 rfl).2⟩
          | exact ⟨(r1.2.1 rfl).1, (r2.1 rfl).2, (r1.2.1 rfl).2⟩
          | exact ⟨(r1.2.1 rfl).1, (r2.2.2 rfl).1, (r1.2.1 rfl).2⟩
          | exact ⟨(r2.1 rfl).1, (r1.2.2 rfl).1, (r1.2.2 rfl).2⟩
          | exact ⟨(r2.2.1 rfl).1, (r1.2.2 rfl).1, (r1.2.2 rfl).2⟩
          | (exfalso; omega)
      have hu_all : i ≠ u 0 ∧ i ≠ u 1 ∧ i ≠ u 2 := by
        have r1 := hU_no y1 h1 hh1_u hy1 hi_y1
        have r2 := hU_no y2 h2 hh2_u hy2 hi_y2
        fin_cases h1 <;> fin_cases h2 <;> dsimp only at r1 r2 hh12 hh1_u hh2_u
        all_goals first
          | exact absurd rfl hh12
          | exact ⟨(r1.1 rfl).1, (r1.1 rfl).2, (r2.2.1 rfl).2⟩
          | exact ⟨(r1.1 rfl).1, (r1.1 rfl).2, (r2.2.2 rfl).2⟩
          | exact ⟨(r1.2.1 rfl).1, (r2.1 rfl).2, (r1.2.1 rfl).2⟩
          | exact ⟨(r1.2.1 rfl).1, (r2.2.2 rfl).1, (r1.2.1 rfl).2⟩
          | exact ⟨(r2.1 rfl).1, (r1.2.2 rfl).1, (r1.2.2 rfl).2⟩
          | exact ⟨(r2.2.1 rfl).1, (r1.2.2 rfl).1, (r1.2.2 rfl).2⟩
          | (exfalso; omega)
      have hcard7 : ({a0, t 0, t 1, t 2, u 0, u 1, u 2} : Finset (Fin 7)).card = 7 := by
        simp [hA_t, hA_u, htu_ne,
          show t 0 ≠ t 1 from fun h => by have := ht_inj h; omega,
          show t 0 ≠ t 2 from fun h => by have := ht_inj h; omega,
          show t 1 ≠ t 2 from fun h => by have := ht_inj h; omega,
          show u 0 ≠ u 1 from fun h => by have := hu_inj h; omega,
          show u 0 ≠ u 2 from fun h => by have := hu_inj h; omega,
          show u 1 ≠ u 2 from fun h => by have := hu_inj h; omega]
      have hEqU : ({a0, t 0, t 1, t 2, u 0, u 1, u 2} : Finset (Fin 7)) = univ :=
        Finset.eq_univ_of_card _ (by simpa using hcard7)
      have hi_in : i ∈ ({a0, t 0, t 1, t 2, u 0, u 1, u 2} : Finset (Fin 7)) := by rw [hEqU]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi_in
      rcases hi_in with h | h | h | h | h | h | h
      · exact hia0 h
      · exact ht_all.1 h
      · exact ht_all.2.1 h
      · exact ht_all.2.2 h
      · exact hu_all.1 h
      · exact hu_all.2.1 h
      · exact hu_all.2.2 h
    · let f : Fin 3 := eF.symm ⟨j, Finset.mem_filter.2 ⟨mem_univ _, hjp⟩⟩
      have hF_eq : F f = B j := by simp [F, f]
      exact ⟨f,
        fun hm => (Finset.mem_sdiff.1 hm).2 (hF_eq.symm ▸ hjS (by simp [S])),
        fun hm => (Finset.mem_sdiff.1 hm).2 (hF_eq.symm ▸ hjS (by simp [S])),
        fun hm => (Finset.mem_sdiff.1 hm).2 (hF_eq.symm ▸ hjS (by simp [S])),
        fun hm => (Finset.mem_sdiff.1 hm).2 (hF_eq.symm ▸ hjS (by simp [S])),
        fun hm => (Finset.mem_sdiff.1 hm).2 (hF_eq.symm ▸ hjS (by simp [S]))⟩
  have hG_ne : ∀ g : Fin 6, (G g).Nonempty := fun g =>
    Finset.card_pos.1 (by rw [(hG_prop g).2]; omega)
  -- Rule (R1a): if M f₁ ∩ M f₂ ∩ A is nonempty, then M f₃ ∩ G_all = ∅
  have hR1a : ∀ (f₁ f₂ f₃ : Fin 3), f₁ ≠ f₂ → f₁ ≠ f₃ → f₂ ≠ f₃ →
      (M f₁ ∩ M f₂ ∩ A).Nonempty → M f₃ ∩ G_all = ∅ := by
    intro f₁ f₂ f₃ h12 h13 h23 ⟨qA, hqA⟩
    have hq1 : qA ∈ M f₁ := (Finset.mem_inter.1 (Finset.mem_inter.1 hqA).1).1
    have hq2 : qA ∈ M f₂ := (Finset.mem_inter.1 (Finset.mem_inter.1 hqA).1).2
    have hqA_mem : qA ∈ A := (Finset.mem_inter.1 hqA).2
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have hp3 : p ∈ M f₃ := (Finset.mem_inter.1 hp).1
    obtain ⟨g1, _, hpg1⟩ := Finset.mem_biUnion.1 (Finset.mem_inter.1 hp).2
    obtain ⟨g2, hg2_ne, hg2_side⟩ := partner_class g1
    obtain ⟨p2, hp2⟩ := hG_ne g2
    by_cases hside : g1.val < 3
    · obtain ⟨y1, hy1⟩ := hG_ne 3; obtain ⟨y2, hy2⟩ := hG_ne 4
      obtain ⟨f, hfA, hfp, _, _, _⟩ :=
        h5_hit qA p p2 y1 y2 g1 g2 3 4 hqA_mem hpg1 hp2 hy1 hy2 hg2_ne.symm hside (hg2_side.2 hside) (by decide) (by decide) (by decide)
      exact fin3_no_fourth f₁ f₂ f₃ f h12 h13 h23 (fun h => hfA (h ▸ hq1)) (fun h => hfA (h ▸ hq2)) (fun h => hfp (h ▸ hp3))
    · obtain ⟨x1, hx1⟩ := hG_ne 0; obtain ⟨x2, hx2⟩ := hG_ne 1
      obtain ⟨f, hfA, _, _, hfp, _⟩ :=
        h5_hit qA x1 x2 p p2 0 1 g1 g2 hqA_mem hx1 hx2 hpg1 hp2 (by decide) (by decide) (by decide) hg2_ne.symm (by omega) (by have := hg2_side.not.2 hside; omega)
      exact fin3_no_fourth f₁ f₂ f₃ f h12 h13 h23 (fun h => hfA (h ▸ hq1)) (fun h => hfA (h ▸ hq2)) (fun h => hfp (h ▸ hp3))
  -- Rule (R1b): if M f₁ ∩ A is nonempty, M f₂ and M f₃ cannot hit distinct classes G g₁, G g₂
  have hR1b : ∀ (f₁ f₂ f₃ : Fin 3), f₁ ≠ f₂ → f₁ ≠ f₃ → f₂ ≠ f₃ →
      (M f₁ ∩ A).Nonempty →
      ∀ (g1 g2 : Fin 6), g1 ≠ g2 →
      ¬ ((M f₂ ∩ G g1).Nonempty ∧ (M f₃ ∩ G g2).Nonempty) := by
    intro f₁ f₂ f₃ h12 h13 h23 ⟨qA, hqA⟩ g1 g2 hg12 ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩
    have hq1 : qA ∈ M f₁ := (Finset.mem_inter.1 hqA).1
    have hqA_mem : qA ∈ A := (Finset.mem_inter.1 hqA).2
    have hp1_m : p1 ∈ M f₂ := (Finset.mem_inter.1 hp1).1
    have hp1_g : p1 ∈ G g1 := (Finset.mem_inter.1 hp1).2
    have hp2_m : p2 ∈ M f₃ := (Finset.mem_inter.1 hp2).1
    have hp2_g : p2 ∈ G g2 := (Finset.mem_inter.1 hp2).2
    by_cases h1t : g1.val < 3 <;> by_cases h2t : g2.val < 3
    · obtain ⟨y1, hy1⟩ := hG_ne 3; obtain ⟨y2, hy2⟩ := hG_ne 4
      obtain ⟨f, hfA, hf1, hf2, _, _⟩ :=
        h5_hit qA p1 p2 y1 y2 g1 g2 3 4 hqA_mem hp1_g hp2_g hy1 hy2 hg12 h1t h2t (by decide) (by decide) (by decide)
      exact fin3_no_fourth f₁ f₂ f₃ f h12 h13 h23 (fun h => hfA (h ▸ hq1)) (fun h => hf1 (h ▸ hp1_m)) (fun h => hf2 (h ▸ hp2_m))
    · obtain ⟨g1', hg1'_ne, hg1'_s⟩ := partner_class g1
      obtain ⟨g2', hg2'_ne, hg2'_s⟩ := partner_class g2
      obtain ⟨x2, hx2⟩ := hG_ne g1'; obtain ⟨y2, hy2⟩ := hG_ne g2'
      obtain ⟨f, hfA, hf1, _, hf2, _⟩ :=
        h5_hit qA p1 x2 p2 y2 g1 g1' g2 g2' hqA_mem hp1_g hx2 hp2_g hy2 hg1'_ne.symm h1t (hg1'_s.2 h1t) hg2'_ne.symm (by omega) (by have := hg2'_s.not.2 h2t; omega)
      exact fin3_no_fourth f₁ f₂ f₃ f h12 h13 h23 (fun h => hfA (h ▸ hq1)) (fun h => hf1 (h ▸ hp1_m)) (fun h => hf2 (h ▸ hp2_m))
    · obtain ⟨g1', hg1'_ne, hg1'_s⟩ := partner_class g1
      obtain ⟨g2', hg2'_ne, hg2'_s⟩ := partner_class g2
      obtain ⟨x2, hx2⟩ := hG_ne g2'; obtain ⟨y2, hy2⟩ := hG_ne g1'
      obtain ⟨f, hfA, hf2, _, hf1, _⟩ :=
        h5_hit qA p2 x2 p1 y2 g2 g2' g1 g1' hqA_mem hp2_g hx2 hp1_g hy2 hg2'_ne.symm h2t (hg2'_s.2 h2t) hg1'_ne.symm (by omega) (by have := hg1'_s.not.2 h1t; omega)
      exact fin3_no_fourth f₁ f₂ f₃ f h12 h13 h23 (fun h => hfA (h ▸ hq1)) (fun h => hf1 (h ▸ hp1_m)) (fun h => hf2 (h ▸ hp2_m))
    · obtain ⟨x1, hx1⟩ := hG_ne 0; obtain ⟨x2, hx2⟩ := hG_ne 1
      obtain ⟨f, hfA, _, _, hf1, hf2⟩ :=
        h5_hit qA x1 x2 p1 p2 0 1 g1 g2 hqA_mem hx1 hx2 hp1_g hp2_g (by decide) (by decide) (by decide) hg12 (by omega) (by omega)
      exact fin3_no_fourth f₁ f₂ f₃ f h12 h13 h23 (fun h => hfA (h ▸ hq1)) (fun h => hf1 (h ▸ hp1_m)) (fun h => hf2 (h ▸ hp2_m))
  -- Counts a_cnt f = |M f ∩ A|, b_cnt f = |M f ∩ G_all|
  let a_cnt : Fin 3 → ℕ := fun f => (M f ∩ A).card
  let b_cnt : Fin 3 → ℕ := fun f => (M f ∩ G_all).card
  have hab_sum : ∀ f : Fin 3, a_cnt f + b_cnt f = 2 * m - 1 := by
    intro f
    have hd : Disjoint (M f ∩ A) (M f ∩ G_all) :=
      hAG_all_disj.mono Finset.inter_subset_right Finset.inter_subset_right
    rw [show a_cnt f + b_cnt f = ((M f ∩ A) ∪ (M f ∩ G_all)).card from (Finset.card_union_of_disjoint hd).symm,
        ← Finset.inter_union_distrib_left, hAG_union]
    have hEq : M f ∩ V' = M f := Finset.inter_eq_left.2 Finset.sdiff_subset
    rw [hEq, hM_card f]
  have hGall_disj : ∀ f₁ f₂ : Fin 3, f₁ ≠ f₂ → Disjoint (M f₁ ∩ G_all) (M f₂ ∩ G_all) := by
    intro f₁ f₂ hne
    rw [Finset.disjoint_left]; intro q h1 h2
    obtain ⟨g, _, hqg⟩ := Finset.mem_biUnion.1 (Finset.mem_inter.1 h1).2
    exact Finset.disjoint_left.1 (hG_miss_disj g f₁ f₂ hne)
      (Finset.mem_inter.2 ⟨(Finset.mem_inter.1 h1).1, hqg⟩)
      (Finset.mem_inter.2 ⟨(Finset.mem_inter.1 h2).1, hqg⟩)
  -- Clean consequence of (R1b): if M f₁ ∩ A ≠ ∅ and b f₂ > 0 and b f₃ > 0, then b f₂ + b f₃ ≤ m
  have single_class_bound : ∀ (f₁ f₂ f₃ : Fin 3), f₁ ≠ f₂ → f₁ ≠ f₃ → f₂ ≠ f₃ →
      (M f₁ ∩ A).Nonempty → 0 < b_cnt f₂ → 0 < b_cnt f₃ → b_cnt f₂ + b_cnt f₃ ≤ m := by
    intro f₁ f₂ f₃ h12 h13 h23 hqA1 hb2 hb3
    obtain ⟨p2, hp2⟩ := Finset.card_pos.1 hb2
    obtain ⟨g₀, _, hpg₀⟩ := Finset.mem_biUnion.1 (Finset.mem_inter.1 hp2).2
    have h2_in : (M f₂ ∩ G g₀).Nonempty := ⟨p2, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hp2).1, hpg₀⟩⟩
    have h3_sub : M f₃ ∩ G_all ⊆ G g₀ := by
      intro q hq
      obtain ⟨g, _, hqg⟩ := Finset.mem_biUnion.1 (Finset.mem_inter.1 hq).2
      by_cases hg : g = g₀
      · exact hg ▸ hqg
      · exact absurd ⟨h2_in, ⟨q, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hq).1, hqg⟩⟩⟩
          (hR1b f₁ f₂ f₃ h12 h13 h23 hqA1 g₀ g (Ne.symm hg))
    obtain ⟨p3, hp3⟩ := Finset.card_pos.1 hb3
    have h3_in : (M f₃ ∩ G g₀).Nonempty := ⟨p3, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hp3).1, h3_sub hp3⟩⟩
    have h2_sub : M f₂ ∩ G_all ⊆ G g₀ := by
      intro q hq
      obtain ⟨g, _, hqg⟩ := Finset.mem_biUnion.1 (Finset.mem_inter.1 hq).2
      by_cases hg : g = g₀
      · exact hg ▸ hqg
      · exact absurd ⟨⟨q, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hq).1, hqg⟩⟩, h3_in⟩
          (hR1b f₁ f₂ f₃ h12 h13 h23 hqA1 g g₀ hg)
    rw [show b_cnt f₂ = (M f₂ ∩ G_all).card from rfl,
        show b_cnt f₃ = (M f₃ ∩ G_all).card from rfl,
        ← Finset.card_union_of_disjoint (hGall_disj f₂ f₃ h23)]
    exact (Finset.card_le_card (Finset.union_subset h2_sub h3_sub)).trans (by rw [(hG_prop g₀).2])
  -- Case split on whether two M f share a point in A
  by_cases hshare : ∃ f₁ f₂ : Fin 3, f₁ ≠ f₂ ∧ (M f₁ ∩ M f₂ ∩ A).Nonempty
  · -- Case 1: M f₁ ∩ M f₂ ∩ A ≠ ∅ => b f₃ = 0, a f₃ = 2m - 1 => a f₁, a f₂ ≤ 1 => b f₁, b f₂ ≥ 2m - 2
    obtain ⟨f₁, f₂, h12, hne⟩ := hshare
    obtain ⟨f₃, h31, h32, _⟩ := third_fin3 f₁ f₂ h12
    have hE3 := hR1a f₁ f₂ f₃ h12 h31.symm h32.symm hne
    have hb3 : b_cnt f₃ = 0 := by change (M f₃ ∩ G_all).card = 0; simp [hE3]
    have ha3 : a_cnt f₃ = 2 * m - 1 := by have := hab_sum f₃; omega
    have hle_other : ∀ f : Fin 3, f ≠ f₃ → a_cnt f ≤ 1 := by
      intro f hf
      have hsub : M f ∩ A ⊆ A \ (M f₃ ∩ A) := by
        intro q hq
        refine Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 hq).2, fun h3 => ?_⟩
        obtain ⟨other, ho1, ho2, _⟩ := third_fin3 f f₃ hf
        have hEo := hR1a f f₃ other hf ho1.symm ho2.symm
          ⟨q, Finset.mem_inter.2 ⟨Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hq).1, (Finset.mem_inter.1 h3).1⟩, (Finset.mem_inter.1 hq).2⟩⟩
        have hbo : b_cnt other = 0 := by change (M other ∩ G_all).card = 0; simp [hEo]
        have hao : a_cnt other = 2 * m - 1 := by have := hab_sum other; omega
        have hover : 0 < ((M f₃ ∩ A) ∩ (M other ∩ A)).card := by
          have hu := Finset.card_union_add_card_inter (M f₃ ∩ A) (M other ∩ A)
          have hule : ((M f₃ ∩ A) ∪ (M other ∩ A)).card ≤ 2 * m :=
            (Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)).trans (by rw [hAc])
          change (M f₃ ∩ A).card = 2 * m - 1 at ha3
          change (M other ∩ A).card = 2 * m - 1 at hao
          omega
        obtain ⟨q2, hq2⟩ := Finset.card_pos.1 hover
        have hEf := hR1a f₃ other f ho2.symm hf.symm ho1
          ⟨q2, Finset.mem_inter.2 ⟨Finset.mem_inter.2
            ⟨(Finset.mem_inter.1 (Finset.mem_inter.1 hq2).1).1, (Finset.mem_inter.1 (Finset.mem_inter.1 hq2).2).1⟩,
            (Finset.mem_inter.1 (Finset.mem_inter.1 hq2).1).2⟩⟩
        have hbf : b_cnt f = 0 := by change (M f ∩ G_all).card = 0; simp [hEf]
        have haf : a_cnt f = 2 * m - 1 := by have := hab_sum f; omega
        -- Sum of 3 sets of size 2m - 1 inside A (size 2m) is 6m - 3 > 4m => some q3 ∈ all 3!
        have hsum_A : ∑ q ∈ A, (univ.filter fun i : Fin 3 => q ∈ M i).card = 6 * m - 3 := by
          simp only [Finset.card_filter]
          rw [Finset.sum_comm]
          have hinner : ∀ i : Fin 3, ∑ q ∈ A, (if q ∈ M i then (1 : ℕ) else 0) = a_cnt i := by
            intro i; rw [← Finset.card_filter]
            congr 1; ext q; simp [Finset.mem_inter, and_comm]
          rw [Finset.sum_congr rfl fun i _ => hinner i, Fin.sum_univ_three,
            ← fin3_sum_perm a_cnt f f₃ other hf ho1.symm ho2.symm]
          omega
        have hle_2A : ∑ q ∈ A, (univ.filter fun i : Fin 3 => q ∈ M i).card ≤ 4 * m := by
          calc ∑ q ∈ A, (univ.filter fun i : Fin 3 => q ∈ M i).card
              ≤ ∑ _q ∈ A, 2 := Finset.sum_le_sum fun q hq => by
                have hnot := hA_no_all3 q hq; push Not at hnot
                obtain ⟨i₀, hi₀⟩ := hnot
                have hsub' : (univ.filter fun i : Fin 3 => q ∈ M i) ⊆ univ.erase i₀ := by
                  intro i hi; exact Finset.mem_erase.2 ⟨fun h => hi₀ (h ▸ (Finset.mem_filter.1 hi).2), mem_univ i⟩
                exact (Finset.card_le_card hsub').trans (by rw [Finset.card_erase_of_mem (mem_univ _)]; simp)
            _ = 4 * m := by rw [Finset.sum_const, smul_eq_mul, hAc]; ring
        omega
      have hsub_c : (M f ∩ A).card ≤ (A \ (M f₃ ∩ A)).card := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hAc] at hsub_c
      change a_cnt f ≤ 2 * m - a_cnt f₃ at hsub_c
      omega
    have ha1 := hle_other f₁ h31.symm
    have ha2 := hle_other f₂ h32.symm
    have hb1 : 2 * m - 2 ≤ b_cnt f₁ := by have := hab_sum f₁; omega
    have hb2 : 2 * m - 2 ≤ b_cnt f₂ := by have := hab_sum f₂; omega
    have hqA3 : (M f₃ ∩ A).Nonempty := Finset.card_pos.1 (by change 0 < a_cnt f₃; omega)
    have hle_m := single_class_bound f₃ f₁ f₂ h31 h32 h12 hqA3 (by omega) (by omega)
    omega
  · -- Case 2: M 0 ∩ A, M 1 ∩ A, M 2 ∩ A pairwise disjoint => a 0 + a 1 + a 2 ≤ 2m
    push Not at hshare
    have ha_disj : ∀ f₁ f₂ : Fin 3, f₁ ≠ f₂ → Disjoint (M f₁ ∩ A) (M f₂ ∩ A) := by
      intro f₁ f₂ hne
      rw [Finset.disjoint_left]; intro q h1 h2
      have : q ∈ M f₁ ∩ M f₂ ∩ A :=
        Finset.mem_inter.2 ⟨Finset.mem_inter.2 ⟨(Finset.mem_inter.1 h1).1, (Finset.mem_inter.1 h2).1⟩, (Finset.mem_inter.1 h1).2⟩
      simp [hshare f₁ f₂ hne] at this
    have ha_sum_le : a_cnt 0 + a_cnt 1 + a_cnt 2 ≤ 2 * m := by
      have hcard : (univ.biUnion fun f : Fin 3 => M f ∩ A).card ≤ 2 * m :=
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
      have hperm := fin3_sum_perm a_cnt f₁ f₂ f₃ h12 h13 h23
      by_cases hb2 : b_cnt f₂ = 0
      · have ha2 : a_cnt f₂ = 2 * m - 1 := by have := hab_sum f₂; omega
        have hb1 : 2 * m - 2 ≤ b_cnt f₁ := by have := hab_sum f₁; omega
        have hb3 : b_cnt f₃ = 2 * m - 1 := by have := hab_sum f₃; omega
        have hqA2 : (M f₂ ∩ A).Nonempty := Finset.card_pos.1 (by change 0 < a_cnt f₂; omega)
        have hle_m := single_class_bound f₂ f₁ f₃ h12.symm h23 h13 hqA2 (by omega) (by omega)
        omega
      · by_cases hb3 : b_cnt f₃ = 0
        · have ha3 : a_cnt f₃ = 2 * m - 1 := by have := hab_sum f₃; omega
          have hb1 : 2 * m - 2 ≤ b_cnt f₁ := by have := hab_sum f₁; omega
          have hb2' : b_cnt f₂ = 2 * m - 1 := by have := hab_sum f₂; omega
          have hqA3 : (M f₃ ∩ A).Nonempty := Finset.card_pos.1 (by change 0 < a_cnt f₃; omega)
          have hle_m := single_class_bound f₃ f₁ f₂ h13.symm h23.symm h12 hqA3 (by omega) (by omega)
          omega
        · have hle_m := single_class_bound f₁ f₂ f₃ h12 h13 h23 hqA1 (Nat.pos_of_ne_zero hb2) (Nat.pos_of_ne_zero hb3)
          have h2_eq := hab_sum f₂
          have h3_eq := hab_sum f₃
          omega
    · -- Subcase 2b: a 0 = a 1 = a 2 = 0 => b 0 = b 1 = b 2 = 2m - 1
      push Not at hposA
      have hb_all : ∀ f : Fin 3, b_cnt f = 2 * m - 1 := by
        intro f; have := hab_sum f; have := hposA f; omega
      let T_all : Finset α := G 0 ∪ G 1 ∪ G 2
      let U_all : Finset α := G 3 ∪ G 4 ∪ G 5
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
      have hT_card : T_all.card = 3 * m := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hG_disj 0 2 (by decide), hG_disj 1 2 (by decide)⟩),
            Finset.card_union_of_disjoint (hG_disj 0 1 (by decide)),
            (hG_prop 0).2, (hG_prop 1).2, (hG_prop 2).2]; ring
      have hU_card : U_all.card = 3 * m := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hG_disj 3 5 (by decide), hG_disj 4 5 (by decide)⟩),
            Finset.card_union_of_disjoint (hG_disj 3 4 (by decide)),
            (hG_prop 3).2, (hG_prop 4).2, (hG_prop 5).2]; ring
      have htot_TU : ∑ f : Fin 3, (M f ∩ T_all).card + ∑ f : Fin 3, (M f ∩ U_all).card = 6 * m - 3 := by
        rw [← Finset.sum_add_distrib]
        have hstep : ∀ f : Fin 3, (M f ∩ T_all).card + (M f ∩ U_all).card = 2 * m - 1 := by
          intro f
          rw [← Finset.card_union_of_disjoint (hTU_d.mono Finset.inter_subset_right Finset.inter_subset_right),
              ← Finset.inter_union_distrib_left, hTU_eq]
          exact hb_all f
        rw [Finset.sum_congr rfl fun f _ => hstep f, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]; omega
      have hsub_T : ∀ f : Fin 3, M f ∩ T_all ⊆ M f ∩ G_all := fun f q hq =>
        Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hq).1, hTU_eq ▸ Finset.mem_union_left _ (Finset.mem_inter.1 hq).2⟩
      have hsub_U : ∀ f : Fin 3, M f ∩ U_all ⊆ M f ∩ G_all := fun f q hq =>
        Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hq).1, hTU_eq ▸ Finset.mem_union_right _ (Finset.mem_inter.1 hq).2⟩
      have hT_sum_ge : 3 * m - 3 ≤ ∑ f : Fin 3, (M f ∩ T_all).card := by
        have hU_sum_le : ∑ f : Fin 3, (M f ∩ U_all).card ≤ 3 * m := by
          rw [← Finset.card_biUnion (fun f₁ _ f₂ _ hne => (hGall_disj f₁ f₂ hne).mono (hsub_U f₁) (hsub_U f₂))]
          exact (Finset.card_le_card (Finset.biUnion_subset.2 fun f _ => Finset.inter_subset_right)).trans (by rw [hU_card])
        omega
      have hU_sum_ge : 3 * m - 3 ≤ ∑ f : Fin 3, (M f ∩ U_all).card := by
        have hT_sum_le : ∑ f : Fin 3, (M f ∩ T_all).card ≤ 3 * m := by
          rw [← Finset.card_biUnion (fun f₁ _ f₂ _ hne => (hGall_disj f₁ f₂ hne).mono (hsub_T f₁) (hsub_T f₂))]
          exact (Finset.card_le_card (Finset.biUnion_subset.2 fun f _ => Finset.inter_subset_right)).trans (by rw [hT_card])
        omega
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
        have hstep1 : (M f₁ ∩ T_all).card + (M f₁ ∩ U_all).card = 2 * m - 1 := by
          rw [← Finset.card_union_of_disjoint (hTU_d.mono Finset.inter_subset_right Finset.inter_subset_right),
              ← Finset.inter_union_distrib_left, hTU_eq]
          exact hb_all f₁
        have hposT : 1 ≤ (M f₁ ∩ T_all).card := Finset.card_pos.2 ⟨p₁, hp₁⟩
        omega
      obtain ⟨f₂, h21, p₂, hp₂⟩ := ex_U
      obtain ⟨f₃, h31, h32, _⟩ := third_fin3 f₁ f₂ h21.symm
      have hp₁m : p₁ ∈ M f₁ := (Finset.mem_inter.1 hp₁).1
      have hp₂m : p₂ ∈ M f₂ := (Finset.mem_inter.1 hp₂).1
      have ex_g1 : ∃ g₁ : Fin 6, g₁.val < 3 ∧ p₁ ∈ G g₁ := by
        have := (Finset.mem_inter.1 hp₁).2; simp only [T_all, Finset.mem_union] at this
        rcases this with (h | h) | h
        · exact ⟨0, by decide, h⟩
        · exact ⟨1, by decide, h⟩
        · exact ⟨2, by decide, h⟩
      have ex_g2 : ∃ g₂ : Fin 6, 3 ≤ g₂.val ∧ p₂ ∈ G g₂ := by
        have := (Finset.mem_inter.1 hp₂).2; simp only [U_all, Finset.mem_union] at this
        rcases this with (h | h) | h
        · exact ⟨3, by decide, h⟩
        · exact ⟨4, by decide, h⟩
        · exact ⟨5, by decide, h⟩
      obtain ⟨g₁, hg1_t, hp₁G⟩ := ex_g1
      obtain ⟨g₂, hg2_u, hp₂G⟩ := ex_g2
      have hc1 : (M f₃ ∩ G g₁).card ≤ m - 1 := by
        have hd := hG_miss_disj g₁ f₁ f₃ h31.symm
        have hu : ((M f₁ ∩ G g₁) ∪ (M f₃ ∩ G g₁)).card ≤ m :=
          (Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)).trans (by rw [(hG_prop g₁).2])
        rw [Finset.card_union_of_disjoint hd] at hu
        have hpos1 : 1 ≤ (M f₁ ∩ G g₁).card := Finset.card_pos.2 ⟨p₁, Finset.mem_inter.2 ⟨hp₁m, hp₁G⟩⟩
        omega
      have hc2 : (M f₃ ∩ G g₂).card ≤ m - 1 := by
        have hd := hG_miss_disj g₂ f₂ f₃ h32.symm
        have hu : ((M f₂ ∩ G g₂) ∪ (M f₃ ∩ G g₂)).card ≤ m :=
          (Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)).trans (by rw [(hG_prop g₂).2])
        rw [Finset.card_union_of_disjoint hd] at hu
        have hpos2 : 1 ≤ (M f₂ ∩ G g₂).card := Finset.card_pos.2 ⟨p₂, Finset.mem_inter.2 ⟨hp₂m, hp₂G⟩⟩
        omega
      have hsub_ne : ¬ (M f₃ ∩ G_all ⊆ (M f₃ ∩ G g₁) ∪ (M f₃ ∩ G g₂)) := by
        intro hsub
        have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hb3' : (M f₃ ∩ G_all).card = 2 * m - 1 := hb_all f₃
        omega
      obtain ⟨p₃, hp₃_in, hp₃_not⟩ := Finset.not_subset.1 hsub_ne
      have hp₃m : p₃ ∈ M f₃ := (Finset.mem_inter.1 hp₃_in).1
      obtain ⟨g₃, _, hp₃G⟩ := Finset.mem_biUnion.1 (Finset.mem_inter.1 hp₃_in).2
      have hg31 : g₃ ≠ g₁ := fun h => hp₃_not (Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hp₃m, h ▸ hp₃G⟩))
      have hg32 : g₃ ≠ g₂ := fun h => hp₃_not (Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hp₃m, h ▸ hp₃G⟩))
      obtain ⟨qA, hqA⟩ := Finset.card_pos.1 (by omega : 0 < A.card)
      by_cases hg3_t : g₃.val < 3
      · obtain ⟨g2', hg2'_ne, hg2'_s⟩ := partner_class g₂
        obtain ⟨y2, hy2⟩ := hG_ne g2'
        obtain ⟨f, _, hp1f, hp3f, hp2f, _⟩ :=
          h5_hit qA p₁ p₃ p₂ y2 g₁ g₃ g₂ g2' hqA hp₁G hp₃G hp₂G hy2 hg31.symm hg1_t hg3_t hg2'_ne.symm (by omega) (by have := hg2'_s.not.1 (by omega); omega)
        exact fin3_no_fourth f₁ f₂ f₃ f h21.symm h31.symm h32.symm
          (fun h => hp1f (h ▸ hp₁m)) (fun h => hp2f (h ▸ hp₂m)) (fun h => hp3f (h ▸ hp₃m))
      · obtain ⟨g1', hg1'_ne, hg1'_s⟩ := partner_class g₁
        obtain ⟨x2, hx2⟩ := hG_ne g1'
        obtain ⟨f, _, hp1f, _, hp2f, hp3f⟩ :=
          h5_hit qA p₁ x2 p₂ p₃ g₁ g1' g₂ g₃ hqA hp₁G hx2 hp₂G hp₃G hg1'_ne.symm hg1_t (hg1'_s.2 hg1_t) hg32.symm (by omega) (by omega)
        exact fin3_no_fourth f₁ f₂ f₃ f h21.symm h31.symm h32.symm
          (fun h => hp1f (h ▸ hp₁m)) (fun h => hp2f (h ▸ hp₂m)) (fun h => hp3f (h ▸ hp₃m))

/-- **Family II Theorem**: For every `m ≥ 2`, `C(8m + 1, 6m + 1, 5) ≥ 11` (beating the
Schönheim bound `10` by `+1`). Sharp at `m = 1` (`C(9, 7, 5) ≤ 9 ≤ 10`). -/
theorem covering_lb_11_t5 {α ι : Type*} [DecidableEq α] {m : ℕ} (hm : 2 ≤ m)
    {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 8 * m + 1) (hcov : IsCovering V (6 * m + 1) 5 F B) : 11 ≤ F.card := by
  by_contra hlt
  obtain ⟨B', hcov'⟩ := pad_covering hcov (by decide) (by omega) (by omega : F.card ≤ 10)
  exact no_covering_10_t5_exact hm hV B' hcov'

theorem C17_13_5_ge_11 {α ι : Type*} [DecidableEq α] {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 17) (hcov : IsCovering V 13 5 F B) : 11 ≤ F.card :=
  covering_lb_11_t5 (m := 2) (by decide) hV hcov

theorem C25_19_5_ge_11 {α ι : Type*} [DecidableEq α] {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 25) (hcov : IsCovering V 19 5 F B) : 11 ≤ F.card :=
  covering_lb_11_t5 (m := 3) (by decide) hV hcov

theorem C33_25_5_ge_11 {α ι : Type*} [DecidableEq α] {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 33) (hcov : IsCovering V 25 5 F B) : 11 ≤ F.card :=
  covering_lb_11_t5 (m := 4) (by decide) hV hcov

theorem C41_31_5_ge_11 {α ι : Type*} [DecidableEq α] {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 41) (hcov : IsCovering V 31 5 F B) : 11 ≤ F.card :=
  covering_lb_11_t5 (m := 5) (by decide) hV hcov

end CoveringDesign.Families
