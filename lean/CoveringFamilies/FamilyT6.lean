import CoveringFamilies.LinkClassification

/-!
# Family III: Sharp Infinite Lower Bound `C(10m + 1, 8m + 1, 6) ≥ 11` for all `m ≥ 2`

Pure Lean 4 kernel-verified proof beating the Schönheim bound `10` by `+1`:
* `covering_lb_11_t6`: `∀ m ≥ 2, C(10m + 1, 8m + 1, 6) ≥ 11`
* `C21_17_6_ge_11` (`m = 2`)
* `C31_25_6_ge_11` (`m = 3`)
* `C41_33_6_ge_11` (`m = 4`)

Sharp at `m = 1` (`C(11, 9, 6) ≤ 10`, see `CoveringFamilies.Sharpness`).

Zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, strictly standard Lean axioms.
-/

namespace CoveringDesign.Families

open Finset CoveringDesign

/-! ## Step 1: Schönheim chain for `(10m + 1, 8m + 1, 6)` -/

theorem lb_t6_step1 {α ι : Type*} [DecidableEq α] {m : ℕ} (hm : 1 ≤ m)
    {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 10 * m - 4) (hcov : IsCovering V (8 * m - 4) 1 F B) : 2 ≤ F.card := by
  have h := covering_t1 hcov
  by_contra hlt
  have hle : F.card ≤ 1 := by omega
  have hmul := Nat.mul_le_mul_right (8 * m - 4) hle
  omega

theorem lb_t6_step2 {α ι : Type*} [DecidableEq α] [DecidableEq ι] {m : ℕ} (hm : 1 ≤ m)
    {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 10 * m - 3) (hcov : IsCovering V (8 * m - 3) 2 F B) : 3 ≤ F.card := by
  have hdeg : ∀ p ∈ V, 2 ≤ (F.filter fun j => p ∈ B j).card := by
    intro p hp
    have hl := link_covering hcov hp
    have hVp : (V.erase p).card = 10 * m - 4 := by rw [Finset.card_erase_of_mem hp, hV]; omega
    exact lb_t6_step1 hm hVp (by simpa [show 8 * m - 3 - 1 = 8 * m - 4 by omega] using hl)
  have h := schonheim_step hcov hdeg
  by_contra hlt
  have hle : F.card ≤ 2 := by omega
  have hmul := Nat.mul_le_mul_right (8 * m - 3) hle
  omega

theorem lb_t6_step3 {α ι : Type*} [DecidableEq α] [DecidableEq ι] {m : ℕ} (hm : 1 ≤ m)
    {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 10 * m - 2) (hcov : IsCovering V (8 * m - 2) 3 F B) : 4 ≤ F.card := by
  have hdeg : ∀ p ∈ V, 3 ≤ (F.filter fun j => p ∈ B j).card := by
    intro p hp
    have hl := link_covering hcov hp
    have hVp : (V.erase p).card = 10 * m - 3 := by rw [Finset.card_erase_of_mem hp, hV]; omega
    exact lb_t6_step2 hm hVp (by simpa [show 8 * m - 2 - 1 = 8 * m - 3 by omega] using hl)
  have h := schonheim_step hcov hdeg
  by_contra hlt
  have hle : F.card ≤ 3 := by omega
  have hmul := Nat.mul_le_mul_right (8 * m - 2) hle
  omega

theorem lb_t6_step4 {α ι : Type*} [DecidableEq α] [DecidableEq ι] {m : ℕ} (hm : 1 ≤ m)
    {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 10 * m - 1) (hcov : IsCovering V (8 * m - 1) 4 F B) : 6 ≤ F.card := by
  have hdeg : ∀ p ∈ V, 4 ≤ (F.filter fun j => p ∈ B j).card := by
    intro p hp
    have hl := link_covering hcov hp
    have hVp : (V.erase p).card = 10 * m - 2 := by rw [Finset.card_erase_of_mem hp, hV]; omega
    exact lb_t6_step3 hm hVp (by simpa [show 8 * m - 1 - 1 = 8 * m - 2 by omega] using hl)
  have h := schonheim_step hcov hdeg
  by_contra hlt
  have hle : F.card ≤ 5 := by omega
  have hmul := Nat.mul_le_mul_right (8 * m - 1) hle
  omega

theorem lb_t6_step5 {α ι : Type*} [DecidableEq α] [DecidableEq ι] {m : ℕ} (hm : 1 ≤ m)
    {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 10 * m) (hcov : IsCovering V (8 * m) 5 F B) : 8 ≤ F.card := by
  have hdeg : ∀ p ∈ V, 6 ≤ (F.filter fun j => p ∈ B j).card := by
    intro p hp
    have hl := link_covering hcov hp
    have hVp : (V.erase p).card = 10 * m - 1 := by rw [Finset.card_erase_of_mem hp, hV]
    exact lb_t6_step4 hm hVp (by simpa using hl)
  have h := schonheim_step hcov hdeg
  by_contra hlt
  have hle : F.card ≤ 7 := by omega
  have hmul := Nat.mul_le_mul_right (8 * m) hle
  omega

theorem point_deg_ge_8_t6 {α ι : Type*} [DecidableEq α] [DecidableEq ι] {m : ℕ} (hm : 1 ≤ m)
    {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 10 * m + 1) (hcov : IsCovering V (8 * m + 1) 6 F B) :
    ∀ p ∈ V, 8 ≤ (F.filter fun j => p ∈ B j).card := by
  intro p hp
  have hl := link_covering hcov hp
  have hVp : (V.erase p).card = 10 * m := by rw [Finset.card_erase_of_mem hp, hV]; omega
  exact lb_t6_step5 hm hVp (by simpa using hl)

theorem exists_deg_8_t6 {α ι : Type*} [DecidableEq α] [DecidableEq ι] {m : ℕ} (hm : 1 ≤ m)
    {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 10 * m + 1) (hF : F.card = 10) (hcov : IsCovering V (8 * m + 1) 6 F B) :
    ∃ p ∈ V, (F.filter fun j => p ∈ B j).card = 8 := by
  refine exists_exact_deg hcov (point_deg_ge_8_t6 hm hV hcov) ?_
  rw [hF, hV]; omega

/-! ## Step 2: Main Theorem `C(10m + 1, 8m + 1, 6) ≥ 11` for all `m ≥ 2` -/

set_option maxHeartbeats 800000 in
theorem no_covering_10_t6_exact {α : Type*} [DecidableEq α] {m : ℕ} (hm : 2 ≤ m)
    {V : Finset α} (hV : V.card = 10 * m + 1)
    (B : Fin 10 → Finset α) (hcov : IsCovering V (8 * m + 1) 6 univ B) : False := by
  classical
  have hdeg8 := point_deg_ge_8_t6 (by omega) hV hcov
  obtain ⟨p₀, hp₀V, hp₀_deg⟩ := exists_deg_8_t6 (by omega) hV (by simp) hcov
  let V' : Finset α := V.erase p₀
  have hV' : V'.card = 10 * m := by rw [Finset.card_erase_of_mem hp₀V, hV]; omega
  let Flink : Finset (Fin 10) := univ.filter fun j => p₀ ∈ B j
  let Ffree : Finset (Fin 10) := univ.filter fun j => p₀ ∉ B j
  have hFlink_c : Flink.card = 8 := hp₀_deg
  have hFfree_c : Ffree.card = 2 := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin 10))) (p := fun j => p₀ ∈ B j)
    change Flink.card + Ffree.card = 10 at this; omega
  let eL : Fin 8 ≃ Flink := reindexFinset hFlink_c
  let eF : Fin 2 ≃ Ffree := reindexFinset hFfree_c
  let L : Fin 8 → Finset α := fun j => (B (eL j).1).erase p₀
  let F : Fin 2 → Finset α := fun f => B (eF f).1
  have hlcov_raw := link_covering hcov hp₀V
  have hLcov : IsCovering V' (8 * m) 5 univ L := by
    refine ⟨fun j _ => by simpa [L] using hlcov_raw.1 (eL j).1 (eL j).2, fun S hSV hSc => ?_⟩
    obtain ⟨j, hjF, hjS⟩ := hlcov_raw.2 S hSV hSc
    exact ⟨eL.symm ⟨j, hjF⟩, mem_univ _, by simpa [L] using hjS⟩
  have hdeg_split : ∀ q ∈ V',
      8 ≤ (univ.filter fun j : Fin 8 => q ∈ L j).card + (univ.filter fun f : Fin 2 => q ∈ F f).card := by
    intro q hq
    have hqV : q ∈ V := (Finset.mem_erase.1 hq).2
    have hqp : q ≠ p₀ := (Finset.mem_erase.1 hq).1
    have h8 := hdeg8 q hqV
    have hsplit : (univ.filter fun j : Fin 10 => q ∈ B j).card =
        (univ.filter fun j : Fin 8 => q ∈ L j).card +
        (univ.filter fun f : Fin 2 => q ∈ F f).card := by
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
  have hLdeg : ∀ q ∈ V', 6 ≤ (univ.filter fun j : Fin 8 => q ∈ L j).card := by
    intro q hq
    have hsp := hdeg_split q hq
    have hle2 : (univ.filter fun f : Fin 2 => q ∈ F f).card ≤ 2 :=
      (Finset.card_le_univ _).trans (by simp)
    omega
  obtain ⟨iso, t, u, A_arr, G, hiso_inj, ht_inj, hu_inj, hiso_t, hiso_u, htu_ne,
    hA_arr, hG_prop, hA_disj, hG_disj, hAG_disj, hunion, hA_char, hG0, hG1, hG2, hG3, hG4, hG5⟩ :=
    unique_link_structure (r := 8) (m := m) (by decide) (by omega) V' (by simpa using hV') L
      (by simpa using hLcov) (by simpa using hLdeg)
  let a0 : Fin 8 := iso ⟨0, by decide⟩
  let a1 : Fin 8 := iso ⟨1, by decide⟩
  let A₀ : Finset α := A_arr ⟨0, by decide⟩
  let A₁ : Finset α := A_arr ⟨1, by decide⟩
  have hA0_c : A₀.card = 2 * m := (hA_arr ⟨0, by decide⟩).2
  have hA1_c : A₁.card = 2 * m := (hA_arr ⟨1, by decide⟩).2
  have hA0_sub : A₀ ⊆ V' := (hA_arr ⟨0, by decide⟩).1
  have hA1_sub : A₁ ⊆ V' := (hA_arr ⟨1, by decide⟩).1
  have hA01_disj : Disjoint A₀ A₁ := hA_disj ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  let M : Fin 2 → Finset α := fun f => V' \ F f
  have hM_card : ∀ f : Fin 2, (M f).card = 2 * m - 1 := by
    intro f
    have hFp : p₀ ∉ F f := (Finset.mem_filter.1 (eF f).2).2
    have hFsub : F f ⊆ V' := fun q hq =>
      Finset.mem_erase.2 ⟨fun h => hFp (h ▸ hq), (hcov.1 (eF f).1 (mem_univ _)).1 hq⟩
    have hFcard : (F f).card = 8 * m + 1 := (hcov.1 (eF f).1 (mem_univ _)).2
    rw [Finset.card_sdiff_of_subset hFsub, hV', hFcard]; omega
  -- Every q ∈ G g has link degree 6, hence lies in both free blocks => M f ⊆ A₀ ∪ A₁
  have hM_sub : ∀ f : Fin 2, M f ⊆ A₀ ∪ A₁ := by
    intro f q hq
    have hqV' : q ∈ V' := (Finset.mem_sdiff.1 hq).1
    have hq_notF : q ∉ F f := (Finset.mem_sdiff.1 hq).2
    rw [← hunion] at hqV'
    rcases Finset.mem_union.1 hqV' with hA | hG
    · obtain ⟨i, _, hqi⟩ := Finset.mem_biUnion.1 hA
      fin_cases i
      · exact Finset.mem_union_left _ hqi
      · exact Finset.mem_union_right _ hqi
    · exfalso
      obtain ⟨g, _, hqg⟩ := Finset.mem_biUnion.1 hG
      have hsp := hdeg_split q (Finset.mem_sdiff.1 hq).1
      have hL6 : (univ.filter fun j : Fin 8 => q ∈ L j).card = 6 := by
        have pair_c : ∀ x y : Fin 8, x ≠ y → ((univ.erase x).erase y).card = 6 := by
          intro x y hne
          rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne.symm, mem_univ _⟩),
              Finset.card_erase_of_mem (mem_univ _)]; simp
        fin_cases g
        · have hEq : (univ.filter fun j : Fin 8 => q ∈ L j) = (univ.erase (t 0)).erase (t 1) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; have := hG0 q hqg j; tauto
          rw [hEq]; exact pair_c _ _ (fun h => by have := ht_inj h; omega)
        · have hEq : (univ.filter fun j : Fin 8 => q ∈ L j) = (univ.erase (t 0)).erase (t 2) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; have := hG1 q hqg j; tauto
          rw [hEq]; exact pair_c _ _ (fun h => by have := ht_inj h; omega)
        · have hEq : (univ.filter fun j : Fin 8 => q ∈ L j) = (univ.erase (t 1)).erase (t 2) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; have := hG2 q hqg j; tauto
          rw [hEq]; exact pair_c _ _ (fun h => by have := ht_inj h; omega)
        · have hEq : (univ.filter fun j : Fin 8 => q ∈ L j) = (univ.erase (u 0)).erase (u 1) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; have := hG3 q hqg j; tauto
          rw [hEq]; exact pair_c _ _ (fun h => by have := hu_inj h; omega)
        · have hEq : (univ.filter fun j : Fin 8 => q ∈ L j) = (univ.erase (u 0)).erase (u 2) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; have := hG4 q hqg j; tauto
          rw [hEq]; exact pair_c _ _ (fun h => by have := hu_inj h; omega)
        · have hEq : (univ.filter fun j : Fin 8 => q ∈ L j) = (univ.erase (u 1)).erase (u 2) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; have := hG5 q hqg j; tauto
          rw [hEq]; exact pair_c _ _ (fun h => by have := hu_inj h; omega)
      have hF_le1 : (univ.filter fun i : Fin 2 => q ∈ F i).card ≤ 1 := by
        have hsub : (univ.filter fun i : Fin 2 => q ∈ F i) ⊆ univ.erase f := by
          intro i hi; exact Finset.mem_erase.2 ⟨fun h => hq_notF (h ▸ (Finset.mem_filter.1 hi).2), mem_univ i⟩
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem (mem_univ _)]; simp)
      omega
  -- Every q ∈ A₀ ∪ A₁ has link degree 7, hence lies in ≥ 1 free block => Disjoint (M 0) (M 1)
  have hM_disj : Disjoint (M 0) (M 1) := by
    rw [Finset.disjoint_left]
    intro q h0 h1
    have hq_not0 : q ∉ F 0 := (Finset.mem_sdiff.1 h0).2
    have hq_not1 : q ∉ F 1 := (Finset.mem_sdiff.1 h1).2
    have hsp := hdeg_split q (Finset.mem_sdiff.1 h0).1
    have hL7 : (univ.filter fun j : Fin 8 => q ∈ L j).card = 7 := by
      rcases Finset.mem_union.1 (hM_sub 0 h0) with hA0 | hA1
      · have hEq : (univ.filter fun j : Fin 8 => q ∈ L j) = univ.erase a0 := by
          ext j; simp [hA_char ⟨0, by decide⟩ q hA0 j, a0]
        rw [hEq, Finset.card_erase_of_mem (mem_univ _)]; simp
      · have hEq : (univ.filter fun j : Fin 8 => q ∈ L j) = univ.erase a1 := by
          ext j; simp [hA_char ⟨1, by decide⟩ q hA1 j, a1]
        rw [hEq, Finset.card_erase_of_mem (mem_univ _)]; simp
    have hF0 : (univ.filter fun i : Fin 2 => q ∈ F i).card = 0 := by
      refine Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2 fun i hi => ?_)
      have hqF := (Finset.mem_filter.1 hi).2
      fin_cases i
      · exact hq_not0 hqF
      · exact hq_not1 hqF
    omega
  -- Pick one point each from G 0, G 1, G 3, G 4
  have hG_ne : ∀ g : Fin 6, (G g).Nonempty := fun g =>
    Finset.card_pos.1 (by rw [(hG_prop g).2]; omega)
  obtain ⟨x0, hx0⟩ := hG_ne 0
  obtain ⟨x1, hx1⟩ := hG_ne 1
  obtain ⟨y0, hy0⟩ := hG_ne 3
  obtain ⟨y1, hy1⟩ := hG_ne 4
  -- Any pair (q0 ∈ A₀, q1 ∈ A₁) extends with {x0, x1, y0, y1} to a 6-set uncovered by all 8 link blocks
  have hcross_hit : ∀ q0 ∈ A₀, ∀ q1 ∈ A₁, ∃ f : Fin 2, q0 ∉ M f ∧ q1 ∉ M f := by
    intro q0 hq0 q1 hq1
    have hdisj_pt : ∀ {a b : α} {ga gb : Fin 6}, ga ≠ gb → a ∈ G ga → b ∈ G gb → a ≠ b :=
      fun hne ha hb heq => Finset.disjoint_left.1 (hG_disj _ _ hne) ha (heq ▸ hb)
    have hdisj_AG' : ∀ (i : Fin 2) {q a : α} {g : Fin 6}, q ∈ A_arr i → a ∈ G g → q ≠ a :=
      fun i {_ _} {g} hA ha heq => Finset.disjoint_left.1 (hAG_disj i g) hA (heq ▸ ha)
    have hq01 : q0 ≠ q1 := fun heq => Finset.disjoint_left.1 hA01_disj hq0 (heq ▸ hq1)
    let S : Finset α := {q0, q1, x0, x1, y0, y1}
    have hSc : S.card = 6 := by
      simp [S, hq01,
        hdisj_AG' ⟨0, by decide⟩ hq0 hx0, hdisj_AG' ⟨0, by decide⟩ hq0 hx1,
        hdisj_AG' ⟨0, by decide⟩ hq0 hy0, hdisj_AG' ⟨0, by decide⟩ hq0 hy1,
        hdisj_AG' ⟨1, by decide⟩ hq1 hx0, hdisj_AG' ⟨1, by decide⟩ hq1 hx1,
        hdisj_AG' ⟨1, by decide⟩ hq1 hy0, hdisj_AG' ⟨1, by decide⟩ hq1 hy1,
        hdisj_pt (by decide) hx0 hx1, hdisj_pt (by decide) hx0 hy0, hdisj_pt (by decide) hx0 hy1,
        hdisj_pt (by decide) hx1 hy0, hdisj_pt (by decide) hx1 hy1, hdisj_pt (by decide) hy0 hy1]
    have hSV : S ⊆ V := by
      intro z hz; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (Finset.mem_erase.1 (hA0_sub hq0)).2
      · exact (Finset.mem_erase.1 (hA1_sub hq1)).2
      · exact (Finset.mem_erase.1 ((hG_prop 0).1 hx0)).2
      · exact (Finset.mem_erase.1 ((hG_prop 1).1 hx1)).2
      · exact (Finset.mem_erase.1 ((hG_prop 3).1 hy0)).2
      · exact (Finset.mem_erase.1 ((hG_prop 4).1 hy1)).2
    obtain ⟨j, _, hjS⟩ := hcov.2 S hSV hSc
    by_cases hjp : p₀ ∈ B j
    · exfalso
      let i : Fin 8 := eL.symm ⟨j, Finset.mem_filter.2 ⟨mem_univ _, hjp⟩⟩
      have hBi : ∀ z ∈ V', z ∈ B j → z ∈ L i := fun z hz hzB =>
        Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hz).1, by simpa [i] using hzB⟩
      have hna0 : i ≠ a0 := (hA_char ⟨0, by decide⟩ q0 hq0 i).1 (hBi q0 (hA0_sub hq0) (hjS (by simp [S])))
      have hna1 : i ≠ a1 := (hA_char ⟨1, by decide⟩ q1 hq1 i).1 (hBi q1 (hA1_sub hq1) (hjS (by simp [S])))
      have hx0L := (hG0 x0 hx0 i).1 (hBi x0 ((hG_prop 0).1 hx0) (hjS (by simp [S])))
      have hx1L := (hG1 x1 hx1 i).1 (hBi x1 ((hG_prop 1).1 hx1) (hjS (by simp [S])))
      have hy0L := (hG3 y0 hy0 i).1 (hBi y0 ((hG_prop 3).1 hy0) (hjS (by simp [S])))
      have hy1L := (hG4 y1 hy1 i).1 (hBi y1 ((hG_prop 4).1 hy1) (hjS (by simp [S])))
      have ha01 : a0 ≠ a1 := fun h => by have := hiso_inj h; exact absurd (congrArg Fin.val this) (by decide)
      have ha0t : ∀ k : Fin 3, a0 ≠ t k := hiso_t ⟨0, by decide⟩
      have ha1t : ∀ k : Fin 3, a1 ≠ t k := hiso_t ⟨1, by decide⟩
      have ha0u : ∀ k : Fin 3, a0 ≠ u k := hiso_u ⟨0, by decide⟩
      have ha1u : ∀ k : Fin 3, a1 ≠ u k := hiso_u ⟨1, by decide⟩
      have hcard8 : ({a0, a1, t 0, t 1, t 2, u 0, u 1, u 2} : Finset (Fin 8)).card = 8 := by
        simp [ha01, ha0t, ha1t, ha0u, ha1u, htu_ne,
          show t 0 ≠ t 1 from fun h => by have := ht_inj h; omega,
          show t 0 ≠ t 2 from fun h => by have := ht_inj h; omega,
          show t 1 ≠ t 2 from fun h => by have := ht_inj h; omega,
          show u 0 ≠ u 1 from fun h => by have := hu_inj h; omega,
          show u 0 ≠ u 2 from fun h => by have := hu_inj h; omega,
          show u 1 ≠ u 2 from fun h => by have := hu_inj h; omega]
      have hEqU : ({a0, a1, t 0, t 1, t 2, u 0, u 1, u 2} : Finset (Fin 8)) = univ :=
        Finset.eq_univ_of_card _ (by simpa using hcard8)
      have hi_in : i ∈ ({a0, a1, t 0, t 1, t 2, u 0, u 1, u 2} : Finset (Fin 8)) := by rw [hEqU]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi_in
      rcases hi_in with h | h | h | h | h | h | h | h
      · exact hna0 h
      · exact hna1 h
      · exact hx0L.1 h
      · exact hx0L.2 h
      · exact hx1L.2 h
      · exact hy0L.1 h
      · exact hy0L.2 h
      · exact hy1L.2 h
    · let f : Fin 2 := eF.symm ⟨j, Finset.mem_filter.2 ⟨mem_univ _, hjp⟩⟩
      have hF_eq : F f = B j := by simp [F, f]
      exact ⟨f,
        fun hm => (Finset.mem_sdiff.1 hm).2 (hF_eq.symm ▸ hjS (by simp [S])),
        fun hm => (Finset.mem_sdiff.1 hm).2 (hF_eq.symm ▸ hjS (by simp [S]))⟩
  -- No cross-side misses between M 0 and M 1 => both M 0, M 1 lie inside the same Aᵢ!
  have hno_cross : ∀ (q0 : α) (q1 : α) (f0 f1 : Fin 2),
      f0 ≠ f1 → q0 ∈ A₀ → q1 ∈ A₁ → q0 ∈ M f0 → q1 ∈ M f1 → False := by
    intro q0 q1 f0 f1 hne hq0 hq1 hm0 hm1
    obtain ⟨f, h0, h1⟩ := hcross_hit q0 hq0 q1 hq1
    fin_cases f0 <;> fin_cases f1 <;> fin_cases f <;> simp_all
  have hcontra_side : ∀ (S : Finset α), S.card = 2 * m → M 0 ⊆ S → M 1 ⊆ S → False := by
    intro S hSc h0 h1
    have hu : (M 0 ∪ M 1).card ≤ 2 * m :=
      (Finset.card_le_card (Finset.union_subset h0 h1)).trans (by rw [hSc])
    rw [Finset.card_union_of_disjoint hM_disj, hM_card 0, hM_card 1] at hu
    omega
  obtain ⟨p, hp0⟩ := Finset.card_pos.1 (by rw [hM_card 0]; omega : 0 < (M 0).card)
  rcases Finset.mem_union.1 (hM_sub 0 hp0) with hpA0 | hpA1
  · have h1_sub : M 1 ⊆ A₀ := fun q hq => by
      rcases Finset.mem_union.1 (hM_sub 1 hq) with hA0 | hA1
      · exact hA0
      · exact (hno_cross p q 0 1 (by decide) hpA0 hA1 hp0 hq).elim
    obtain ⟨p', hp1⟩ := Finset.card_pos.1 (by rw [hM_card 1]; omega : 0 < (M 1).card)
    have hp'A0 : p' ∈ A₀ := h1_sub hp1
    have h0_sub : M 0 ⊆ A₀ := fun q hq => by
      rcases Finset.mem_union.1 (hM_sub 0 hq) with hA0 | hA1
      · exact hA0
      · exact (hno_cross p' q 1 0 (by decide) hp'A0 hA1 hp1 hq).elim
    exact hcontra_side A₀ hA0_c h0_sub h1_sub
  · have h1_sub : M 1 ⊆ A₁ := fun q hq => by
      rcases Finset.mem_union.1 (hM_sub 1 hq) with hA0 | hA1
      · exact (hno_cross q p 1 0 (by decide) hA0 hpA1 hq hp0).elim
      · exact hA1
    obtain ⟨p', hp1⟩ := Finset.card_pos.1 (by rw [hM_card 1]; omega : 0 < (M 1).card)
    have hp'A1 : p' ∈ A₁ := h1_sub hp1
    have h0_sub : M 0 ⊆ A₁ := fun q hq => by
      rcases Finset.mem_union.1 (hM_sub 0 hq) with hA0 | hA1
      · exact (hno_cross q p' 0 1 (by decide) hA0 hp'A1 hq hp1).elim
      · exact hA1
    exact hcontra_side A₁ hA1_c h0_sub h1_sub

/-- **Family III Theorem**: For every `m ≥ 2`, `C(10m + 1, 8m + 1, 6) ≥ 11` (beating the
Schönheim bound `10` by `+1`). Sharp at `m = 1` (`C(11, 9, 6) ≤ 10`). -/
theorem covering_lb_11_t6 {α ι : Type*} [DecidableEq α] {m : ℕ} (hm : 2 ≤ m)
    {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 10 * m + 1) (hcov : IsCovering V (8 * m + 1) 6 F B) : 11 ≤ F.card := by
  by_contra hlt
  obtain ⟨B', hcov'⟩ := pad_covering hcov (by decide) (by omega) (by omega : F.card ≤ 10)
  exact no_covering_10_t6_exact hm hV B' hcov'

theorem C21_17_6_ge_11 {α ι : Type*} [DecidableEq α] {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 21) (hcov : IsCovering V 17 6 F B) : 11 ≤ F.card :=
  covering_lb_11_t6 (m := 2) (by decide) hV hcov

theorem C31_25_6_ge_11 {α ι : Type*} [DecidableEq α] {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 31) (hcov : IsCovering V 25 6 F B) : 11 ≤ F.card :=
  covering_lb_11_t6 (m := 3) (by decide) hV hcov

theorem C41_33_6_ge_11 {α ι : Type*} [DecidableEq α] {V : Finset α} {F : Finset ι} {B : ι → Finset α}
    (hV : V.card = 41) (hcov : IsCovering V 33 6 F B) : 11 ≤ F.card :=
  covering_lb_11_t6 (m := 4) (by decide) hV hcov

end CoveringDesign.Families
