/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CircleCovering.Raikov
public import CircleCovering.Dilation

/-!
# Ju–Varga Covering Theorem on the Circle and Its Asymmetric General-Dilate Extension

We formalize Dániel Varga's short measurable proof (Dec 22, 2026, `hexagon:2612.05757v1`) of
Muchen Ju's circle covering theorem (`arXiv:2612.13971`), and generalize it simultaneously to:
* arbitrary period `T > 0` on `AddCircle T`,
* two possibly distinct measurable sets `A, B ⊆ AddCircle T` with `volume A + volume B > T / 2`,
* arbitrary sign choices `ε₁, ε₂ ∈ {1, -1}`, and
* arbitrary integer dilate `k : ℤ` with `2 ≤ k.natAbs`.

## Main results

* `AddCircle.generalized_ju_varga_covering`:
  if `A, B ⊆ AddCircle T` are nonempty measurable sets with `ENNReal.ofReal T / 2 < volume A + volume B`,
  `ε₁, ε₂ ∈ {1, -1}`, and `2 ≤ k.natAbs`, then for every `t : AddCircle T` there exist
  `a ∈ A`, `b ∈ B`, `c ∈ A ∪ B` with `ε₁ • a + ε₂ • b + k • c = t`.
* `AddCircle.ju_varga_covering_general_dilate`: single-set version (`volume A > T / 4`).
* `AddCircle.ju_varga_covering_circle`: exact theorem on `AddCircle (1 : ℝ)`
  (`1 / 4 < volume A → A + A - 2A = Set.univ`).
* `AddCircle.ju_varga_add_add_two`, `AddCircle.ju_varga_sub_add_two`,
  `AddCircle.ju_varga_sub_sub_two`: sign variants on `AddCircle T`.
-/

public section

open Set MeasureTheory
open scoped ENNReal Pointwise

namespace AddCircle

variable {T : ℝ} [hT : Fact (0 < T)]

private lemma nonempty_inter_of_measure_add_gt {M R : Set (AddCircle T)}
    (hR : MeasurableSet R)
    (hgt : ENNReal.ofReal T < volume M + volume R) :
    (M ∩ R).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hunion : volume (M ∪ R) = volume M + volume R := by
    have h := measure_union_add_inter (μ := volume) M hR
    rw [hemp, measure_empty, add_zero] at h
    exact h
  have hle : volume (M ∪ R) ≤ ENNReal.ofReal T := by
    calc volume (M ∪ R) ≤ volume (Set.univ : Set (AddCircle T)) := measure_mono (subset_univ _)
      _ = ENNReal.ofReal T := AddCircle.measure_univ T
  rw [hunion] at hle
  exact not_lt_of_ge hle hgt

omit hT in
private lemma unit_smul_sq {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (x : AddCircle T) :
    ε • (ε • x) = x := by
  rcases hε with rfl | rfl <;> simp

private lemma volume_unit_smul_image {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {A : Set (AddCircle T)}
    (hA : MeasurableSet A) :
    volume ((fun y : AddCircle T => ε • y) '' A) = volume A := by
  have hne : ε ≠ 0 := by rcases hε with rfl | rfl <;> decide
  have habs : ε.natAbs = 1 := by rcases hε with rfl | rfl <;> decide
  rw [volume_zsmul_image hne hA, habs]
  simp

private lemma measurableSet_unit_smul_image {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {A : Set (AddCircle T)}
    (hA : MeasurableSet A) :
    MeasurableSet ((fun y : AddCircle T => ε • y) '' A) := by
  have hne : ε ≠ 0 := by rcases hε with rfl | rfl <;> decide
  exact measurableSet_zsmul_image hne hA

private lemma measurableSet_affine_zsmul {m : ℤ} (hm : m ≠ 0) (u : AddCircle T)
    {C : Set (AddCircle T)} (hC : MeasurableSet C) :
    MeasurableSet ((fun c : AddCircle T => u + m • c) '' C) := by
  have heq : (fun c : AddCircle T => u + m • c) '' C =
      (fun z : AddCircle T => z - u) ⁻¹' ((fun c : AddCircle T => m • c) '' C) := by
    ext z; constructor
    · rintro ⟨c, hc, rfl⟩; exact ⟨c, hc, by simp⟩
    · rintro ⟨c, hc, hcm⟩
      refine ⟨c, hc, ?_⟩
      dsimp only at hcm ⊢
      rw [hcm]
      abel
  rw [heq]
  exact (measurableSet_zsmul_image hm hC).preimage (measurable_id.sub measurable_const)

private lemma volume_affine_zsmul {m : ℤ} (hm : m ≠ 0) (u : AddCircle T)
    {C : Set (AddCircle T)} (hC : MeasurableSet C) :
    volume ((fun c : AddCircle T => u + m • c) '' C) =
      volume ((fun c : AddCircle T => m.natAbs • c) '' C) := by
  have heq : (fun c : AddCircle T => u + m • c) '' C =
      u +ᵥ ((fun c : AddCircle T => m • c) '' C) := by
    ext z; constructor
    · rintro ⟨c, hc, rfl⟩; exact ⟨m • c, ⟨c, hc, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨c, hc, rfl⟩, rfl⟩; exact ⟨c, hc, rfl⟩
  rw [heq, measure_vadd, volume_zsmul_image hm hC]

private lemma nonempty_of_volume_pos {S : Set (AddCircle T)} (h : 0 < volume S) : S.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  rw [hemp, measure_empty] at h
  exact lt_irrefl _ h

/-- Pairing-and-pigeonhole lifting lemma: lifts a solution `ε₁ • x + ε₂ • y = n • (t - k • c)`
at level sets `i` and `n + 1 - i` to a genuine solution `ε₁ • a + ε₂ • b + k • c = t`
with `a ∈ A` and `b ∈ B`. -/
theorem lift_pair_of_levelSet {n i : ℕ} (hn : 0 < n) (_hi : 1 ≤ i) (hin : i ≤ n)
    {ε₁ ε₂ k : ℤ} (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    {A B : Set (AddCircle T)} {x y t c : AddCircle T}
    (hx : x ∈ levelSet T n A i) (hy : y ∈ levelSet T n B (n + 1 - i))
    (heq : ε₁ • x + ε₂ • y = (n : ℤ) • (t - k • c)) :
    ∃ a ∈ A, ∃ b ∈ B, ε₁ • a + ε₂ • b + k • c = t := by
  classical
  let a : Fin n → AddCircle T := fun j => nsmulSection T n x + j.val • torsionGen T n
  let b : Fin n → AddCircle T := fun j => ε₂ • (t - k • c - ε₁ • a j)
  have ha_nsmul : ∀ j : Fin n, n • a j = x := by
    intro j
    dsimp [a]
    rw [smul_add, nsmul_nsmulSection hn, smul_comm, nsmul_torsionGen_eq_zero hn, smul_zero, add_zero]
  have hb_eq : ∀ j : Fin n, ε₁ • a j + ε₂ • b j + k • c = t := by
    intro j
    dsimp [b]
    rw [unit_smul_sq hε₂]
    abel
  have hb_nsmul : ∀ j : Fin n, n • b j = y := by
    intro j
    have h1 : (n : ℤ) • b j = ε₂ • ((n : ℤ) • (t - k • c) - ε₁ • ((n : ℤ) • a j)) := by
      dsimp [b]
      rw [smul_comm (n : ℤ) ε₂, smul_sub, smul_comm (n : ℤ) ε₁]
    rw [← heq, natCast_zsmul, natCast_zsmul, ha_nsmul j] at h1
    have h2 : ε₁ • x + ε₂ • y - ε₁ • x = ε₂ • y := by abel
    rw [h2, unit_smul_sq hε₂] at h1
    exact h1
  have hhex : ∀ j : Fin n, ∃ r : Fin n, b j = nsmulSection T n y + r.val • torsionGen T n := by
    intro j
    have hdiff : n • (b j - nsmulSection T n y) = 0 := by
      rw [smul_sub, hb_nsmul j, nsmul_nsmulSection hn, sub_self]
    obtain ⟨r, hr⟩ := (nsmul_eq_zero_iff_exists_torsionGen hn _).mp hdiff
    exact ⟨r, by rw [← hr]; abel⟩
  let π : Fin n → Fin n := fun j => (hhex j).choose
  have hπ_spec : ∀ j : Fin n, b j = nsmulSection T n y + (π j).val • torsionGen T n :=
    fun j => (hhex j).choose_spec
  have hπ_inj : Function.Injective π := by
    intro j₁ j₂ h
    have hb12 : b j₁ = b j₂ := by rw [hπ_spec j₁, hπ_spec j₂, h]
    have hs1 : t - k • c - ε₁ • a j₁ = t - k • c - ε₁ • a j₂ := by
      have := congrArg (fun z => ε₂ • z) hb12
      dsimp [b] at this
      rwa [unit_smul_sq hε₂, unit_smul_sq hε₂] at this
    have hs2 : ε₁ • a j₁ = ε₁ • a j₂ := by
      have := congrArg (fun z => t - k • c - z) hs1
      simpa using this
    have ha12 : a j₁ = a j₂ := by
      have := congrArg (fun z => ε₁ • z) hs2
      rwa [unit_smul_sq hε₁, unit_smul_sq hε₁] at this
    dsimp [a] at ha12
    have htg : j₁.val • torsionGen T n = j₂.val • torsionGen T n := add_left_cancel ha12
    exact torsionGen_smul_injective hn htg
  have hπ_bij : Function.Bijective π := Finite.injective_iff_bijective.mp hπ_inj
  let S₁ : Finset (Fin n) := Finset.univ.filter (fun j => a j ∈ A)
  let S₂ : Finset (Fin n) := Finset.univ.filter (fun j => b j ∈ B)
  have hS₁ : i ≤ S₁.card := hx
  have hS₂_eq : S₂.card = fiberCount T n B y := by
    dsimp [S₂, fiberCount]
    refine Finset.card_bij (fun j _ => π j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rwa [← hπ_spec j]
    · intro j₁ _ j₂ _ h; exact hπ_inj h
    · intro r hr
      obtain ⟨j, rfl⟩ := hπ_bij.2 r
      refine ⟨j, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rwa [hπ_spec j]
  have hS₂ : n + 1 - i ≤ S₂.card := by rw [hS₂_eq]; exact hy
  have hcard_inter : 0 < (S₁ ∩ S₂).card := by
    have hsum := Finset.card_union_add_card_inter S₁ S₂
    have hunion_le : (S₁ ∪ S₂).card ≤ n := by
      simpa using (Finset.card_le_univ (S₁ ∪ S₂))
    omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hcard_inter
  rw [Finset.mem_inter] at hj
  have ha_mem : a j ∈ A := (Finset.mem_filter.mp hj.1).2
  have hb_mem : b j ∈ B := (Finset.mem_filter.mp hj.2).2
  exact ⟨a j, ha_mem, b j, hb_mem, hb_eq j⟩

/-- **Generalized Asymmetric Ju–Varga Covering Theorem on `AddCircle T`**.
For any nonempty measurable sets `A, B ⊆ AddCircle T` with `volume A + volume B > T / 2`,
any signs `ε₁, ε₂ ∈ {1, -1}`, and any integer dilate `k : ℤ` with `2 ≤ k.natAbs`,
every target `t ∈ AddCircle T` is representable as `ε₁ • a + ε₂ • b + k • c = t`
with `a ∈ A`, `b ∈ B`, and `c ∈ A ∪ B`. -/
theorem generalized_ju_varga_covering {A B : Set (AddCircle T)}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hsum : ENNReal.ofReal T / 2 < volume A + volume B)
    {ε₁ ε₂ k : ℤ} (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hk : 2 ≤ k.natAbs) (t : AddCircle T) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ A ∪ B, ε₁ • a + ε₂ • b + k • c = t := by
  have hk_ne : k ≠ 0 := by intro h0; rw [h0] at hk; norm_num at hk
  have hT_pos : 0 < ENNReal.ofReal T := ENNReal.ofReal_pos.mpr hT.out
  have hhalf_add : ENNReal.ofReal T / 2 + ENNReal.ofReal T / 2 = ENNReal.ofReal T :=
    ENNReal.add_halves (ENNReal.ofReal T)
  have hhalf_ne_top : ENNReal.ofReal T / 2 ≠ ∞ :=
    ENNReal.div_ne_top ENNReal.ofReal_ne_top (by norm_num)
  have hU_meas : MeasurableSet (A ∪ B) := hA.union hB
  by_cases hbig : ENNReal.ofReal T / 2 ≤ volume (A ∪ B)
  · set E : Set (AddCircle T) := (fun y => ε₁ • y) '' A
    set F : Set (AddCircle T) := (fun y => ε₂ • y) '' B
    have hE_meas : MeasurableSet E := measurableSet_unit_smul_image hε₁ hA
    have hF_meas : MeasurableSet F := measurableSet_unit_smul_image hε₂ hB
    have hE_vol : volume E = volume A := volume_unit_smul_image hε₁ hA
    have hF_vol : volume F = volume B := volume_unit_smul_image hε₂ hB
    obtain ⟨M, hMsub, -, hMvol⟩ :=
      raikov_exists_measurable_subset hE_meas hF_meas (hAne.image _) (hBne.image _)
    have hM_gt : ENNReal.ofReal T / 2 < volume M := by
      refine lt_of_lt_of_le ?_ hMvol
      refine lt_min ?_ (by rw [hE_vol, hF_vol]; exact hsum)
      exact ENNReal.half_lt_self hT_pos.ne' ENNReal.ofReal_ne_top
    set R : Set (AddCircle T) := (fun c => t + (-k) • c) '' (A ∪ B)
    have hR_meas : MeasurableSet R := measurableSet_affine_zsmul (neg_ne_zero.mpr hk_ne) t hU_meas
    have hR_ge : ENNReal.ofReal T / 2 ≤ volume R := by
      rw [volume_affine_zsmul (neg_ne_zero.mpr hk_ne) t hU_meas, Int.natAbs_neg]
      exact hbig.trans (volume_le_volume_nsmul_image (by omega) hU_meas)
    have hgt_T : ENNReal.ofReal T < volume M + volume R := by
      rw [← hhalf_add]
      exact ENNReal.add_lt_add_of_lt_of_le hhalf_ne_top hM_gt hR_ge
    obtain ⟨z, hzM, c, hcU, hcz⟩ := nonempty_inter_of_measure_add_gt hR_meas hgt_T
    obtain ⟨_, ⟨a, haA, rfl⟩, _, ⟨b, hbB, rfl⟩, hzab⟩ := hMsub hzM
    refine ⟨a, haA, b, hbB, c, hcU, ?_⟩
    have h1 : ε₁ • a + ε₂ • b = t + (-k) • c := hzab.trans hcz.symm
    rw [neg_zsmul] at h1
    have := congrArg (fun w => w + k • c) h1
    simpa [sub_eq_add_neg, add_assoc] using this
  · push Not at hbig
    have hU_pos : 0 < volume (A ∪ B) := by
      by_contra h0
      have hU0 : volume (A ∪ B) = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt h0)
      have hA0 : volume A = 0 :=
        nonpos_iff_eq_zero.mp ((measure_mono subset_union_left).trans_eq hU0)
      have hB0 : volume B = 0 :=
        nonpos_iff_eq_zero.mp ((measure_mono subset_union_right).trans_eq hU0)
      rw [hA0, hB0, add_zero] at hsum
      exact not_lt_bot hsum
    obtain ⟨n, hn_pos, hn_lt, hdn_ge⟩ :=
      exists_scale_nsmul_lt_and_le hU_meas hU_pos hbig hk
    have hpair_sum :
        ∑ i ∈ Finset.Icc 1 n,
          (volume (levelSet T n A i) + volume (levelSet T n B (n + 1 - i))) =
        (n : ℝ≥0∞) * (volume A + volume B) := by
      rw [Finset.sum_add_distrib, sum_volume_levelSet hn_pos hA]
      have hrev : ∑ i ∈ Finset.Icc 1 n, volume (levelSet T n B (n + 1 - i)) =
          ∑ i ∈ Finset.Icc 1 n, volume (levelSet T n B i) := by
        refine Finset.sum_bij (fun i _ => n + 1 - i) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
        · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_Icc] at hi₁ hi₂; omega
        · intro j hj
          refine ⟨n + 1 - j, ?_, ?_⟩
          · simp only [Finset.mem_Icc] at hj ⊢; omega
          · simp only [Finset.mem_Icc] at hj; omega
        · intro i _; rfl
      rw [hrev, sum_volume_levelSet hn_pos hB, mul_add]
    have hsum_gt :
        ∑ _i ∈ Finset.Icc 1 n, (ENNReal.ofReal T / 2) <
        ∑ i ∈ Finset.Icc 1 n,
          (volume (levelSet T n A i) + volume (levelSet T n B (n + 1 - i))) := by
      rw [hpair_sum, Finset.sum_const, Nat.card_Icc,
          show n + 1 - 1 = n by omega, nsmul_eq_mul,
          mul_comm (n : ℝ≥0∞), mul_comm (n : ℝ≥0∞)]
      exact ENNReal.mul_lt_mul_left (Nat.cast_ne_zero.mpr hn_pos.ne')
        (ENNReal.natCast_ne_top n) hsum
    obtain ⟨i, hi_mem, hi_gt⟩ := Finset.exists_lt_of_sum_lt hsum_gt
    rw [Finset.mem_Icc] at hi_mem
    have hAi_sub : levelSet T n A i ⊆ (fun y => n • y) '' (A ∪ B) :=
      (levelSet_subset_nsmul_image hn_pos hi_mem.1).trans (image_mono subset_union_left)
    have hBi_sub : levelSet T n B (n + 1 - i) ⊆ (fun y => n • y) '' (A ∪ B) :=
      (levelSet_subset_nsmul_image hn_pos (by omega)).trans (image_mono subset_union_right)
    have hAi_lt : volume (levelSet T n A i) < ENNReal.ofReal T / 2 :=
      lt_of_le_of_lt (measure_mono hAi_sub) hn_lt
    have hBi_lt : volume (levelSet T n B (n + 1 - i)) < ENNReal.ofReal T / 2 :=
      lt_of_le_of_lt (measure_mono hBi_sub) hn_lt
    have hAi_pos : 0 < volume (levelSet T n A i) := by
      by_contra h0
      have hz : volume (levelSet T n A i) = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt h0)
      rw [hz, zero_add] at hi_gt
      exact not_lt_of_ge hBi_lt.le hi_gt
    have hBi_pos : 0 < volume (levelSet T n B (n + 1 - i)) := by
      by_contra h0
      have hz : volume (levelSet T n B (n + 1 - i)) = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt h0)
      rw [hz, add_zero] at hi_gt
      exact not_lt_of_ge hAi_lt.le hi_gt
    set E : Set (AddCircle T) := (fun y => ε₁ • y) '' levelSet T n A i
    set F : Set (AddCircle T) := (fun y => ε₂ • y) '' levelSet T n B (n + 1 - i)
    have hE_meas : MeasurableSet E := measurableSet_unit_smul_image hε₁ (measurableSet_levelSet hA i)
    have hF_meas : MeasurableSet F :=
      measurableSet_unit_smul_image hε₂ (measurableSet_levelSet hB (n + 1 - i))
    have hE_vol : volume E = volume (levelSet T n A i) :=
      volume_unit_smul_image hε₁ (measurableSet_levelSet hA i)
    have hF_vol : volume F = volume (levelSet T n B (n + 1 - i)) :=
      volume_unit_smul_image hε₂ (measurableSet_levelSet hB (n + 1 - i))
    obtain ⟨M, hMsub, -, hMvol⟩ :=
      raikov_exists_measurable_subset hE_meas hF_meas
        ((nonempty_of_volume_pos hAi_pos).image _)
        ((nonempty_of_volume_pos hBi_pos).image _)
    have hM_gt : ENNReal.ofReal T / 2 < volume M := by
      refine lt_of_lt_of_le ?_ hMvol
      refine lt_min ?_ (by rw [hE_vol, hF_vol]; exact hi_gt)
      exact ENNReal.half_lt_self hT_pos.ne' ENNReal.ofReal_ne_top
    set m : ℤ := -((n : ℤ) * k)
    have hm_ne : m ≠ 0 := by
      dsimp [m]
      exact neg_ne_zero.mpr (mul_ne_zero (Int.natCast_ne_zero.mpr hn_pos.ne') hk_ne)
    set R : Set (AddCircle T) := (fun c => (n : ℤ) • t + m • c) '' (A ∪ B)
    have hR_meas : MeasurableSet R := measurableSet_affine_zsmul hm_ne ((n : ℤ) • t) hU_meas
    have hR_ge : ENNReal.ofReal T / 2 ≤ volume R := by
      rw [volume_affine_zsmul hm_ne ((n : ℤ) • t) hU_meas]
      have hm_abs : m.natAbs = k.natAbs * n := by
        dsimp [m]
        rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
      rw [hm_abs]
      exact hdn_ge
    have hgt_T : ENNReal.ofReal T < volume M + volume R := by
      rw [← hhalf_add]
      exact ENNReal.add_lt_add_of_lt_of_le hhalf_ne_top hM_gt hR_ge
    obtain ⟨z, hzM, c, hcU, hcz⟩ := nonempty_inter_of_measure_add_gt hR_meas hgt_T
    obtain ⟨_, ⟨x, hxA, rfl⟩, _, ⟨y, hyB, rfl⟩, hzxy⟩ := hMsub hzM
    have hrel : ε₁ • x + ε₂ • y = (n : ℤ) • (t - k • c) := by
      have h1 : ε₁ • x + ε₂ • y = (n : ℤ) • t + m • c := hzxy.trans hcz.symm
      rw [h1]
      dsimp [m]
      rw [smul_sub, sub_eq_add_neg, neg_zsmul, mul_zsmul]
    obtain ⟨a, haA, b, hbB, habc⟩ :=
      lift_pair_of_levelSet hn_pos hi_mem.1 hi_mem.2 hε₁ hε₂ hxA hyB hrel
    exact ⟨a, haA, b, hbB, c, hcU, habc⟩

/-- Single-set general-dilate covering theorem on `AddCircle T`:
if `volume A > T / 4`, then `ε₁ • A + ε₂ • A + k • A = Set.univ` for all `ε₁, ε₂ ∈ {1, -1}`
and `|k| ≥ 2`. -/
theorem ju_varga_covering_general_dilate {A : Set (AddCircle T)}
    (hA : MeasurableSet A) (hgt : ENNReal.ofReal T / 4 < volume A)
    {ε₁ ε₂ k : ℤ} (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hk : 2 ≤ k.natAbs) (t : AddCircle T) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ε₁ • a + ε₂ • b + k • c = t := by
  have hpos : 0 < volume A := lt_of_le_of_lt bot_le hgt
  have hAne : A.Nonempty := nonempty_of_volume_pos hpos
  have hsum : ENNReal.ofReal T / 2 < volume A + volume A := by
    have h2 : ENNReal.ofReal T / 4 + ENNReal.ofReal T / 4 = ENNReal.ofReal T / 2 := by
      have hT0 : 0 ≤ T := hT.out.le
      rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4),
          ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
          ← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1; ring
    rw [← h2]
    exact ENNReal.add_lt_add hgt hgt
  obtain ⟨a, ha, b, hb, c, hc, heq⟩ :=
    generalized_ju_varga_covering hA hA hAne hAne hsum hε₁ hε₂ hk t
  exact ⟨a, ha, b, hb, c, by simpa using hc, heq⟩

/-- **Ju–Varga Covering Theorem on the Circle** (Ju, `arXiv:2612.13971`; Varga,
`hexagon:2612.05757v1`, Dec 22, 2026):
if `A ⊆ AddCircle (1 : ℝ)` is Lebesgue measurable with `volume A > 1 / 4`, then
`A + A - 2A = Set.univ`. -/
theorem ju_varga_covering_circle {A : Set (AddCircle (1 : ℝ))}
    (hA : MeasurableSet A) (hgt : (1 : ℝ≥0∞) / 4 < volume A) :
    ∀ t : AddCircle (1 : ℝ), ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a + b - (2 : ℤ) • c = t := by
  have hgt' : ENNReal.ofReal (1 : ℝ) / 4 < volume A := by simpa using hgt
  intro t
  obtain ⟨a, ha, b, hb, c, hc, heq⟩ :=
    ju_varga_covering_general_dilate hA hgt' (Or.inl rfl) (Or.inl rfl) (k := -2) (by decide) t
  refine ⟨a, ha, b, hb, c, hc, ?_⟩
  simpa [sub_eq_add_neg, neg_zsmul] using heq

/-- Set-equality form of the Ju–Varga covering theorem on `AddCircle (1 : ℝ)`. -/
theorem ju_varga_covering_circle_eq_univ {A : Set (AddCircle (1 : ℝ))}
    (hA : MeasurableSet A) (hgt : (1 : ℝ≥0∞) / 4 < volume A) :
    A + A - (fun c : AddCircle (1 : ℝ) => (2 : ℤ) • c) '' A = Set.univ := by
  ext t
  simp only [mem_univ, iff_true]
  obtain ⟨a, ha, b, hb, c, hc, heq⟩ := ju_varga_covering_circle hA hgt t
  exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, (2 : ℤ) • c, ⟨c, hc, rfl⟩, heq⟩

/-- Sign variant `A + A + 2A = Set.univ` for measurable `A ⊆ AddCircle T` with `volume A > T / 4`. -/
theorem ju_varga_add_add_two {A : Set (AddCircle T)}
    (hA : MeasurableSet A) (hgt : ENNReal.ofReal T / 4 < volume A) :
    ∀ t : AddCircle T, ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a + b + (2 : ℤ) • c = t := by
  intro t
  obtain ⟨a, ha, b, hb, c, hc, heq⟩ :=
    ju_varga_covering_general_dilate hA hgt (Or.inl rfl) (Or.inl rfl) (k := 2) (by decide) t
  exact ⟨a, ha, b, hb, c, hc, by simpa using heq⟩

/-- Sign variant `A - A + 2A = Set.univ` for measurable `A ⊆ AddCircle T` with `volume A > T / 4`. -/
theorem ju_varga_sub_add_two {A : Set (AddCircle T)}
    (hA : MeasurableSet A) (hgt : ENNReal.ofReal T / 4 < volume A) :
    ∀ t : AddCircle T, ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a - b + (2 : ℤ) • c = t := by
  intro t
  obtain ⟨a, ha, b, hb, c, hc, heq⟩ :=
    ju_varga_covering_general_dilate hA hgt (Or.inl rfl) (Or.inr rfl) (k := 2) (by decide) t
  exact ⟨a, ha, b, hb, c, hc, by simpa [sub_eq_add_neg] using heq⟩

/-- Sign variant `-A - A + 2A = Set.univ` (equivalently `2A - A - A = Set.univ`). -/
theorem ju_varga_sub_sub_two {A : Set (AddCircle T)}
    (hA : MeasurableSet A) (hgt : ENNReal.ofReal T / 4 < volume A) :
    ∀ t : AddCircle T, ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, (2 : ℤ) • c - a - b = t := by
  intro t
  obtain ⟨a, ha, b, hb, c, hc, heq⟩ :=
    ju_varga_covering_general_dilate hA hgt (Or.inr rfl) (Or.inr rfl) (k := 2) (by decide) t
  refine ⟨a, ha, b, hb, c, hc, ?_⟩
  have h1 : -a + -b + (2 : ℤ) • c = t := by simpa using heq
  rw [← h1]; abel

/-- **Sharp `r`-fold Circle Covering Theorem on `AddCircle T`**.
For any `r ≥ 2`, measurable `A ⊆ AddCircle T` with `volume A > T / (r + 2)`, any signs
`ε : Fin r → ℤ` with `ε j ∈ {1, -1}`, and any integer dilate `k : ℤ` with `2 ≤ k.natAbs`,
every target `t ∈ AddCircle T` can be written `(∑ j, ε j • a j) + k • c = t` with
`a j ∈ A` and `c ∈ A`. -/
theorem rfold_circle_covering {r : ℕ} (hr : 2 ≤ r) {A : Set (AddCircle T)}
    (hA : MeasurableSet A) (hgt : ENNReal.ofReal T / ((r + 2 : ℕ) : ℝ≥0∞) < volume A)
    (ε : Fin r → ℤ) (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    {k : ℤ} (hk : 2 ≤ k.natAbs) (t : AddCircle T) :
    ∃ (a : Fin r → AddCircle T), (∀ j, a j ∈ A) ∧
      ∃ c ∈ A, (∑ j : Fin r, ε j • a j) + k • c = t := by
  classical
  have hk_ne : k ≠ 0 := by intro h0; rw [h0] at hk; norm_num at hk
  have hpos : 0 < volume A := lt_of_le_of_lt bot_le hgt
  have hAne : A.Nonempty := nonempty_of_volume_pos hpos
  have hA_fin : volume A ≠ ∞ := measure_ne_top _ _
  have hden0 : ((r + 2 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden_top : ((r + 2 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hT_lt : ENNReal.ofReal T < ((r + 2 : ℕ) : ℝ≥0∞) * volume A := by
    have h := (ENNReal.div_lt_iff (Or.inl hden0) (Or.inl hden_top)).mp hgt
    rwa [mul_comm] at h
  have hsplit_r2 : ((r + 2 : ℕ) : ℝ≥0∞) * volume A =
      (r : ℝ≥0∞) * volume A + 2 * volume A := by
    rw [show ((r + 2 : ℕ) : ℝ≥0∞) = (r : ℝ≥0∞) + 2 by push_cast; ring, add_mul]
  by_cases hbig : ENNReal.ofReal T ≤ (r : ℝ≥0∞) * volume A
  · let E : Fin r → Set (AddCircle T) := fun j => (fun y => ε j • y) '' A
    have hE_meas : ∀ j, MeasurableSet (E j) := fun j => measurableSet_unit_smul_image (hε j) hA
    have hE_ne : ∀ j, (E j).Nonempty := fun j => hAne.image _
    have hE_sum : ∑ j : Fin r, volume (E j) = (r : ℝ≥0∞) * volume A := by
      have : ∀ j : Fin r, volume (E j) = volume A := fun j => volume_unit_smul_image (hε j) hA
      simp_rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    obtain ⟨M, hMsub, -, -, hMvol⟩ := raikov_fin_sum (by omega) E hE_meas hE_ne
    have hM_ge : ENNReal.ofReal T ≤ volume M := by
      rw [hE_sum, min_eq_left hbig] at hMvol; exact hMvol
    set R : Set (AddCircle T) := (fun c => t + (-k) • c) '' A
    have hR_meas : MeasurableSet R := measurableSet_affine_zsmul (neg_ne_zero.mpr hk_ne) t hA
    have hR_pos : 0 < volume R := by
      rw [volume_affine_zsmul (neg_ne_zero.mpr hk_ne) t hA, Int.natAbs_neg]
      exact lt_of_lt_of_le hpos (volume_le_volume_nsmul_image (by omega) hA)
    have hgt_T : ENNReal.ofReal T < volume M + volume R :=
      lt_of_lt_of_le (ENNReal.lt_add_right ENNReal.ofReal_ne_top hR_pos.ne') (by gcongr)
    obtain ⟨z, hzM, c, hcA, hcz⟩ := nonempty_inter_of_measure_add_gt hR_meas hgt_T
    obtain ⟨x, hxE, hsumx⟩ := hMsub hzM
    choose a haA hax using hxE
    refine ⟨a, haA, c, hcA, ?_⟩
    have hsum_eq : (∑ j : Fin r, ε j • a j) = t + (-k) • c := by
      calc (∑ j : Fin r, ε j • a j)
          = ∑ j : Fin r, x j := Finset.sum_congr rfl fun j _ => hax j
        _ = z := hsumx
        _ = t + (-k) • c := hcz.symm
    rw [hsum_eq, neg_zsmul]
    abel
  · push Not at hbig
    set θ : ℝ≥0∞ := 2 * volume A
    have hθ_fin : θ ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hA_fin
    have hA_lt_θ : volume A < θ := by
      dsimp [θ]
      conv_lhs => rw [← one_mul (volume A)]
      exact ENNReal.mul_lt_mul_left hpos.ne' hA_fin (by norm_num)
    have hθ_lt_T : θ < ENNReal.ofReal T := by
      have h2r : (2 : ℝ≥0∞) ≤ (r : ℝ≥0∞) := by exact_mod_cast hr
      exact lt_of_le_of_lt (show θ ≤ (r : ℝ≥0∞) * volume A by dsimp [θ]; gcongr) hbig
    obtain ⟨n, hn_pos, hn_lt, hdn_ge⟩ :=
      exists_scale_nsmul_lt_and_le_of_lt hA hpos hA_lt_θ hθ_lt_T hk
    have hpair_sum :
        ∑ i ∈ Finset.Icc 1 n,
          (volume (levelSet T n A i) + volume (levelSet T n A (n + 1 - i))) =
        (n : ℝ≥0∞) * θ := by
      rw [Finset.sum_add_distrib, sum_volume_levelSet hn_pos hA]
      have hrev : ∑ i ∈ Finset.Icc 1 n, volume (levelSet T n A (n + 1 - i)) =
          ∑ i ∈ Finset.Icc 1 n, volume (levelSet T n A i) := by
        refine Finset.sum_bij (fun i _ => n + 1 - i) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
        · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_Icc] at hi₁ hi₂; omega
        · intro j hj
          refine ⟨n + 1 - j, ?_, ?_⟩
          · simp only [Finset.mem_Icc] at hj ⊢; omega
          · simp only [Finset.mem_Icc] at hj; omega
        · intro i _; rfl
      rw [hrev, sum_volume_levelSet hn_pos hA, ← two_mul, mul_left_comm]
    have hex_i : ∃ i ∈ Finset.Icc 1 n,
        θ ≤ volume (levelSet T n A i) + volume (levelSet T n A (n + 1 - i)) := by
      by_contra hnone
      push Not at hnone
      have hne_Icc : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn_pos⟩⟩
      have hterm_fin : ∀ i ∈ Finset.Icc 1 n,
          volume (levelSet T n A i) + volume (levelSet T n A (n + 1 - i)) ≠ ∞ :=
        fun i _ => ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩
      have hlt_real :
          ∑ i ∈ Finset.Icc 1 n,
            (volume (levelSet T n A i) + volume (levelSet T n A (n + 1 - i))).toReal <
          ∑ _i ∈ Finset.Icc 1 n, θ.toReal :=
        Finset.sum_lt_sum_of_nonempty hne_Icc fun i hi =>
          ENNReal.toReal_strict_mono hθ_fin (hnone i hi)
      rw [← ENNReal.toReal_sum hterm_fin, hpair_sum,
          ENNReal.toReal_mul, ENNReal.toReal_natCast,
          Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul] at hlt_real
      exact lt_irrefl _ hlt_real
    obtain ⟨i, hi_mem, hi_ge⟩ := hex_i
    rw [Finset.mem_Icc] at hi_mem
    have hAi_lt : volume (levelSet T n A i) < θ :=
      lt_of_le_of_lt (measure_mono (levelSet_subset_nsmul_image hn_pos hi_mem.1)) hn_lt
    have hBi_lt : volume (levelSet T n A (n + 1 - i)) < θ :=
      lt_of_le_of_lt (measure_mono (levelSet_subset_nsmul_image hn_pos (by omega))) hn_lt
    have hAi_pos : 0 < volume (levelSet T n A i) := by
      by_contra h0
      have hz : volume (levelSet T n A i) = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt h0)
      rw [hz, zero_add] at hi_ge
      exact not_lt_of_ge hi_ge hBi_lt
    have hBi_pos : 0 < volume (levelSet T n A (n + 1 - i)) := by
      by_contra h0
      have hz : volume (levelSet T n A (n + 1 - i)) = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt h0)
      rw [hz, add_zero] at hi_ge
      exact not_lt_of_ge hi_ge hAi_lt
    let j₀ : Fin r := ⟨0, by omega⟩
    let j₁ : Fin r := ⟨1, by omega⟩
    have hj01 : j₀ ≠ j₁ := by
      intro h; have hval : (0 : ℕ) = 1 := congrArg Fin.val h; exact absurd hval (by decide)
    let tail : Finset (Fin r) := (Finset.univ.erase j₀).erase j₁
    let E : Fin r → Set (AddCircle T) := fun j =>
      if j = j₀ then (fun y => ε j • y) '' levelSet T n A i
      else if j = j₁ then (fun y => ε j • y) '' levelSet T n A (n + 1 - i)
      else (fun y => ε j • y) '' ((fun y => n • y) '' A)
    have hE_meas : ∀ j : Fin r, MeasurableSet (E j) := by
      intro j
      dsimp [E]
      split_ifs
      · exact measurableSet_unit_smul_image (hε j) (measurableSet_levelSet hA i)
      · exact measurableSet_unit_smul_image (hε j) (measurableSet_levelSet hA (n + 1 - i))
      · exact measurableSet_unit_smul_image (hε j) (measurableSet_nsmul_image hn_pos hA)
    have hE_ne : ∀ j : Fin r, (E j).Nonempty := by
      intro j
      dsimp [E]
      split_ifs
      · exact (nonempty_of_volume_pos hAi_pos).image _
      · exact (nonempty_of_volume_pos hBi_pos).image _
      · exact (hAne.image _).image _
    have hE0_vol : volume (E j₀) = volume (levelSet T n A i) := by
      have : E j₀ = (fun y => ε j₀ • y) '' levelSet T n A i := by simp [E]
      rw [this]
      exact volume_unit_smul_image (hε j₀) (measurableSet_levelSet hA i)
    have hE1_vol : volume (E j₁) = volume (levelSet T n A (n + 1 - i)) := by
      have : E j₁ = (fun y => ε j₁ • y) '' levelSet T n A (n + 1 - i) := by
        simp [E, hj01.symm]
      rw [this]
      exact volume_unit_smul_image (hε j₁) (measurableSet_levelSet hA (n + 1 - i))
    have htail_vol : ∀ j ∈ tail, volume A ≤ volume (E j) := by
      intro j hj
      have hj1 : j ≠ j₁ := (Finset.mem_erase.mp hj).1
      have hj0 : j ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have : E j = (fun y => ε j • y) '' ((fun y => n • y) '' A) := by simp [E, hj0, hj1]
      rw [this, volume_unit_smul_image (hε j) (measurableSet_nsmul_image hn_pos hA)]
      exact volume_le_volume_nsmul_image hn_pos hA
    have htail_card : tail.card = r - 2 := by
      dsimp [tail]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hE_sum_ge : (r : ℝ≥0∞) * volume A ≤ ∑ j : Fin r, volume (E j) := by
      have hdecomp : ∑ j : Fin r, volume (E j) =
          volume (E j₀) + volume (E j₁) + ∑ j ∈ tail, volume (E j) := by
        rw [← Finset.add_sum_erase Finset.univ (fun j => volume (E j)) (Finset.mem_univ j₀),
            ← Finset.add_sum_erase (Finset.univ.erase j₀) (fun j => volume (E j))
                (Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j₁⟩),
            add_assoc]
      have htail_sum : ((r - 2 : ℕ) : ℝ≥0∞) * volume A ≤ ∑ j ∈ tail, volume (E j) := by
        calc ((r - 2 : ℕ) : ℝ≥0∞) * volume A
            = ∑ _j ∈ tail, volume A := by rw [Finset.sum_const, htail_card, nsmul_eq_mul]
          _ ≤ ∑ j ∈ tail, volume (E j) := Finset.sum_le_sum htail_vol
      rw [hdecomp, hE0_vol, hE1_vol]
      calc (r : ℝ≥0∞) * volume A
          = 2 * volume A + ((r - 2 : ℕ) : ℝ≥0∞) * volume A := by
            rw [← add_mul]
            congr 1
            have : (2 : ℕ) + (r - 2) = r := by omega
            exact_mod_cast this.symm
        _ ≤ (volume (levelSet T n A i) + volume (levelSet T n A (n + 1 - i))) +
              ∑ j ∈ tail, volume (E j) := add_le_add hi_ge htail_sum
    obtain ⟨M, hMsub, -, -, hMvol⟩ := raikov_fin_sum (by omega) E hE_meas hE_ne
    have hM_ge : (r : ℝ≥0∞) * volume A ≤ volume M := by
      calc (r : ℝ≥0∞) * volume A
          = min (ENNReal.ofReal T) ((r : ℝ≥0∞) * volume A) := (min_eq_right hbig.le).symm
        _ ≤ min (ENNReal.ofReal T) (∑ j : Fin r, volume (E j)) := min_le_min_left _ hE_sum_ge
        _ ≤ volume M := hMvol
    set m : ℤ := -((n : ℤ) * k)
    have hm_ne : m ≠ 0 := by
      dsimp [m]
      exact neg_ne_zero.mpr (mul_ne_zero (Int.natCast_ne_zero.mpr hn_pos.ne') hk_ne)
    set R : Set (AddCircle T) := (fun c => (n : ℤ) • t + m • c) '' A
    have hR_meas : MeasurableSet R := measurableSet_affine_zsmul hm_ne ((n : ℤ) • t) hA
    have hR_ge : θ ≤ volume R := by
      rw [volume_affine_zsmul hm_ne ((n : ℤ) • t) hA]
      have hm_abs : m.natAbs = k.natAbs * n := by
        dsimp [m]
        rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
      rw [hm_abs]
      exact hdn_ge
    have hgt_T : ENNReal.ofReal T < volume M + volume R := by
      calc ENNReal.ofReal T
          < ((r + 2 : ℕ) : ℝ≥0∞) * volume A := hT_lt
        _ = (r : ℝ≥0∞) * volume A + θ := hsplit_r2
        _ ≤ volume M + volume R := add_le_add hM_ge hR_ge
    obtain ⟨z, hzM, c, hcA, hcz⟩ := nonempty_inter_of_measure_add_gt hR_meas hgt_T
    obtain ⟨x, hxE, hsumx⟩ := hMsub hzM
    have hx0_mem : x j₀ ∈ (fun y => ε j₀ • y) '' levelSet T n A i := by
      simpa [E] using hxE j₀
    have hx1_mem : x j₁ ∈ (fun y => ε j₁ • y) '' levelSet T n A (n + 1 - i) := by
      simpa [E, hj01.symm] using hxE j₁
    obtain ⟨x₀, hx₀, hx₀_eq⟩ := hx0_mem
    obtain ⟨y₀, hy₀, hy₀_eq⟩ := hx1_mem
    dsimp only at hx₀_eq hy₀_eq
    have htail_ex : ∀ j ∈ tail, ∃ u ∈ A, ε j • (n • u) = x j := by
      intro j hj
      have hj1 : j ≠ j₁ := (Finset.mem_erase.mp hj).1
      have hj0 : j ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hxj : x j ∈ (fun y => ε j • y) '' ((fun y => n • y) '' A) := by
        simpa [E, hj0, hj1] using hxE j
      obtain ⟨_, ⟨u, huA, rfl⟩, hux⟩ := hxj
      exact ⟨u, huA, hux⟩
    let a_tail : Fin r → AddCircle T := fun j =>
      if h : j ∈ tail then (htail_ex j h).choose else Classical.choice ⟨c⟩
    have ha_tail_mem : ∀ j ∈ tail, a_tail j ∈ A := by
      intro j hj; simp [a_tail, hj, (htail_ex j hj).choose_spec.1]
    have ha_tail_eq : ∀ j ∈ tail, ε j • (n • a_tail j) = x j := by
      intro j hj; simp [a_tail, hj, (htail_ex j hj).choose_spec.2]
    let t' : AddCircle T := t - ∑ j ∈ tail, ε j • a_tail j
    have hsum_decomp : ∑ j : Fin r, x j = x j₀ + x j₁ + ∑ j ∈ tail, x j := by
      rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ j₀),
          ← Finset.add_sum_erase (Finset.univ.erase j₀) x
              (Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j₁⟩),
          add_assoc]
    have htail_nsmul : (n : ℤ) • (∑ j ∈ tail, ε j • a_tail j) = ∑ j ∈ tail, x j := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [smul_comm (n : ℤ) (ε j), natCast_zsmul, ha_tail_eq j hj]
    have hrel : ε j₀ • x₀ + ε j₁ • y₀ = (n : ℤ) • (t' - k • c) := by
      have hz_eq : x j₀ + x j₁ + ∑ j ∈ tail, x j = (n : ℤ) • t + m • c := by
        rw [← hsum_decomp, hsumx, hcz.symm]
      have hmt : (n : ℤ) • t + m • c = (n : ℤ) • (t - k • c) := by
        dsimp [m]; rw [smul_sub, sub_eq_add_neg, neg_zsmul, mul_zsmul]
      rw [hmt] at hz_eq
      rw [hx₀_eq, hy₀_eq]
      dsimp [t']
      have hsub : (n : ℤ) • (t - ∑ j ∈ tail, ε j • a_tail j - k • c) =
          (n : ℤ) • (t - k • c) - (n : ℤ) • (∑ j ∈ tail, ε j • a_tail j) := by
        rw [← smul_sub]
        congr 1; abel
      rw [hsub, htail_nsmul, ← hz_eq]
      abel
    obtain ⟨a₀, ha₀A, a₁, ha₁A, hlift⟩ :=
      lift_pair_of_levelSet hn_pos hi_mem.1 hi_mem.2 (hε j₀) (hε j₁) hx₀ hy₀ hrel
    let a : Fin r → AddCircle T := fun j =>
      if j = j₀ then a₀ else if j = j₁ then a₁ else a_tail j
    refine ⟨a, ?_, c, hcA, ?_⟩
    · intro j
      by_cases hj0 : j = j₀
      · simp [a, hj0, ha₀A]
      · by_cases hj1 : j = j₁
        · subst hj1
          simp [a, hj01.symm, ha₁A]
        · have hmem_tail : j ∈ tail :=
            Finset.mem_erase.mpr ⟨hj1, Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩⟩
          simp [a, hj0, hj1, ha_tail_mem j hmem_tail]
    · have ha_decomp : ∑ j : Fin r, ε j • a j =
          ε j₀ • a₀ + ε j₁ • a₁ + ∑ j ∈ tail, ε j • a_tail j := by
        rw [← Finset.add_sum_erase Finset.univ (fun j => ε j • a j) (Finset.mem_univ j₀),
            ← Finset.add_sum_erase (Finset.univ.erase j₀) (fun j => ε j • a j)
                (Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j₁⟩),
            add_assoc]
        have h0 : ε j₀ • a j₀ = ε j₀ • a₀ := by simp [a]
        have h1 : ε j₁ • a j₁ = ε j₁ • a₁ := by simp [a, hj01.symm]
        have ht : ∑ j ∈ tail, ε j • a j = ∑ j ∈ tail, ε j • a_tail j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj1 : j ≠ j₁ := (Finset.mem_erase.mp hj).1
          have hj0 : j ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [a, hj0, hj1]
        rw [h0, h1, ht]
      rw [ha_decomp]
      dsimp [t'] at hlift
      have := congrArg (fun w => w + ∑ j ∈ tail, ε j • a_tail j) hlift
      rw [sub_add_cancel] at this
      rw [← this]; abel

/-- Unit-circle specialization of `rfold_circle_covering` on `AddCircle (1 : ℝ)`. -/
theorem rfold_circle_covering_unit {r : ℕ} (hr : 2 ≤ r) {A : Set (AddCircle (1 : ℝ))}
    (hA : MeasurableSet A) (hgt : (1 : ℝ≥0∞) / ((r + 2 : ℕ) : ℝ≥0∞) < volume A)
    (ε : Fin r → ℤ) (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    {k : ℤ} (hk : 2 ≤ k.natAbs) (t : AddCircle (1 : ℝ)) :
    ∃ (a : Fin r → AddCircle (1 : ℝ)), (∀ j, a j ∈ A) ∧
      ∃ c ∈ A, (∑ j : Fin r, ε j • a j) + k • c = t :=
  rfold_circle_covering hr hA (by simpa using hgt) ε hε hk t

end AddCircle
