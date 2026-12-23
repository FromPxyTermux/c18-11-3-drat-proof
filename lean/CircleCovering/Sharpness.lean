/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.Data.ZMod.Basic

/-!
# Sharpness of the `1/4` Threshold and Kravitz-Set Lower Bound

We prove that the measure threshold `μ(A) > T / 4` in the Ju–Varga circle covering theorem is
sharp for every sign choice, using the open quarter-arc `openQuarterArc T = (0, T / 4) ⊆ AddCircle T`,
and we also formalize the matching discrete lower bound for Kravitz sets in `ZMod p`.

## Main results

* `AddCircle.volume_openQuarterArc`: `volume (openQuarterArc T) = ENNReal.ofReal T / 4`.
* `AddCircle.openQuarterArc_misses_half`: for `A = openQuarterArc T`, `T / 2 ∉ A + A - 2A`.
* `AddCircle.openQuarterArc_add_add_two_misses_zero`: `0 ∉ A + A + 2A`.
* `AddCircle.openQuarterArc_sub_add_two_misses_three_quarters`: `3T / 4 ∉ A - A + 2A`.
* `kravitz_zmod_lower_bound`: for every `p ≥ 3`, there is `A : Finset (ZMod p)` with
  `A.card = (p + 1) / 4` such that `A + A - 2A ≠ ZMod p`.
-/

public section

open Set MeasureTheory
open scoped ENNReal Pointwise

namespace AddCircle

variable (T : ℝ) [hT : Fact (0 < T)]

/-- The open quarter-arc `(0, T / 4)` in `AddCircle T`. -/
noncomputable def openQuarterArc : Set (AddCircle T) :=
  ((↑) : ℝ → AddCircle T) '' Set.Ioo 0 (T / 4)

private lemma openQuarterArc_preimage_inter :
    ((↑) : ℝ → AddCircle T) ⁻¹' openQuarterArc T ∩ Set.Ioc 0 (0 + T) = Set.Ioo 0 (T / 4) := by
  have hT0 : 0 < T := hT.out
  ext x; constructor
  · rintro ⟨⟨y, hy, hxy⟩, hx⟩
    have hy_mem : y ∈ Set.Ioc 0 (0 + T) := ⟨hy.1, by linarith [hy.2]⟩
    have hyeq : y = x := by
      have h := (AddCircle.coe_eq_coe_iff_of_mem_Ioc hy_mem hx).mp hxy
      exact h
    rwa [← hyeq]
  · intro hx
    exact ⟨⟨x, hx, rfl⟩, ⟨hx.1, by linarith [hx.2]⟩⟩

theorem measurableSet_openQuarterArc : MeasurableSet (openQuarterArc T) := by
  have hT0 : 0 < T := hT.out
  have hpre : openQuarterArc T =
      (AddCircle.equivIoc T 0) ⁻¹' (Subtype.val ⁻¹' Set.Ioo 0 (T / 4)) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy_mem : y ∈ Set.Ioc 0 (0 + T) := ⟨hy.1, by linarith [hy.2]⟩
      change (AddCircle.equivIoc T 0 (y : AddCircle T) : ℝ) ∈ Set.Ioo 0 (T / 4)
      have heq : (AddCircle.equivIoc T 0 (y : AddCircle T) : ℝ) = y := by
        have hcoe : ((AddCircle.equivIoc T 0 (y : AddCircle T) : ℝ) : AddCircle T) = y :=
          AddCircle.coe_equivIoc
        exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc (AddCircle.equivIoc T 0 _).property hy_mem).mp hcoe
      rwa [heq]
    · intro hx
      refine ⟨(AddCircle.equivIoc T 0 x : ℝ), hx, ?_⟩
      exact AddCircle.coe_equivIoc
  rw [hpre]
  exact (measurableSet_Ioo.preimage measurable_subtype_coe).preimage
    (AddCircle.measurableEquivIoc T 0).measurable

theorem volume_openQuarterArc : volume (openQuarterArc T) = ENNReal.ofReal T / 4 := by
  have hT0 : 0 < T := hT.out
  rw [AddCircle.add_projection_respects_measure T 0 (measurableSet_openQuarterArc T),
      openQuarterArc_preimage_inter T, Real.volume_Ioo, sub_zero, ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

private lemma coe_add_sub_two_not_eq {x y z : ℝ} (hx : x ∈ Ioo 0 (T / 4))
    (hy : y ∈ Ioo 0 (T / 4)) (hz : z ∈ Ioo 0 (T / 4)) :
    ((x + y - 2 * z : ℝ) : AddCircle T) ≠ ((T / 2 : ℝ) : AddCircle T) := by
  have hT0 : 0 < T := hT.out
  intro heq
  have hzero : ((x + y - 2 * z - T / 2 : ℝ) : AddCircle T) = 0 := by
    rw [QuotientAddGroup.mk_sub, heq, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at hzero
  obtain ⟨m, hm⟩ := hzero
  have hm_eq : (m : ℝ) * T = x + y - 2 * z - T / 2 := by simpa [zsmul_eq_mul] using hm
  have hlo : -T < x + y - 2 * z - T / 2 := by linarith [hx.1, hy.1, hz.2]
  have hhi : x + y - 2 * z - T / 2 < 0 := by linarith [hx.2, hy.2, hz.1]
  have hm_gt : (-1 : ℝ) < (m : ℝ) := by
    have : (-1 : ℝ) * T < (m : ℝ) * T := by linarith
    exact lt_of_mul_lt_mul_right this hT0.le
  have hm_lt : (m : ℝ) < 0 := by
    have : (m : ℝ) * T < 0 * T := by linarith
    exact lt_of_mul_lt_mul_right this hT0.le
  have hm_gt' : (-1 : ℤ) < m := by exact_mod_cast hm_gt
  have hm_lt' : m < 0 := by exact_mod_cast hm_lt
  omega

/-- Sharpness of the `T / 4` threshold for `A + A - 2A`:
`openQuarterArc T` has measure `T / 4`, yet misses `T / 2`. -/
theorem openQuarterArc_misses_half :
    ∀ a ∈ openQuarterArc T, ∀ b ∈ openQuarterArc T, ∀ c ∈ openQuarterArc T,
      a + b - (2 : ℤ) • c ≠ ((T / 2 : ℝ) : AddCircle T) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
  have h : (x : AddCircle T) + (y : AddCircle T) - (2 : ℤ) • (z : AddCircle T) =
      ((x + y - 2 * z : ℝ) : AddCircle T) := by
    rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_sub,
        zsmul_eq_mul]
    norm_num
  rw [h]
  exact coe_add_sub_two_not_eq T hx hy hz

theorem openQuarterArc_add_add_two_misses_zero :
    ∀ a ∈ openQuarterArc T, ∀ b ∈ openQuarterArc T, ∀ c ∈ openQuarterArc T,
      a + b + (2 : ℤ) • c ≠ (0 : AddCircle T) := by
  have hT0 : 0 < T := hT.out
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ heq
  have h : (x : AddCircle T) + (y : AddCircle T) + (2 : ℤ) • (z : AddCircle T) =
      ((x + y + 2 * z : ℝ) : AddCircle T) := by
    rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_add,
        zsmul_eq_mul]
    norm_num
  rw [h, AddCircle.coe_eq_zero_iff] at heq
  obtain ⟨m, hm⟩ := heq
  have hm_eq : (m : ℝ) * T = x + y + 2 * z := by simpa [zsmul_eq_mul] using hm
  have hlo : 0 < x + y + 2 * z := by linarith [hx.1, hy.1, hz.1]
  have hhi : x + y + 2 * z < T := by linarith [hx.2, hy.2, hz.2]
  have hm_gt : (0 : ℝ) < (m : ℝ) := lt_of_mul_lt_mul_right (by linarith : 0 * T < (m : ℝ) * T) hT0.le
  have hm_lt : (m : ℝ) < 1 := lt_of_mul_lt_mul_right (by linarith : (m : ℝ) * T < 1 * T) hT0.le
  have hm_gt' : (0 : ℤ) < m := by exact_mod_cast hm_gt
  have hm_lt' : m < 1 := by exact_mod_cast hm_lt
  omega

theorem openQuarterArc_sub_add_two_misses_three_quarters :
    ∀ a ∈ openQuarterArc T, ∀ b ∈ openQuarterArc T, ∀ c ∈ openQuarterArc T,
      a - b + (2 : ℤ) • c ≠ ((3 * T / 4 : ℝ) : AddCircle T) := by
  have hT0 : 0 < T := hT.out
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ heq
  have h : (x : AddCircle T) - (y : AddCircle T) + (2 : ℤ) • (z : AddCircle T) -
      ((3 * T / 4 : ℝ) : AddCircle T) = ((x - y + 2 * z - 3 * T / 4 : ℝ) : AddCircle T) := by
    rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_add,
        ← QuotientAddGroup.mk_sub, zsmul_eq_mul]
    norm_num
  have hzero : ((x - y + 2 * z - 3 * T / 4 : ℝ) : AddCircle T) = 0 := by
    rw [← h, heq, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at hzero
  obtain ⟨m, hm⟩ := hzero
  have hm_eq : (m : ℝ) * T = x - y + 2 * z - 3 * T / 4 := by simpa [zsmul_eq_mul] using hm
  have hlo : -T < x - y + 2 * z - 3 * T / 4 := by linarith [hx.1, hy.2, hz.1]
  have hhi : x - y + 2 * z - 3 * T / 4 < 0 := by linarith [hx.2, hy.1, hz.2]
  have hm_gt : (-1 : ℝ) < (m : ℝ) := lt_of_mul_lt_mul_right (by linarith : (-1 : ℝ) * T < (m : ℝ) * T) hT0.le
  have hm_lt : (m : ℝ) < 0 := lt_of_mul_lt_mul_right (by linarith : (m : ℝ) * T < 0 * T) hT0.le
  have hm_gt' : (-1 : ℤ) < m := by exact_mod_cast hm_gt
  have hm_lt' : m < 0 := by exact_mod_cast hm_lt
  omega

end AddCircle

/-- Matching discrete lower bound for Kravitz sets in `ZMod p`: for every `p ≥ 3`,
`A = {0, 1, ..., ⌊(p + 1) / 4⌋ - 1}` has cardinality `(p + 1) / 4` and `A + A - 2A` misses
`2 * ((p + 1) / 4) - 1`. -/
theorem kravitz_zmod_lower_bound {p : ℕ} (hp : 3 ≤ p) :
    ∃ (A : Finset (ZMod p)), A.card = (p + 1) / 4 ∧
      ∃ t : ZMod p, ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + b - 2 * c ≠ t := by
  set m : ℕ := (p + 1) / 4
  have hm_pos : 1 ≤ m := by omega
  have hm_bound : 4 * m - 3 < p := by omega
  have : NeZero p := ⟨by omega⟩
  let A : Finset (ZMod p) := (Finset.range m).image (fun i : ℕ => (i : ZMod p))
  have hinj : Set.InjOn (fun i : ℕ => (i : ZMod p)) (Finset.range m : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, mem_Iio] at hi hj
    have hi_lt : i < p := by omega
    have hj_lt : j < p := by omega
    have hval := congrArg ZMod.val hij
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] using hval
  have hcard : A.card = m := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  refine ⟨A, hcard, ((2 * m - 1 : ℕ) : ZMod p), ?_⟩
  intro a ha b hb c hc heq
  obtain ⟨ia, hia, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨ib, hib, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨ic, hic, rfl⟩ := Finset.mem_image.mp hc
  rw [Finset.mem_range] at hia hib hic
  have hzero : (((ia : ℤ) + (ib : ℤ) - 2 * (ic : ℤ) - ((2 * m - 1 : ℕ) : ℤ) : ℤ) : ZMod p) = 0 := by
    push_cast
    exact sub_eq_zero.mpr heq
  have hdvd : (p : ℤ) ∣ ((ia : ℤ) + (ib : ℤ) - 2 * (ic : ℤ) - ((2 * m - 1 : ℕ) : ℤ)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hzero
  obtain ⟨q, hq⟩ := hdvd
  have hlo : -(p : ℤ) < (ia : ℤ) + (ib : ℤ) - 2 * (ic : ℤ) - ((2 * m - 1 : ℕ) : ℤ) := by omega
  have hhi : (ia : ℤ) + (ib : ℤ) - 2 * (ic : ℤ) - ((2 * m - 1 : ℕ) : ℤ) < 0 := by omega
  have hq_gt : -1 < q := by nlinarith
  have hq_lt : q < 0 := by nlinarith
  omega

namespace AddCircle

variable (T : ℝ) [hT : Fact (0 < T)]

/-- The open arc `(0, T / (r + 2))` in `AddCircle T`, witnessing sharpness of the
`T / (r + 2)` threshold in the `r`-fold circle covering theorem. -/
noncomputable def openArc (r : ℕ) : Set (AddCircle T) :=
  ((↑) : ℝ → AddCircle T) '' Set.Ioo 0 (T / ((r + 2 : ℕ) : ℝ))

private lemma openArc_preimage_inter (r : ℕ) :
    ((↑) : ℝ → AddCircle T) ⁻¹' openArc T r ∩ Set.Ioc 0 (0 + T) =
      Set.Ioo 0 (T / ((r + 2 : ℕ) : ℝ)) := by
  have hT0 : 0 < T := hT.out
  have hdiv_le : T / ((r + 2 : ℕ) : ℝ) ≤ T :=
    div_le_self hT0.le (by exact_mod_cast (by omega : 1 ≤ r + 2))
  ext x; constructor
  · rintro ⟨⟨y, hy, hxy⟩, hx⟩
    have hy_mem : y ∈ Set.Ioc 0 (0 + T) := ⟨hy.1, by linarith [hy.2]⟩
    have hyeq : y = x := (AddCircle.coe_eq_coe_iff_of_mem_Ioc hy_mem hx).mp hxy
    rwa [← hyeq]
  · intro hx
    exact ⟨⟨x, hx, rfl⟩, ⟨hx.1, by linarith [hx.2]⟩⟩

theorem measurableSet_openArc (r : ℕ) : MeasurableSet (openArc T r) := by
  have hT0 : 0 < T := hT.out
  have hdiv_le : T / ((r + 2 : ℕ) : ℝ) ≤ T :=
    div_le_self hT0.le (by exact_mod_cast (by omega : 1 ≤ r + 2))
  have hpre : openArc T r =
      (AddCircle.equivIoc T 0) ⁻¹' (Subtype.val ⁻¹' Set.Ioo 0 (T / ((r + 2 : ℕ) : ℝ))) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩
      have hy_mem : y ∈ Set.Ioc 0 (0 + T) := ⟨hy.1, by linarith [hy.2]⟩
      change (AddCircle.equivIoc T 0 (y : AddCircle T) : ℝ) ∈ Set.Ioo 0 (T / ((r + 2 : ℕ) : ℝ))
      have heq : (AddCircle.equivIoc T 0 (y : AddCircle T) : ℝ) = y := by
        have hcoe : ((AddCircle.equivIoc T 0 (y : AddCircle T) : ℝ) : AddCircle T) = y :=
          AddCircle.coe_equivIoc
        exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc (AddCircle.equivIoc T 0 _).property hy_mem).mp hcoe
      rwa [heq]
    · intro hx
      exact ⟨(AddCircle.equivIoc T 0 x : ℝ), hx, AddCircle.coe_equivIoc⟩
  rw [hpre]
  exact (measurableSet_Ioo.preimage measurable_subtype_coe).preimage
    (AddCircle.measurableEquivIoc T 0).measurable

theorem volume_openArc (r : ℕ) :
    volume (openArc T r) = ENNReal.ofReal T / ((r + 2 : ℕ) : ℝ≥0∞) := by
  have hpos : (0 : ℝ) < ((r + 2 : ℕ) : ℝ) := by positivity
  rw [AddCircle.add_projection_respects_measure T 0 (measurableSet_openArc T r),
      openArc_preimage_inter T r, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_natCast]

/-- Sharpness of the `T / (r + 2)` threshold for `r`-fold sum-difference covering `A + ... + A - 2A`. -/
theorem openArc_rfold_sub_two_misses (r : ℕ) (hr : 1 ≤ r) :
    ∀ (a : Fin r → AddCircle T), (∀ j, a j ∈ openArc T r) →
      ∀ c ∈ openArc T r,
        (∑ j : Fin r, a j) - (2 : ℤ) • c ≠
          (((r : ℝ) * T / ((r + 2 : ℕ) : ℝ) : ℝ) : AddCircle T) := by
  have hT0 : 0 < T := hT.out
  have hden_pos : (0 : ℝ) < ((r + 2 : ℕ) : ℝ) := by positivity
  intro a ha c hc heq
  choose x hx hxa using ha
  obtain ⟨z, hz, rfl⟩ := hc
  have hsum_coe : (∑ j : Fin r, a j) = ((∑ j : Fin r, x j : ℝ) : AddCircle T) := by
    have : (fun j : Fin r => a j) = (fun j : Fin r => (x j : AddCircle T)) := by
      ext j; exact (hxa j).symm
    rw [this]
    exact (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples T)) x Finset.univ).symm
  have hzero : (((∑ j : Fin r, x j) - 2 * z - (r : ℝ) * T / ((r + 2 : ℕ) : ℝ) : ℝ) :
      AddCircle T) = 0 := by
    have h1 : (((∑ j : Fin r, x j) - 2 * z : ℝ) : AddCircle T) =
        (((r : ℝ) * T / ((r + 2 : ℕ) : ℝ) : ℝ) : AddCircle T) := by
      rw [← heq, hsum_coe, QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
      norm_num
    rw [QuotientAddGroup.mk_sub, h1, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at hzero
  obtain ⟨m, hm⟩ := hzero
  have hm_eq : (m : ℝ) * T = (∑ j : Fin r, x j) - 2 * z - (r : ℝ) * T / ((r + 2 : ℕ) : ℝ) := by
    simpa [zsmul_eq_mul] using hm
  have hsum_gt : 0 < ∑ j : Fin r, x j := by
    have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact Finset.sum_pos (fun j _ => (hx j).1) hne
  have hsum_lt : ∑ j : Fin r, x j < (r : ℝ) * (T / ((r + 2 : ℕ) : ℝ)) := by
    have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    calc ∑ j : Fin r, x j
        < ∑ _j : Fin r, (T / ((r + 2 : ℕ) : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty hne fun j _ => (hx j).2
      _ = (r : ℝ) * (T / ((r + 2 : ℕ) : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmid : (r : ℝ) * (T / ((r + 2 : ℕ) : ℝ)) = (r : ℝ) * T / ((r + 2 : ℕ) : ℝ) := by ring
  have hlo_eq : -((r + 2 : ℕ) : ℝ) * (T / ((r + 2 : ℕ) : ℝ)) = -T := by
    field_simp [hden_pos.ne']
  have hlo : -T < (∑ j : Fin r, x j) - 2 * z - (r : ℝ) * T / ((r + 2 : ℕ) : ℝ) := by
    have hcast : ((r + 2 : ℕ) : ℝ) = (r : ℝ) + 2 := by push_cast; ring
    have h1 : -T = -(2 * (T / ((r + 2 : ℕ) : ℝ))) - (r : ℝ) * T / ((r + 2 : ℕ) : ℝ) := by
      rw [← hlo_eq, hcast]; ring
    linarith [hz.2, hsum_gt, h1]
  have hhi : (∑ j : Fin r, x j) - 2 * z - (r : ℝ) * T / ((r + 2 : ℕ) : ℝ) < 0 := by
    linarith [hz.1, hsum_lt, hmid]
  have hm_gt : (-1 : ℝ) < (m : ℝ) :=
    lt_of_mul_lt_mul_right (by linarith : (-1 : ℝ) * T < (m : ℝ) * T) hT0.le
  have hm_lt : (m : ℝ) < 0 :=
    lt_of_mul_lt_mul_right (by linarith : (m : ℝ) * T < 0 * T) hT0.le
  have hm_gt' : (-1 : ℤ) < m := by exact_mod_cast hm_gt
  have hm_lt' : m < 0 := by exact_mod_cast hm_lt
  omega

/-- Sharpness of the `T / (r + 2)` threshold for `r`-fold sum covering `A + ... + A + 2A`. -/
theorem openArc_rfold_add_two_misses_zero (r : ℕ) (hr : 1 ≤ r) :
    ∀ (a : Fin r → AddCircle T), (∀ j, a j ∈ openArc T r) →
      ∀ c ∈ openArc T r,
        (∑ j : Fin r, a j) + (2 : ℤ) • c ≠ (0 : AddCircle T) := by
  have hT0 : 0 < T := hT.out
  have hden_pos : (0 : ℝ) < ((r + 2 : ℕ) : ℝ) := by positivity
  intro a ha c hc heq
  choose x hx hxa using ha
  obtain ⟨z, hz, rfl⟩ := hc
  have hsum_coe : (∑ j : Fin r, a j) = ((∑ j : Fin r, x j : ℝ) : AddCircle T) := by
    have : (fun j : Fin r => a j) = (fun j : Fin r => (x j : AddCircle T)) := by
      ext j; exact (hxa j).symm
    rw [this]
    exact (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples T)) x Finset.univ).symm
  have hzero : (((∑ j : Fin r, x j) + 2 * z : ℝ) : AddCircle T) = 0 := by
    rw [← heq, hsum_coe, QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
    norm_num
  rw [AddCircle.coe_eq_zero_iff] at hzero
  obtain ⟨m, hm⟩ := hzero
  have hm_eq : (m : ℝ) * T = (∑ j : Fin r, x j) + 2 * z := by
    simpa [zsmul_eq_mul] using hm
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsum_gt : 0 < ∑ j : Fin r, x j := Finset.sum_pos (fun j _ => (hx j).1) hne
  have hsum_lt : ∑ j : Fin r, x j < (r : ℝ) * (T / ((r + 2 : ℕ) : ℝ)) := by
    calc ∑ j : Fin r, x j
        < ∑ _j : Fin r, (T / ((r + 2 : ℕ) : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty hne fun j _ => (hx j).2
      _ = (r : ℝ) * (T / ((r + 2 : ℕ) : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hhi_eq : (r : ℝ) * (T / ((r + 2 : ℕ) : ℝ)) + 2 * (T / ((r + 2 : ℕ) : ℝ)) = T := by
    have hcast : ((r + 2 : ℕ) : ℝ) = (r : ℝ) + 2 := by push_cast; ring
    field_simp [hden_pos.ne']
    linarith
  have hlo : 0 < (∑ j : Fin r, x j) + 2 * z := by linarith [hz.1, hsum_gt]
  have hhi : (∑ j : Fin r, x j) + 2 * z < T := by linarith [hz.2, hsum_lt, hhi_eq]
  have hm_gt : (0 : ℝ) < (m : ℝ) :=
    lt_of_mul_lt_mul_right (by linarith : 0 * T < (m : ℝ) * T) hT0.le
  have hm_lt : (m : ℝ) < 1 :=
    lt_of_mul_lt_mul_right (by linarith : (m : ℝ) * T < 1 * T) hT0.le
  have hm_gt' : (0 : ℤ) < m := by exact_mod_cast hm_gt
  have hm_lt' : m < 1 := by exact_mod_cast hm_lt
  omega

end AddCircle

/-- Matching discrete lower bound for `r`-fold Kravitz sets in `ZMod p`:
for `r ≥ 1` and `p ≥ 2`, `A = {0, 1, ..., ⌊(p + r) / (r + 2)⌋ - 1}` has size `(p + r) / (r + 2)`
and `(∑ j : Fin r, a j) - 2 * c` misses `r * (m - 1) + 1`. -/
theorem kravitz_rfold_zmod_lower_bound {r p : ℕ} (hr : 1 ≤ r) (hp : 2 ≤ p) :
    ∃ (A : Finset (ZMod p)), A.card = (p + r) / (r + 2) ∧
      ∃ t : ZMod p, ∀ (a : Fin r → ZMod p), (∀ j, a j ∈ A) →
        ∀ c ∈ A, (∑ j : Fin r, a j) - 2 * c ≠ t := by
  set m : ℕ := (p + r) / (r + 2)
  have hm_pos : 1 ≤ m := by
    have : r + 2 ≤ p + r := by omega
    exact Nat.div_pos this (by omega)
  have hm_mul_le : (r + 2) * m ≤ p + r := Nat.mul_div_le (p + r) (r + 2)
  have hm_lt_p : m ≤ p := by nlinarith
  have hm_span : (r + 2) * (m - 1) + 2 ≤ p := by
    have h1 : (r + 2) * (m - 1) + (r + 2) = (r + 2) * m := by
      calc (r + 2) * (m - 1) + (r + 2)
          = (r + 2) * ((m - 1) + 1) := by ring
        _ = (r + 2) * m := by rw [Nat.sub_add_cancel hm_pos]
    omega
  have : NeZero p := ⟨by omega⟩
  let A : Finset (ZMod p) := (Finset.range m).image (fun i : ℕ => (i : ZMod p))
  have hinj : Set.InjOn (fun i : ℕ => (i : ZMod p)) (Finset.range m : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, mem_Iio] at hi hj
    have hi_lt : i < p := by omega
    have hj_lt : j < p := by omega
    have hval := congrArg ZMod.val hij
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] using hval
  have hcard : A.card = m := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  set tNat : ℕ := r * (m - 1) + 1
  refine ⟨A, hcard, (tNat : ZMod p), ?_⟩
  intro a ha c hc heq
  have hchoose : ∀ j : Fin r, ∃ i : ℕ, i < m ∧ (i : ZMod p) = a j := by
    intro j
    obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp (ha j)
    exact ⟨i, Finset.mem_range.mp hi, hij⟩
  choose ia hia hia_eq using hchoose
  obtain ⟨ic, hic, rfl⟩ := Finset.mem_image.mp hc
  rw [Finset.mem_range] at hic
  have hsum_cast : (∑ j : Fin r, a j) = ((∑ j : Fin r, ia j : ℕ) : ZMod p) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ => (hia_eq j).symm
  have hsum_le : ∑ j : Fin r, ia j ≤ r * (m - 1) := by
    calc ∑ j : Fin r, ia j
        ≤ ∑ _j : Fin r, (m - 1) := Finset.sum_le_sum fun j _ => by have := hia j; omega
      _ = r * (m - 1) := by simp
  have hzero : ((((∑ j : Fin r, ia j : ℕ) : ℤ) - 2 * (ic : ℤ) - (tNat : ℤ) : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast, ← hsum_cast]
    push_cast
    exact sub_eq_zero.mpr heq
  have hdvd : (p : ℤ) ∣ (((∑ j : Fin r, ia j : ℕ) : ℤ) - 2 * (ic : ℤ) - (tNat : ℤ)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hzero
  obtain ⟨q, hq⟩ := hdvd
  have ht_eq : (tNat : ℤ) = (r : ℤ) * ((m - 1 : ℕ) : ℤ) + 1 := by
    simp [tNat]
  have hlo : -(p : ℤ) < ((∑ j : Fin r, ia j : ℕ) : ℤ) - 2 * (ic : ℤ) - (tNat : ℤ) := by
    have : (ic : ℤ) ≤ (m - 1 : ℕ) := by exact_mod_cast (by omega : ic ≤ m - 1)
    have hsp : ((r + 2 : ℕ) : ℤ) * ((m - 1 : ℕ) : ℤ) + 2 ≤ (p : ℤ) := by exact_mod_cast hm_span
    push_cast at hsp
    nlinarith
  have hhi : ((∑ j : Fin r, ia j : ℕ) : ℤ) - 2 * (ic : ℤ) - (tNat : ℤ) < 0 := by
    have h1 : ((∑ j : Fin r, ia j : ℕ) : ℤ) ≤ (r : ℤ) * ((m - 1 : ℕ) : ℤ) := by
      exact_mod_cast hsum_le
    omega
  have hq_gt : -1 < q := by nlinarith
  have hq_lt : q < 0 := by nlinarith
  omega
