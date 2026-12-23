/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Dynamics.Ergodic.AddCircle
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Dilation Measure, Density Expansion, and Preimage Level Sets on `AddCircle T`

For any period `T > 0` and positive integer `n : ℕ`, we analyze the `n`-fold covering map
`y ↦ n • y` on `AddCircle T` equipped with Haar measure `volume` of total mass `T`:

* Kernel characterization via the canonical generator `torsionGen T n = ↑(1 / n * T)`.
* A measurable right inverse (section) `nsmulSection T n`, proving measurability of
  dilate images `(fun y => n • y) '' A` and `(fun y => k • y) '' A` (`k ≠ 0`).
* Measure preservation of preimages and `volume A ≤ volume ((n • ·) '' A)`.
* Lebesgue density expansion: if `A` is measurable with `0 < volume A`, then
  `volume ((m • ·) '' A) → ENNReal.ofReal T` as `m → ∞`, and hence for any `d ≥ 2` and
  `0 < volume A < T / 2` there exists `n ≥ 1` with `volume (nA) < T / 2 ≤ volume (dnA)`.
* Preimage level sets `levelSet T n A i = {x | i ≤ #{y : n • y = x, y ∈ A}}` and the
  double-counting identity `∑ i ∈ Icc 1 n, volume (levelSet T n A i) = n * volume A`.
-/

public section

open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal NNReal Pointwise Topology

namespace AddCircle

variable {T : ℝ} [hT : Fact (0 < T)]

/-- The canonical generator `T / n` of the `n`-torsion subgroup of `AddCircle T`. -/
noncomputable def torsionGen (T : ℝ) (n : ℕ) : AddCircle T :=
  ↑((1 : ℝ) / (n : ℝ) * T)

theorem addOrderOf_torsionGen {n : ℕ} (hn : 0 < n) :
    addOrderOf (torsionGen T n) = n := by
  dsimp [torsionGen]
  convert addOrderOf_div_of_gcd_eq_one (p := T) (m := 1) hn (Nat.gcd_one_left n)
  norm_num

theorem nsmul_torsionGen_eq_zero {n : ℕ} (hn : 0 < n) :
    n • torsionGen T n = 0 := by
  have h := addOrderOf_nsmul_eq_zero (torsionGen T n)
  rwa [addOrderOf_torsionGen hn] at h

theorem torsionGen_smul_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (fun k : Fin n => k.val • torsionGen T n) := by
  have hord : addOrderOf (torsionGen T n) = n := addOrderOf_torsionGen hn
  intro k₁ k₂ h
  have haux : ∀ a b : Fin n, a.val ≤ b.val →
      a.val • torsionGen T n = b.val • torsionGen T n → a = b := by
    intro a b hab heq
    have hdiff : (b.val - a.val) • torsionGen T n = 0 := by
      have : a.val • torsionGen T n + (b.val - a.val) • torsionGen T n =
          b.val • torsionGen T n := by
        rw [← add_nsmul, Nat.add_sub_cancel' hab]
      rw [heq] at this
      exact add_left_cancel (this.trans (add_zero _).symm)
    have hdvd : addOrderOf (torsionGen T n) ∣ b.val - a.val :=
      addOrderOf_dvd_of_nsmul_eq_zero hdiff
    rw [hord] at hdvd
    have hzero : b.val - a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    exact Fin.ext (by omega)
  rcases le_total k₁.val k₂.val with hle | hle
  · exact haux k₁ k₂ hle h
  · exact (haux k₂ k₁ hle h.symm).symm

/-- Characterization of the kernel of `y ↦ n • y` on `AddCircle T`. -/
theorem nsmul_eq_zero_iff_exists_torsionGen {n : ℕ} (hn : 0 < n) (y : AddCircle T) :
    n • y = 0 ↔ ∃ k : Fin n, y = k.val • torsionGen T n := by
  constructor
  · intro hy
    set r : ℝ := (AddCircle.equivIco T 0 y : ℝ)
    have hr_mem : r ∈ Ico 0 (0 + T) := (AddCircle.equivIco T 0 y).property
    have hr_lo : 0 ≤ r := hr_mem.1
    have hr_hi : r < T := by simpa using hr_mem.2
    have hcoe_y : (r : AddCircle T) = y := AddCircle.coe_equivIco
    have hnr_zero : (((n : ℝ) * r : ℝ) : AddCircle T) = 0 := by
      have h1 : n • (r : AddCircle T) = 0 := by rwa [hcoe_y]
      rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul] at h1
      exact h1
    rw [AddCircle.coe_eq_zero_iff] at hnr_zero
    obtain ⟨m, hm⟩ := hnr_zero
    have hT0 : 0 < T := hT.out
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hm_eq : (m : ℝ) * T = (n : ℝ) * r := by simpa [zsmul_eq_mul] using hm
    have hm_lo : 0 ≤ m := by
      have : (0 : ℝ) ≤ (m : ℝ) * T := by rw [hm_eq]; positivity
      have : (0 : ℝ) ≤ (m : ℝ) := nonneg_of_mul_nonneg_left this hT0
      exact_mod_cast this
    have hm_hi : m < (n : ℤ) := by
      have : (m : ℝ) * T < (n : ℝ) * T := by
        rw [hm_eq]
        exact mul_lt_mul_of_pos_left hr_hi hn_pos
      have : (m : ℝ) < (n : ℝ) := lt_of_mul_lt_mul_right this hT0.le
      exact_mod_cast this
    refine ⟨⟨m.toNat, by omega⟩, ?_⟩
    rw [← hcoe_y]
    dsimp [torsionGen]
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    congr 1
    have hm_cast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hm_lo
    rw [hm_cast]
    field_simp [hn_pos.ne']
    linarith
  · rintro ⟨k, rfl⟩
    rw [smul_comm, nsmul_torsionGen_eq_zero hn, smul_zero]

/-- A measurable right inverse to `y ↦ n • y` on `AddCircle T`. -/
noncomputable def nsmulSection (T : ℝ) [Fact (0 < T)] (n : ℕ) (x : AddCircle T) : AddCircle T :=
  ↑((AddCircle.equivIco T 0 x : ℝ) / (n : ℝ))

theorem measurable_nsmulSection (n : ℕ) : Measurable (nsmulSection T n) :=
  AddCircle.measurable_mk'.comp
    ((measurable_subtype_coe.comp (AddCircle.measurableEquivIco T 0).measurable).div_const (n : ℝ))

theorem nsmul_nsmulSection {n : ℕ} (hn : 0 < n) (x : AddCircle T) :
    n • nsmulSection T n x = x := by
  dsimp [nsmulSection]
  rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'), AddCircle.coe_equivIco]

/-- A set in `AddCircle T` is measurable if its preimage under `y ↦ n • y` (`n > 0`) is. -/
theorem measurableSet_of_preimage_nsmul {n : ℕ} (hn : 0 < n) {S : Set (AddCircle T)}
    (hS : MeasurableSet ((fun y : AddCircle T => n • y) ⁻¹' S)) :
    MeasurableSet S := by
  have heq : S = nsmulSection T n ⁻¹' ((fun y : AddCircle T => n • y) ⁻¹' S) := by
    ext x
    simp [nsmul_nsmulSection hn x]
  rw [heq]
  exact hS.preimage (measurable_nsmulSection n)

omit hT in
private lemma measurableSet_vadd' {A : Set (AddCircle T)} (hA : MeasurableSet A)
    (u : AddCircle T) : MeasurableSet (u +ᵥ A) := by
  have h : u +ᵥ A = (fun x : AddCircle T => x - u) ⁻¹' A := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hx; exact ⟨x - u, hx, by simp⟩
  rw [h]
  exact hA.preimage (measurable_id.sub measurable_const)

theorem preimage_nsmul_image {n : ℕ} (hn : 0 < n) (A : Set (AddCircle T)) :
    (fun y : AddCircle T => n • y) ⁻¹' ((fun y : AddCircle T => n • y) '' A) =
      ⋃ k : Fin n, (k.val • torsionGen T n) +ᵥ A := by
  ext y
  constructor
  · rintro ⟨a, ha, hya⟩
    dsimp only at hya
    have hdiff : n • (y - a) = 0 := by rw [smul_sub, hya, sub_self]
    obtain ⟨k, hk⟩ := (nsmul_eq_zero_iff_exists_torsionGen hn (y - a)).mp hdiff
    refine mem_iUnion.mpr ⟨k, a, ha, ?_⟩
    dsimp [VAdd.vadd]
    rw [← hk]
    abel
  · intro hy
    obtain ⟨k, a, ha, rfl⟩ := mem_iUnion.mp hy
    refine ⟨a, ha, ?_⟩
    dsimp [VAdd.vadd]
    rw [smul_add, smul_comm, nsmul_torsionGen_eq_zero hn, smul_zero, zero_add]

theorem measurableSet_nsmul_image {n : ℕ} (hn : 0 < n) {A : Set (AddCircle T)}
    (hA : MeasurableSet A) : MeasurableSet ((fun y : AddCircle T => n • y) '' A) := by
  refine measurableSet_of_preimage_nsmul hn ?_
  rw [preimage_nsmul_image hn A]
  exact MeasurableSet.iUnion fun k => measurableSet_vadd' hA _

theorem volume_preimage_nsmul {n : ℕ} (hn : 0 < n) {S : Set (AddCircle T)}
    (hS : MeasurableSet S) :
    volume ((fun y : AddCircle T => n • y) ⁻¹' S) = volume S := by
  have hmp := measurePreserving_zsmul (volume : Measure (AddCircle T))
    (n := (n : ℤ)) (Int.natCast_ne_zero.mpr hn.ne')
  have hfun : (fun y : AddCircle T => (n : ℤ) • y) = (fun y => n • y) := by
    ext y; simp
  rw [hfun] at hmp
  exact hmp.measure_preimage hS.nullMeasurableSet

theorem volume_le_volume_nsmul_image {n : ℕ} (hn : 0 < n) {A : Set (AddCircle T)}
    (hA : MeasurableSet A) :
    volume A ≤ volume ((fun y : AddCircle T => n • y) '' A) := by
  rw [← volume_preimage_nsmul hn (measurableSet_nsmul_image hn hA)]
  exact measure_mono (subset_preimage_image _ A)

theorem measurableSet_zsmul_image {k : ℤ} (hk : k ≠ 0) {A : Set (AddCircle T)}
    (hA : MeasurableSet A) : MeasurableSet ((fun y : AddCircle T => k • y) '' A) := by
  have hnat : 0 < k.natAbs := Int.natAbs_pos.mpr hk
  rcases Int.natAbs_eq k with hpos | hneg
  · have hfn : (fun y : AddCircle T => k • y) = (fun y => k.natAbs • y) := by
      ext y; conv_lhs => rw [hpos]; exact natCast_zsmul y k.natAbs
    rw [hfn]
    exact measurableSet_nsmul_image hnat hA
  · have heq : (fun y : AddCircle T => k • y) '' A =
        (fun y : AddCircle T => -y) ⁻¹' ((fun y => k.natAbs • y) '' A) := by
      ext x; constructor
      · rintro ⟨a, ha, rfl⟩
        refine ⟨a, ha, ?_⟩
        dsimp only
        conv_rhs => rw [hneg]
        rw [neg_zsmul, natCast_zsmul, neg_neg]
      · rintro ⟨a, ha, h⟩
        refine ⟨a, ha, ?_⟩
        dsimp only at h ⊢
        conv_lhs => rw [hneg]
        rw [neg_zsmul, natCast_zsmul]
        exact neg_eq_iff_eq_neg.mpr h
    rw [heq]
    exact (measurableSet_nsmul_image hnat hA).preimage measurable_neg

theorem volume_zsmul_image {k : ℤ} (hk : k ≠ 0) {A : Set (AddCircle T)}
    (hA : MeasurableSet A) :
    volume ((fun y : AddCircle T => k • y) '' A) =
      volume ((fun y : AddCircle T => k.natAbs • y) '' A) := by
  have hnat : 0 < k.natAbs := Int.natAbs_pos.mpr hk
  rcases Int.natAbs_eq k with hpos | hneg
  · have hfn : (fun y : AddCircle T => k • y) = (fun y => k.natAbs • y) := by
      ext y; conv_lhs => rw [hpos]; exact natCast_zsmul y k.natAbs
    rw [hfn]
  · have heq : (fun y : AddCircle T => k • y) '' A =
        (fun y : AddCircle T => -y) ⁻¹' ((fun y => k.natAbs • y) '' A) := by
      ext x; constructor
      · rintro ⟨a, ha, rfl⟩
        refine ⟨a, ha, ?_⟩
        dsimp only
        conv_rhs => rw [hneg]
        rw [neg_zsmul, natCast_zsmul, neg_neg]
      · rintro ⟨a, ha, h⟩
        refine ⟨a, ha, ?_⟩
        dsimp only at h ⊢
        conv_lhs => rw [hneg]
        rw [neg_zsmul, natCast_zsmul]
        exact neg_eq_iff_eq_neg.mpr h
    rw [heq]
    have hmp := measurePreserving_zsmul (volume : Measure (AddCircle T)) (n := -1) (by decide)
    have hfun : (fun y : AddCircle T => (-1 : ℤ) • y) = (fun y => -y) := by
      ext y; simp
    rw [hfun] at hmp
    exact hmp.measure_preimage (measurableSet_nsmul_image hnat hA).nullMeasurableSet

/-- **Lebesgue density expansion under circle dilations**: if `A ⊆ AddCircle T` is measurable
and has positive measure, then `volume (m • A) → volume univ = ENNReal.ofReal T` as `m → ∞`. -/
theorem tendsto_volume_nsmul_image {A : Set (AddCircle T)}
    (hA : MeasurableSet A) (hpos : 0 < volume A) :
    Tendsto (fun m : ℕ => volume ((fun y : AddCircle T => m • y) '' A))
      atTop (𝓝 (ENNReal.ofReal T)) := by
  set μ := (volume : Measure (AddCircle T))
  have hT0 : 0 < T := hT.out
  have hTne : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.mpr hT0).ne'
  obtain ⟨d, -, hd⟩ : ∃ d, d ∈ A ∧ ∀ {ι'} {l : Filter ι'} (w : ι' → AddCircle T) (δ : ι' → ℝ),
      Tendsto δ l (𝓝[>] 0) → (∀ᶠ j in l, d ∈ closedBall (w j) (1 * δ j)) →
        Tendsto (fun j => μ (A ∩ closedBall (w j) (δ j)) / μ (closedBall (w j) (δ j))) l (𝓝 1) :=
    exists_mem_of_measure_ne_zero_of_ae hpos.ne'
      (IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div μ A 1)
  let δ : ℕ → ℝ := fun m => T / (2 * (m : ℝ))
  let I : ℕ → Set (AddCircle T) := fun m => closedBall d (δ m)
  have hδ_pos : ∀ᶠ m : ℕ in atTop, 0 < δ m :=
    (eventually_gt_atTop 0).mono fun m hm => div_pos hT0 (by positivity)
  have hδ_tend : Tendsto δ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hδ_pos⟩
    have hmul : Tendsto (fun m : ℕ => T⁻¹ * 2 * (m : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < T⁻¹ * 2)
    refine hmul.inv_tendsto_atTop.congr fun m => ?_
    dsimp [δ]
    field_simp [hT0.ne']
  have hw : ∀ᶠ m : ℕ in atTop, d ∈ closedBall d (1 * δ m) :=
    hδ_pos.mono fun m hm => by simp [hm.le]
  have hdens : Tendsto (fun m : ℕ => μ (A ∩ I m) / μ (I m)) atTop (𝓝 1) :=
    hd (fun _ => d) δ hδ_tend hw
  have hlower : ∀ᶠ m : ℕ in atTop,
      μ (A ∩ I m) / μ (I m) ≤ μ ((fun y : AddCircle T => m • y) '' A) / ENNReal.ofReal T := by
    refine (eventually_gt_atTop 0).mono fun m hm => ?_
    set S : Set (AddCircle T) := (fun y : AddCircle T => m • y) ⁻¹' ((fun y => m • y) '' A)
    have hS_meas : MeasurableSet S :=
      (measurableSet_nsmul_image hm hA).preimage (measurable_const_smul m)
    have hS_vol : μ S = μ ((fun y : AddCircle T => m • y) '' A) :=
      volume_preimage_nsmul hm (measurableSet_nsmul_image hm hA)
    have hS_inv : (torsionGen T m +ᵥ S : Set (AddCircle T)) =ᵐ[μ] S := by
      refine .of_eq ?_
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩
        show m • (torsionGen T m + z) ∈ (fun y : AddCircle T => m • y) '' A
        rw [smul_add, nsmul_torsionGen_eq_zero hm, zero_add]
        exact hz
      · intro hy
        refine ⟨y - torsionGen T m, ?_, by simp⟩
        show m • (y - torsionGen T m) ∈ (fun y : AddCircle T => m • y) '' A
        rw [smul_sub, nsmul_torsionGen_eq_zero hm, sub_zero]
        exact hy
    have hord : addOrderOf (torsionGen T m) = m := addOrderOf_torsionGen hm
    have hfin : IsOfFinAddOrder (torsionGen T m) := addOrderOf_pos_iff.mp (by rw [hord]; exact hm)
    have hI_eq : I m =ᵐ[μ] ball d (T / (2 * addOrderOf (torsionGen T m))) := by
      rw [hord]; exact closedBall_ae_eq_ball
    have hS_fund : μ S = m • μ (S ∩ I m) := by
      have h := volume_of_add_preimage_eq S (I m) (torsionGen T m) d hfin hS_inv hI_eq
      rwa [hord] at h
    have hI_pos : μ (I m) ≠ 0 := (measure_closedBall_pos μ d (by dsimp [δ]; positivity)).ne'
    have hI_fin : μ (I m) ≠ ∞ := measure_ne_top μ _
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hI_mul : μ (I m) * (m : ℝ≥0∞) = ENNReal.ofReal T := by
      dsimp [I, δ]
      rw [volume_closedBall, mul_div, mul_div_mul_left T _ two_ne_zero,
          min_eq_right (div_le_self hT0.le hm1), mul_comm, ← nsmul_eq_mul,
          ← ENNReal.ofReal_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')]
    have hAS : A ⊆ S := subset_preimage_image _ A
    have hle_mul : m • μ (A ∩ I m) ≤ μ S := by
      rw [hS_fund]
      exact nsmul_le_nsmul_right (measure_mono (inter_subset_inter_left _ hAS)) m
    rw [ENNReal.div_le_iff hI_pos hI_fin]
    have hmul_le : μ (A ∩ I m) * ENNReal.ofReal T ≤
        (μ ((fun y : AddCircle T => m • y) '' A) / ENNReal.ofReal T * μ (I m)) *
          ENNReal.ofReal T := by
      calc μ (A ∩ I m) * ENNReal.ofReal T
          = (m • μ (A ∩ I m)) * μ (I m) := by
            rw [← hI_mul, nsmul_eq_mul]; ring
        _ ≤ μ S * μ (I m) := by gcongr
        _ = μ ((fun y : AddCircle T => m • y) '' A) * μ (I m) := by rw [hS_vol]
        _ = (μ ((fun y : AddCircle T => m • y) '' A) / ENNReal.ofReal T * ENNReal.ofReal T) *
              μ (I m) := by
            rw [ENNReal.div_mul_cancel hTne ENNReal.ofReal_ne_top]
        _ = (μ ((fun y : AddCircle T => m • y) '' A) / ENNReal.ofReal T * μ (I m)) *
              ENNReal.ofReal T := by ring
    exact (ENNReal.mul_le_mul_iff_left hTne ENNReal.ofReal_ne_top).mp hmul_le
  have hupper : ∀ᶠ m : ℕ in atTop,
      μ ((fun y : AddCircle T => m • y) '' A) / ENNReal.ofReal T ≤ 1 :=
    Eventually.of_forall fun m => by
      rw [ENNReal.div_le_iff hTne ENNReal.ofReal_ne_top, one_mul, ← AddCircle.measure_univ T]
      exact measure_mono (subset_univ _)
  have hratio : Tendsto (fun m : ℕ => μ ((fun y : AddCircle T => m • y) '' A) / ENNReal.ofReal T)
      atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hdens tendsto_const_nhds hlower hupper
  have hmul : Tendsto (fun m : ℕ =>
      (μ ((fun y : AddCircle T => m • y) '' A) / ENNReal.ofReal T) * ENNReal.ofReal T)
      atTop (𝓝 (1 * ENNReal.ofReal T)) :=
    ENNReal.Tendsto.mul_const hratio (Or.inr ENNReal.ofReal_ne_top)
  simpa [ENNReal.div_mul_cancel hTne ENNReal.ofReal_ne_top] using hmul

/-- General-threshold density scaling: given measurable `A` with `0 < volume A < θ < T` and
an integer `d ≥ 2`, there exists `n ≥ 1` such that `volume (n • A) < θ ≤ volume ((d * n) • A)`. -/
theorem exists_scale_nsmul_lt_and_le_of_lt {A : Set (AddCircle T)}
    (hA : MeasurableSet A) (hpos : 0 < volume A)
    {θ : ℝ≥0∞} (hA_lt : volume A < θ) (hθ_lt : θ < ENNReal.ofReal T)
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ n : ℕ, 0 < n ∧
      volume ((fun y : AddCircle T => n • y) '' A) < θ ∧
      θ ≤ volume ((fun y : AddCircle T => (d * n) • y) '' A) := by
  classical
  have htend_pow : Tendsto (fun j : ℕ => d ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by omega)
  have htend_vol : Tendsto (fun j : ℕ => volume ((fun y : AddCircle T => d ^ j • y) '' A))
      atTop (𝓝 (ENNReal.ofReal T)) :=
    (tendsto_volume_nsmul_image hA hpos).comp htend_pow
  have hex : ∃ j : ℕ, θ ≤ volume ((fun y : AddCircle T => d ^ j • y) '' A) := by
    have hev := htend_vol.eventually (lt_mem_nhds hθ_lt)
    obtain ⟨j, hj⟩ := hev.exists
    exact ⟨j, hj.le⟩
  let j₀ : ℕ := Nat.find hex
  have hj₀_ge : θ ≤ volume ((fun y : AddCircle T => d ^ j₀ • y) '' A) :=
    Nat.find_spec hex
  have hj₀_pos : 0 < j₀ := by
    by_contra h0
    have heq0 : j₀ = 0 := by omega
    rw [heq0, pow_zero] at hj₀_ge
    have : ((fun y : AddCircle T => (1 : ℕ) • y) '' A) = A := by simp
    rw [this] at hj₀_ge
    exact not_lt_of_ge hj₀_ge hA_lt
  refine ⟨d ^ (j₀ - 1), pow_pos (by omega) _, ?_, ?_⟩
  · have hlt_j : j₀ - 1 < j₀ := by omega
    exact lt_of_not_ge (Nat.find_min hex hlt_j)
  · have hpow : d * d ^ (j₀ - 1) = d ^ j₀ := by
      rw [← pow_succ', Nat.sub_add_cancel hj₀_pos]
    rwa [hpow]

/-- Given measurable `A` with `0 < volume A < T / 2` and an integer `d ≥ 2`, there exists `n ≥ 1`
such that `volume (n • A) < T / 2 ≤ volume ((d * n) • A)`. -/
theorem exists_scale_nsmul_lt_and_le {A : Set (AddCircle T)}
    (hA : MeasurableSet A) (hpos : 0 < volume A)
    (hlt : volume A < ENNReal.ofReal T / 2) {d : ℕ} (hd : 2 ≤ d) :
    ∃ n : ℕ, 0 < n ∧
      volume ((fun y : AddCircle T => n • y) '' A) < ENNReal.ofReal T / 2 ∧
      ENNReal.ofReal T / 2 ≤ volume ((fun y : AddCircle T => (d * n) • y) '' A) := by
  have hT_pos : 0 < ENNReal.ofReal T := ENNReal.ofReal_pos.mpr hT.out
  exact exists_scale_nsmul_lt_and_le_of_lt hA hpos hlt
    (ENNReal.half_lt_self hT_pos.ne' ENNReal.ofReal_ne_top) hd

/-- Number of solutions `y` to `n • y = x` that lie in `A`. -/
@[expose] noncomputable def fiberCount (T : ℝ) [Fact (0 < T)] (n : ℕ) (A : Set (AddCircle T))
    (x : AddCircle T) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n)).filter
    (fun k => nsmulSection T n x + k.val • torsionGen T n ∈ A)).card

/-- The `i`-th preimage level set: points `x ∈ AddCircle T` with at least `i` solutions of
`n • y = x` lying in `A`. -/
@[expose] def levelSet (T : ℝ) [Fact (0 < T)] (n : ℕ) (A : Set (AddCircle T)) (i : ℕ) :
    Set (AddCircle T) :=
  {x | i ≤ fiberCount T n A x}

theorem fiberCount_nsmul {n : ℕ} (hn : 0 < n) (A : Set (AddCircle T)) (y : AddCircle T) :
    fiberCount T n A (n • y) =
      by classical exact ((Finset.univ : Finset (Fin n)).filter
        (fun k => y + k.val • torsionGen T n ∈ A)).card := by
  classical
  have hdiff : n • (y - nsmulSection T n (n • y)) = 0 := by
    rw [smul_sub, nsmul_nsmulSection hn, sub_self]
  obtain ⟨j, hj⟩ := (nsmul_eq_zero_iff_exists_torsionGen hn _).mp hdiff
  have hy_eq : y = nsmulSection T n (n • y) + j.val • torsionGen T n := by
    rw [← hj]; abel
  let e : Fin n ≃ Fin n :=
    { toFun := fun k => ⟨(j.val + k.val) % n, Nat.mod_lt _ hn⟩
      invFun := fun k => ⟨(k.val + (n - j.val)) % n, Nat.mod_lt _ hn⟩
      left_inv := fun k => Fin.ext (by
        have := k.isLt; have := j.isLt
        have : (j.val + k.val) % n + (n - j.val) ≡ k.val [MOD n] := by
          calc (j.val + k.val) % n + (n - j.val)
              ≡ j.val + k.val + (n - j.val) [MOD n] := Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
            _ = k.val + n := by omega
            _ ≡ k.val [MOD n] := by simp [Nat.ModEq]
        rw [Nat.ModEq] at this
        simpa [Nat.mod_eq_of_lt k.isLt] using this)
      right_inv := fun k => Fin.ext (by
        have := k.isLt; have := j.isLt
        have : j.val + (k.val + (n - j.val)) % n ≡ k.val [MOD n] := by
          calc j.val + (k.val + (n - j.val)) % n
              ≡ j.val + (k.val + (n - j.val)) [MOD n] := Nat.ModEq.add_left _ (Nat.mod_modEq _ _)
            _ = k.val + n := by omega
            _ ≡ k.val [MOD n] := by simp [Nat.ModEq]
        rw [Nat.ModEq] at this
        simpa [Nat.mod_eq_of_lt k.isLt] using this) }
  have hsmul_mod : ∀ m : ℕ, (m % n) • torsionGen T n = m • torsionGen T n := by
    intro m
    conv_rhs => rw [← Nat.div_add_mod m n]
    rw [add_nsmul, mul_nsmul, nsmul_torsionGen_eq_zero hn, smul_zero, zero_add]
  dsimp [fiberCount]
  refine Finset.card_bij (fun k _ => e.symm k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    have hval : (e (e.symm k)).val = k.val := congrArg Fin.val (e.apply_symm_apply k)
    have h1 : y + (e.symm k).val • torsionGen T n =
        nsmulSection T n (n • y) + k.val • torsionGen T n := by
      conv_lhs => rw [hy_eq]
      rw [add_assoc, ← add_nsmul, ← hsmul_mod,
          show ((j.val + (e.symm k).val) % n) = (e (e.symm k)).val from rfl, hval]
    rwa [h1]
  · intro k₁ _ k₂ _ h
    exact e.symm.injective h
  · intro k hk
    refine ⟨e k, ?_, e.symm_apply_apply k⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    have h1 : nsmulSection T n (n • y) + (e k).val • torsionGen T n =
        y + k.val • torsionGen T n := by
      change nsmulSection T n (n • y) + ((j.val + k.val) % n) • torsionGen T n = _
      rw [hsmul_mod, add_nsmul, ← add_assoc, ← hy_eq]
    rwa [h1]

theorem measurable_fiberCount {n : ℕ} {A : Set (AddCircle T)} (hA : MeasurableSet A) :
    Measurable (fiberCount T n A) := by
  classical
  have hfn : fiberCount T n A =
      fun x => ∑ k : Fin n,
        ((fun z => nsmulSection T n z + k.val • torsionGen T n) ⁻¹' A).indicator
          (fun _ => (1 : ℕ)) x := by
    ext x
    dsimp [fiberCount]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : nsmulSection T n x + k.val • torsionGen T n ∈ A <;> simp [h]
  rw [hfn]
  refine Finset.measurable_sum _ fun k _ => ?_
  exact measurable_const.indicator
    (hA.preimage ((measurable_nsmulSection n).add measurable_const))

theorem measurableSet_levelSet {n : ℕ} {A : Set (AddCircle T)} (hA : MeasurableSet A) (i : ℕ) :
    MeasurableSet (levelSet T n A i) :=
  (measurableSet_Ici (a := i)).preimage (measurable_fiberCount hA)

theorem levelSet_subset_nsmul_image {n : ℕ} (hn : 0 < n) {A : Set (AddCircle T)} {i : ℕ}
    (hi : 1 ≤ i) : levelSet T n A i ⊆ (fun y : AddCircle T => n • y) '' A := by
  classical
  intro x hx
  have hcard : 0 < ((Finset.univ : Finset (Fin n)).filter
      (fun k => nsmulSection T n x + k.val • torsionGen T n ∈ A)).card :=
    lt_of_lt_of_le (by omega) hx
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hcard
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  refine ⟨nsmulSection T n x + k.val • torsionGen T n, hk, ?_⟩
  show n • (nsmulSection T n x + k.val • torsionGen T n) = x
  rw [smul_add, nsmul_nsmulSection hn, smul_comm, nsmul_torsionGen_eq_zero hn, smul_zero, add_zero]

/-- Double-counting identity for preimage level sets:
`∑ i ∈ Icc 1 n, volume (levelSet T n A i) = n * volume A`. -/
theorem sum_volume_levelSet {n : ℕ} (hn : 0 < n) {A : Set (AddCircle T)} (hA : MeasurableSet A) :
    ∑ i ∈ Finset.Icc 1 n, volume (levelSet T n A i) = (n : ℝ≥0∞) * volume A := by
  classical
  have hlhs : ∑ i ∈ Finset.Icc 1 n, volume (levelSet T n A i) =
      ∫⁻ y : AddCircle T,
        ∑ i ∈ Finset.Icc 1 n,
          ((fun z => n • z) ⁻¹' levelSet T n A i).indicator (fun _ => (1 : ℝ≥0∞)) y ∂volume := by
    rw [lintegral_finsetSum _ fun i _ => measurable_const.indicator
      ((measurableSet_levelSet hA i).preimage (measurable_const_smul n))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := lintegral_indicator_one (μ := volume)
      ((measurableSet_levelSet (n := n) hA i).preimage (measurable_const_smul n))
    rw [show (∫⁻ y : AddCircle T,
        ((fun z => n • z) ⁻¹' levelSet T n A i).indicator (fun _ => (1 : ℝ≥0∞)) y ∂volume) =
        volume ((fun z => n • z) ⁻¹' levelSet T n A i) from h1,
        volume_preimage_nsmul hn (measurableSet_levelSet hA i)]
  have hrhs : (n : ℝ≥0∞) * volume A =
      ∫⁻ y : AddCircle T,
        ∑ k : Fin n,
          (-(k.val • torsionGen T n) +ᵥ A).indicator (fun _ => (1 : ℝ≥0∞)) y ∂volume := by
    rw [lintegral_finsetSum _ fun k _ => measurable_const.indicator (measurableSet_vadd' hA _)]
    have heach : ∀ k : Fin n,
        ∫⁻ y : AddCircle T, (-(k.val • torsionGen T n) +ᵥ A).indicator (fun _ => (1 : ℝ≥0∞)) y
          ∂volume = volume A := by
      intro k
      have h1 := lintegral_indicator_one (μ := volume)
        (measurableSet_vadd' hA (-(k.val • torsionGen T n)))
      exact h1.trans (measure_vadd volume (-(k.val • torsionGen T n)) A)
    simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hlhs, hrhs]
  refine lintegral_congr fun y => ?_
  set c : ℕ := fiberCount T n A (n • y)
  have hL : ∑ i ∈ Finset.Icc 1 n,
      ((fun z => n • z) ⁻¹' levelSet T n A i).indicator (fun _ => (1 : ℝ≥0∞)) y = (c : ℝ≥0∞) := by
    have h1 : ∑ i ∈ Finset.Icc 1 n,
        ((fun z => n • z) ⁻¹' levelSet T n A i).indicator (fun _ => (1 : ℝ≥0∞)) y =
        ∑ i ∈ Finset.Icc 1 n, if i ≤ c then (1 : ℝ≥0∞) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change (levelSet T n A i).indicator (fun _ => (1 : ℝ≥0∞)) (n • y) = _
      by_cases hi : i ≤ c <;> simp [levelSet, hi, c]
    rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : (Finset.Icc 1 n).filter (fun i => i ≤ c) = Finset.Icc 1 c := by
      ext i; simp only [Finset.mem_filter, Finset.mem_Icc]
      have hc_le : c ≤ n := by
        dsimp [c, fiberCount]
        exact (Finset.card_filter_le _ _).trans (by simp)
      omega
    rw [hfilt, Nat.card_Icc]
    have : c + 1 - 1 = c := by omega
    rw [this]
  have hR : ∑ k : Fin n,
      (-(k.val • torsionGen T n) +ᵥ A).indicator (fun _ => (1 : ℝ≥0∞)) y = (c : ℝ≥0∞) := by
    dsimp [c]
    rw [fiberCount_nsmul hn A y, Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmem : y ∈ -(k.val • torsionGen T n) +ᵥ A ↔ y + k.val • torsionGen T n ∈ A := by
      constructor
      · rintro ⟨a, ha, rfl⟩
        simpa [add_assoc] using ha
      · intro ha
        refine ⟨y + k.val • torsionGen T n, ha, ?_⟩
        change -(k.val • torsionGen T n) + (y + k.val • torsionGen T n) = y
        abel
    by_cases h : y + k.val • torsionGen T n ∈ A
    · simp [h, hmem.mpr h]
    · simp [h, mt hmem.mp h]
  rw [hL, hR]

end AddCircle
