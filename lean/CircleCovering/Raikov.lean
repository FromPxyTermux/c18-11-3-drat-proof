/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Raikov's Sumset Measure Inequality on the Additive Circle

For any period `T > 0`, equipped with the standard Haar measure `volume` on `AddCircle T`
of total mass `T`, we prove Raikov's inequality (1939) via Dyson's `e`-transform (1945):

If `E, F : Set (AddCircle T)` are nonempty measurable sets, then there exists a measurable
subset `M ⊆ E + F` with
`min (ENNReal.ofReal T) (volume E + volume F) ≤ volume M`.

In particular, both `min (ENNReal.ofReal T) (volume E + volume F) ≤ volume (E + F)` and the
inner-measure version hold without assuming measurability of `E + F`.

## Main results

* `AddCircle.continuous_measure_inter_vadd`: continuity of `s ↦ (volume (E ∩ (s +ᵥ F))).toReal`.
* `AddCircle.lintegral_measure_inter_vadd`: `∫⁻ s, volume (E ∩ (s +ᵥ F)) = volume E * volume F`.
* `AddCircle.exists_vadd_measure_inter_eq`: existence of a translate realizing the mean overlap.
* `AddCircle.add_eq_univ_of_measure_add_gt`: `volume E + volume F > T → E + F = Set.univ`.
* `AddCircle.raikov_exists_measurable_subset`: Raikov's theorem producing a measurable witness `M`.
* `AddCircle.raikov_measure_add`: `min (ENNReal.ofReal T) (volume E + volume F) ≤ volume (E + F)`.
* `AddCircle.raikov_inner_measure_add`: inner-measure formulation of Raikov's theorem.
-/

public section

open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal NNReal Pointwise Topology

namespace AddCircle

variable {T : ℝ} [hT : Fact (0 < T)]

private lemma measurePreserving_neg :
    MeasurePreserving (fun x : AddCircle T => -x) volume volume := by
  have h := measurePreserving_zsmul (volume : Measure (AddCircle T)) (n := -1) (by decide)
  simpa [neg_one_zsmul] using h

private lemma measurePreserving_sub_left (x : AddCircle T) :
    MeasurePreserving (fun s : AddCircle T => x - s) volume volume := by
  have h := (measurePreserving_add_left (volume : Measure (AddCircle T)) x).comp
    (measurePreserving_neg (T := T))
  simpa [Function.comp_def, sub_eq_add_neg] using h

omit hT in
private lemma indicator_inter_vadd_eq_mul (E F : Set (AddCircle T)) (s x : AddCircle T) :
    (E ∩ (s +ᵥ F)).indicator (fun _ => (1 : ℝ≥0∞)) x =
      E.indicator (fun _ => (1 : ℝ≥0∞)) x * F.indicator (fun _ => (1 : ℝ≥0∞)) (x - s) := by
  by_cases hxE : x ∈ E <;> by_cases hxF : x - s ∈ F
  · have hmem : x ∈ E ∩ (s +ᵥ F) := ⟨hxE, ⟨x - s, hxF, by simp⟩⟩
    simp [hmem, hxE, hxF]
  · have hmem : x ∉ E ∩ (s +ᵥ F) := by
      rintro ⟨_, ⟨y, hy, rfl⟩⟩
      exact hxF (by simpa using hy)
    simp [hmem, hxE, hxF]
  · have hmem : x ∉ E ∩ (s +ᵥ F) := fun h => hxE h.1
    simp [hmem, hxE, hxF]
  · have hmem : x ∉ E ∩ (s +ᵥ F) := fun h => hxE h.1
    simp [hmem, hxE, hxF]

omit hT in
private lemma real_indicator_inter_vadd_eq_mul (E F : Set (AddCircle T)) (s x : AddCircle T) :
    (E ∩ (s +ᵥ F)).indicator (fun _ => (1 : ℝ)) x =
      E.indicator (fun _ => (1 : ℝ)) x * F.indicator (fun _ => (1 : ℝ)) (x - s) := by
  by_cases hxE : x ∈ E <;> by_cases hxF : x - s ∈ F
  · have hmem : x ∈ E ∩ (s +ᵥ F) := ⟨hxE, ⟨x - s, hxF, by simp⟩⟩
    simp [hmem, hxE, hxF]
  · have hmem : x ∉ E ∩ (s +ᵥ F) := by
      rintro ⟨_, ⟨y, hy, rfl⟩⟩
      exact hxF (by simpa using hy)
    simp [hmem, hxE, hxF]
  · have hmem : x ∉ E ∩ (s +ᵥ F) := fun h => hxE h.1
    simp [hmem, hxE, hxF]
  · have hmem : x ∉ E ∩ (s +ᵥ F) := fun h => hxE h.1
    simp [hmem, hxE, hxF]

omit hT in
private lemma measurableSet_vadd {F : Set (AddCircle T)} (hF : MeasurableSet F)
    (s : AddCircle T) : MeasurableSet (s +ᵥ F) := by
  have h : s +ᵥ F = (fun x : AddCircle T => x - s) ⁻¹' F := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hx; exact ⟨x - s, hx, by simp⟩
  rw [h]
  exact hF.preimage (measurable_id.sub measurable_const)

private lemma toReal_measure_inter_vadd_eq_integral {E F : Set (AddCircle T)}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (s : AddCircle T) :
    (volume (E ∩ (s +ᵥ F))).toReal =
      ∫ x : AddCircle T,
        E.indicator (fun _ => (1 : ℝ)) x * F.indicator (fun _ => (1 : ℝ)) (x - s) ∂volume := by
  have hEF : MeasurableSet (E ∩ (s +ᵥ F)) := hE.inter (measurableSet_vadd hF s)
  change Measure.real volume (E ∩ (s +ᵥ F)) = _
  rw [← integral_indicator_one hEF]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  exact real_indicator_inter_vadd_eq_mul E F s x

/-- Translation continuity of overlap measure on `AddCircle T`:
`s ↦ (volume (E ∩ (s +ᵥ F))).toReal` is continuous. -/
theorem continuous_measure_inter_vadd {E F : Set (AddCircle T)}
    (hE : MeasurableSet E) (hF : MeasurableSet F) :
    Continuous (fun s : AddCircle T => (volume (E ∩ (s +ᵥ F))).toReal) := by
  set e : AddCircle T → ℝ := E.indicator (fun _ => (1 : ℝ))
  set f : AddCircle T → ℝ := F.indicator (fun _ => (1 : ℝ))
  have hf_int : Integrable f volume := (integrable_const (1 : ℝ)).indicator hF
  have hvol_real : (volume (Set.univ : Set (AddCircle T))).toReal = T := by
    rw [AddCircle.measure_univ, ENNReal.toReal_ofReal hT.out.le]
  have hfun : (fun s : AddCircle T => (volume (E ∩ (s +ᵥ F))).toReal) =
      fun s => ∫ x : AddCircle T, e x * f (x - s) ∂volume := by
    ext s; exact toReal_measure_inter_vadd_eq_integral hE hF s
  rw [hfun, Metric.continuous_iff]
  intro s₀ ε hε
  obtain ⟨g, hg, hg_int⟩ :=
    hf_int.exists_boundedContinuous_integral_sub_le (ε := ε / 4) (by positivity)
  have hg_ucont : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous g.continuous
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hg_ucont (ε / (4 * T)) (by
    have hT0 : 0 < T := hT.out; positivity)
  refine ⟨δ, hδ_pos, fun s hs => ?_⟩
  rw [Real.dist_eq]
  have hint_s : Integrable (fun x : AddCircle T => e x * f (x - s)) volume := by
    have : (fun x : AddCircle T => e x * f (x - s)) = (E ∩ (s +ᵥ F)).indicator (fun _ => (1 : ℝ)) := by
      ext x; exact (real_indicator_inter_vadd_eq_mul E F s x).symm
    rw [this]
    exact (integrable_const (1 : ℝ)).indicator (hE.inter (measurableSet_vadd hF s))
  have hint_s₀ : Integrable (fun x : AddCircle T => e x * f (x - s₀)) volume := by
    have : (fun x : AddCircle T => e x * f (x - s₀)) = (E ∩ (s₀ +ᵥ F)).indicator (fun _ => (1 : ℝ)) := by
      ext x; exact (real_indicator_inter_vadd_eq_mul E F s₀ x).symm
    rw [this]
    exact (integrable_const (1 : ℝ)).indicator (hE.inter (measurableSet_vadd hF s₀))
  have hfs_int : Integrable (fun x : AddCircle T => f (x - s)) volume :=
    hf_int.comp_sub_right s
  have hfs₀_int : Integrable (fun x : AddCircle T => f (x - s₀)) volume :=
    hf_int.comp_sub_right s₀
  have hgs_int : Integrable (fun x : AddCircle T => g (x - s)) volume :=
    hg_int.comp_sub_right s
  have hgs₀_int : Integrable (fun x : AddCircle T => g (x - s₀)) volume :=
    hg_int.comp_sub_right s₀
  have hstep1 : |∫ x, e x * f (x - s) ∂volume - ∫ x, e x * f (x - s₀) ∂volume| ≤
      ∫ x, ‖f (x - s) - f (x - s₀)‖ ∂volume := by
    rw [← integral_sub hint_s hint_s₀]
    calc |∫ x, (e x * f (x - s) - e x * f (x - s₀)) ∂volume|
        ≤ ∫ x, ‖e x * f (x - s) - e x * f (x - s₀)‖ ∂volume := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun x => e x * f (x - s) - e x * f (x - s₀))
      _ ≤ ∫ x, ‖f (x - s) - f (x - s₀)‖ ∂volume := by
          refine integral_mono (hint_s.sub hint_s₀).norm (hfs_int.sub hfs₀_int).norm ?_
          intro x
          dsimp
          rw [← mul_sub, abs_mul]
          have he_le : |e x| ≤ 1 := by
            by_cases hx : x ∈ E <;> simp [e, hx]
          exact mul_le_of_le_one_left (abs_nonneg _) he_le
  have htri : ∀ x : AddCircle T,
      ‖f (x - s) - f (x - s₀)‖ ≤
        ‖f (x - s) - g (x - s)‖ + ‖g (x - s) - g (x - s₀)‖ + ‖f (x - s₀) - g (x - s₀)‖ := by
    intro x
    have h1 := norm_sub_le_norm_sub_add_norm_sub (f (x - s)) (g (x - s)) (f (x - s₀))
    have h2 := norm_sub_le_norm_sub_add_norm_sub (g (x - s)) (g (x - s₀)) (f (x - s₀))
    rw [norm_sub_rev (g (x - s₀)) (f (x - s₀))] at h2
    linarith
  have hu_int : Integrable (fun x : AddCircle T => ‖f (x - s) - g (x - s)‖) volume :=
    (hfs_int.sub hgs_int).norm
  have hv_int : Integrable (fun x : AddCircle T => ‖g (x - s) - g (x - s₀)‖) volume :=
    (hgs_int.sub hgs₀_int).norm
  have hw_int : Integrable (fun x : AddCircle T => ‖f (x - s₀) - g (x - s₀)‖) volume :=
    (hfs₀_int.sub hgs₀_int).norm
  have hstep2 : ∫ x, ‖f (x - s) - f (x - s₀)‖ ∂volume ≤
      (∫ x, ‖f (x - s) - g (x - s)‖ ∂volume) +
      (∫ x, ‖g (x - s) - g (x - s₀)‖ ∂volume) +
      (∫ x, ‖f (x - s₀) - g (x - s₀)‖ ∂volume) := by
    calc ∫ x, ‖f (x - s) - f (x - s₀)‖ ∂volume
        ≤ ∫ x, (‖f (x - s) - g (x - s)‖ + ‖g (x - s) - g (x - s₀)‖ +
            ‖f (x - s₀) - g (x - s₀)‖) ∂volume :=
          integral_mono (hfs_int.sub hfs₀_int).norm ((hu_int.add hv_int).add hw_int) htri
      _ = (∫ x, (‖f (x - s) - g (x - s)‖ + ‖g (x - s) - g (x - s₀)‖) ∂volume) +
            (∫ x, ‖f (x - s₀) - g (x - s₀)‖ ∂volume) :=
          integral_add (hu_int.add hv_int) hw_int
      _ = (∫ x, ‖f (x - s) - g (x - s)‖ ∂volume) +
            (∫ x, ‖g (x - s) - g (x - s₀)‖ ∂volume) +
            (∫ x, ‖f (x - s₀) - g (x - s₀)‖ ∂volume) := by
          rw [integral_add hu_int hv_int]
  have hterm1 : ∫ x, ‖f (x - s) - g (x - s)‖ ∂volume ≤ ε / 4 := by
    rw [integral_sub_right_eq_self (fun x => ‖f x - g x‖) s]
    exact hg
  have hterm3 : ∫ x, ‖f (x - s₀) - g (x - s₀)‖ ∂volume ≤ ε / 4 := by
    rw [integral_sub_right_eq_self (fun x => ‖f x - g x‖) s₀]
    exact hg
  have hterm2 : ∫ x, ‖g (x - s) - g (x - s₀)‖ ∂volume ≤ ε / 4 := by
    calc ∫ x, ‖g (x - s) - g (x - s₀)‖ ∂volume
        ≤ ∫ _x : AddCircle T, (ε / (4 * T)) ∂volume := by
          refine integral_mono hv_int (integrable_const _) fun x => ?_
          have hdist : dist (x - s) (x - s₀) < δ := by
            simpa [dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev] using hs
          exact (by simpa [Real.dist_eq] using (hδ hdist).le : ‖g (x - s) - g (x - s₀)‖ ≤ ε / (4 * T))
      _ = ε / 4 := by
          rw [integral_const, smul_eq_mul, Measure.real, hvol_real]
          have hTne : T ≠ 0 := hT.out.ne'
          field_simp [hTne]
  linarith

/-- Fubini/Tonelli identity for the overlap measure of translates on `AddCircle T`. -/
theorem lintegral_measure_inter_vadd {E F : Set (AddCircle T)}
    (hE : MeasurableSet E) (hF : MeasurableSet F) :
    ∫⁻ s : AddCircle T, volume (E ∩ (s +ᵥ F)) ∂volume = volume E * volume F := by
  have hmeas_E : Measurable (fun p : AddCircle T × AddCircle T =>
      E.indicator (fun _ => (1 : ℝ≥0∞)) p.2) :=
    (measurable_const.indicator hE).comp measurable_snd
  have hmeas_F : Measurable (fun p : AddCircle T × AddCircle T =>
      F.indicator (fun _ => (1 : ℝ≥0∞)) (p.2 - p.1)) :=
    (measurable_const.indicator hF).comp (measurable_snd.sub measurable_fst)
  have hstep : ∀ s : AddCircle T,
      volume (E ∩ (s +ᵥ F)) =
        ∫⁻ x : AddCircle T,
          E.indicator (fun _ => (1 : ℝ≥0∞)) x * F.indicator (fun _ => (1 : ℝ≥0∞)) (x - s) ∂volume := by
    intro s
    rw [← lintegral_indicator_one (hE.inter (measurableSet_vadd hF s))]
    refine lintegral_congr fun x => indicator_inter_vadd_eq_mul E F s x
  simp_rw [hstep]
  rw [lintegral_lintegral_swap (hmeas_E.mul hmeas_F).aemeasurable]
  have hinner : ∀ x : AddCircle T,
      ∫⁻ s : AddCircle T,
        E.indicator (fun _ => (1 : ℝ≥0∞)) x * F.indicator (fun _ => (1 : ℝ≥0∞)) (x - s) ∂volume =
      E.indicator (fun _ => (1 : ℝ≥0∞)) x * volume F := by
    intro x
    have hmul := lintegral_const_mul (μ := volume)
      (E.indicator (fun _ => (1 : ℝ≥0∞)) x)
      (f := fun s : AddCircle T => F.indicator (fun _ => (1 : ℝ≥0∞)) (x - s))
      ((measurable_const.indicator hF).comp (measurable_const.sub measurable_id))
    rw [hmul]
    congr 1
    have hmp := measurePreserving_sub_left (T := T) x
    have hcomp := hmp.lintegral_comp
      (f := F.indicator (fun _ => (1 : ℝ≥0∞))) (measurable_const.indicator hF)
    rw [hcomp]
    exact lintegral_indicator_one hF
  simp_rw [hinner]
  rw [lintegral_mul_const _ (measurable_const.indicator hE)]
  congr 1
  exact lintegral_indicator_one hE

/-- Real-valued integral of overlap measure over all translates on `AddCircle T`. -/
theorem integral_measure_inter_vadd {E F : Set (AddCircle T)}
    (hE : MeasurableSet E) (hF : MeasurableSet F) :
    ∫ s : AddCircle T, (volume (E ∩ (s +ᵥ F))).toReal ∂volume =
      (volume E).toReal * (volume F).toReal := by
  have hcont := continuous_measure_inter_vadd hE hF
  have hae : AEStronglyMeasurable (fun s : AddCircle T => volume (E ∩ (s +ᵥ F))) volume := by
    have : (fun s : AddCircle T => volume (E ∩ (s +ᵥ F))) =
        fun s => ENNReal.ofReal (volume (E ∩ (s +ᵥ F))).toReal := by
      ext s; exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    rw [this]
    exact (ENNReal.continuous_ofReal.comp hcont).aestronglyMeasurable
  have hfin : ∀ᵐ s : AddCircle T ∂volume, volume (E ∩ (s +ᵥ F)) < ∞ :=
    ae_of_all _ fun s => measure_lt_top _ _
  rw [integral_toReal hae.aemeasurable hfin, lintegral_measure_inter_vadd hE hF,
    ENNReal.toReal_mul]

/-- By averaging and the intermediate value theorem on the connected circle `AddCircle T`,
some translate `s +ᵥ F` intersects `E` in exactly the mean measure `(μ E)(μ F) / T`. -/
theorem exists_vadd_measure_inter_eq {E F : Set (AddCircle T)}
    (hE : MeasurableSet E) (hF : MeasurableSet F) :
    ∃ s : AddCircle T,
      (volume (E ∩ (s +ᵥ F))).toReal = (volume E).toReal * (volume F).toReal / T := by
  set φ : AddCircle T → ℝ := fun s => (volume (E ∩ (s +ᵥ F))).toReal
  set c : ℝ := (volume E).toReal * (volume F).toReal / T
  have hcont : Continuous φ := continuous_measure_inter_vadd hE hF
  have hint_φ : Integrable φ volume := hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace φ)
  have hT_pos : 0 < T := hT.out
  have hvol : (volume (Set.univ : Set (AddCircle T))).toReal = T := by
    rw [AddCircle.measure_univ, ENNReal.toReal_ofReal hT_pos.le]
  have havg : ∫ s : AddCircle T, φ s ∂volume = T * c := by
    rw [integral_measure_inter_vadd hE hF]
    have hTne : T ≠ 0 := hT_pos.ne'
    dsimp [c]; field_simp [hTne]
  have hex_le : ∃ s₁ : AddCircle T, φ s₁ ≤ c := by
    obtain ⟨s₁, _, hs₁⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
    refine ⟨s₁, ?_⟩
    have hle : T * φ s₁ ≤ T * c := by
      calc T * φ s₁ = ∫ _s : AddCircle T, φ s₁ ∂volume := by
            rw [integral_const, smul_eq_mul, Measure.real, hvol]
        _ ≤ ∫ s : AddCircle T, φ s ∂volume :=
            integral_mono (integrable_const _) hint_φ fun s => hs₁ (mem_univ s)
        _ = T * c := havg
    exact le_of_mul_le_mul_left hle hT_pos
  have hex_ge : ∃ s₂ : AddCircle T, c ≤ φ s₂ := by
    obtain ⟨s₂, _, hs₂⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
    refine ⟨s₂, ?_⟩
    have hle : T * c ≤ T * φ s₂ := by
      calc T * c = ∫ s : AddCircle T, φ s ∂volume := havg.symm
        _ ≤ ∫ _s : AddCircle T, φ s₂ ∂volume :=
            integral_mono hint_φ (integrable_const _) fun s => hs₂ (mem_univ s)
        _ = T * φ s₂ := by
            rw [integral_const, smul_eq_mul, Measure.real, hvol]
    exact le_of_mul_le_mul_left hle hT_pos
  obtain ⟨s₁, hs₁⟩ := hex_le
  obtain ⟨s₂, hs₂⟩ := hex_ge
  have hmem : c ∈ Set.Icc (φ s₁) (φ s₂) := ⟨hs₁, hs₂⟩
  obtain ⟨s, hs⟩ := intermediate_value_univ s₁ s₂ hcont hmem
  exact ⟨s, hs⟩

/-- If two subsets of `AddCircle T` (with `F` measurable) have measures summing to strictly more
than `T`, then their sumset is the entire circle. -/
theorem add_eq_univ_of_measure_add_gt {E F : Set (AddCircle T)}
    (hF : MeasurableSet F)
    (hgt : ENNReal.ofReal T < volume E + volume F) :
    E + F = Set.univ := by
  ext t
  simp only [mem_univ, iff_true]
  set G : Set (AddCircle T) := (fun y : AddCircle T => t - y) '' F
  have hG_meas : MeasurableSet G := by
    have : G = (fun x : AddCircle T => t - x) ⁻¹' F := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; simpa [sub_sub_cancel] using hy
      · intro hx; exact ⟨t - x, hx, sub_sub_cancel t x⟩
    rw [this]
    exact hF.preimage (measurable_const.sub measurable_id)
  have hG_vol : volume G = volume F := by
    have : G = (fun x : AddCircle T => t - x) ⁻¹' F := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; simpa [sub_sub_cancel] using hy
      · intro hx; exact ⟨t - x, hx, sub_sub_cancel t x⟩
    rw [this]
    exact (measurePreserving_sub_left (T := T) t).measure_preimage hF.nullMeasurableSet
  have hne : (E ∩ G).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hunion : volume (E ∪ G) = volume E + volume G := by
      have h := measure_union_add_inter (μ := volume) E hG_meas
      rw [hemp, measure_empty, add_zero] at h
      exact h
    have hle : volume (E ∪ G) ≤ ENNReal.ofReal T := by
      calc volume (E ∪ G) ≤ volume (Set.univ : Set (AddCircle T)) := measure_mono (subset_univ _)
        _ = ENNReal.ofReal T := AddCircle.measure_univ T
    rw [hunion, hG_vol] at hle
    exact not_lt_of_ge hle hgt
  obtain ⟨x, hxE, y, hyF, hxy⟩ := hne
  refine ⟨x, hxE, y, hyF, ?_⟩
  dsimp only at hxy
  rw [← hxy]
  abel_nf

private structure DysonState (T : ℝ) [Fact (0 < T)] (E₀ F₀ : Set (AddCircle T)) where
  E : Set (AddCircle T)
  F : Set (AddCircle T)
  t : AddCircle T
  hE_meas : MeasurableSet E
  hF_meas : MeasurableSet F
  hE_pos : 0 < volume E
  hF_pos : 0 < volume F
  hsum_eq : volume E + volume F = volume E₀ + volume F₀
  hsub : E + F ⊆ t +ᵥ (E₀ + F₀)

private noncomputable def dysonStep {E₀ F₀ : Set (AddCircle T)}
    (st : DysonState T E₀ F₀) : DysonState T E₀ F₀ :=
  let s : AddCircle T := (exists_vadd_measure_inter_eq st.hE_meas st.hF_meas).choose
  let hs : (volume (st.E ∩ (s +ᵥ st.F))).toReal =
      (volume st.E).toReal * (volume st.F).toReal / T :=
    (exists_vadd_measure_inter_eq st.hE_meas st.hF_meas).choose_spec
  let F' : Set (AddCircle T) := s +ᵥ st.F
  have hF'_meas : MeasurableSet F' := measurableSet_vadd st.hF_meas s
  have hE'_meas : MeasurableSet (st.E ∪ F') := st.hE_meas.union hF'_meas
  have hI'_meas : MeasurableSet (st.E ∩ F') := st.hE_meas.inter hF'_meas
  have hE'_pos : 0 < volume (st.E ∪ F') := lt_of_lt_of_le st.hE_pos (measure_mono subset_union_left)
  have hI'_pos : 0 < volume (st.E ∩ F') := by
    have hpos_real : 0 < (volume (st.E ∩ F')).toReal := by
      rw [hs]
      have hEa : 0 < (volume st.E).toReal :=
        ENNReal.toReal_pos st.hE_pos.ne' (measure_ne_top _ _)
      have hFb : 0 < (volume st.F).toReal :=
        ENNReal.toReal_pos st.hF_pos.ne' (measure_ne_top _ _)
      have hT0 : 0 < T := hT.out
      positivity
    by_contra h
    have h0 : volume (st.E ∩ F') = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt h)
    rw [h0, ENNReal.toReal_zero] at hpos_real
    linarith
  have hsum : volume (st.E ∪ F') + volume (st.E ∩ F') = volume E₀ + volume F₀ := by
    rw [measure_union_add_inter (μ := volume) st.E hF'_meas, measure_vadd, st.hsum_eq]
  have hsub : (st.E ∪ F') + (st.E ∩ F') ⊆ (s + st.t) +ᵥ (E₀ + F₀) := by
    rintro z ⟨x, hx, y, hy, rfl⟩
    have hmem : x + y ∈ st.E + F' := by
      rcases hx with hxE | hxF'
      · exact ⟨x, hxE, y, hy.2, rfl⟩
      · exact ⟨y, hy.1, x, hxF', add_comm y x⟩
    obtain ⟨u, huE, w, ⟨v, hvF, rfl⟩, huw⟩ := hmem
    have huv : u + v ∈ st.t +ᵥ (E₀ + F₀) := st.hsub ⟨u, huE, v, hvF, rfl⟩
    obtain ⟨p, hp, hpt⟩ := huv
    refine ⟨p, hp, ?_⟩
    change (s + st.t) + p = x + y
    change st.t + p = u + v at hpt
    change u + (s + v) = x + y at huw
    rw [← huw, add_assoc, hpt]
    abel
  { E := st.E ∪ F'
    F := st.E ∩ F'
    t := s + st.t
    hE_meas := hE'_meas
    hF_meas := hI'_meas
    hE_pos := hE'_pos
    hF_pos := hI'_pos
    hsum_eq := hsum
    hsub := hsub }

/-- **Raikov's Theorem on the Circle (1939)**, producing a measurable witness inside `E + F`.
For any nonempty measurable subsets `E, F ⊆ AddCircle T`, there exists a measurable set
`M ⊆ E + F` whose measure is at least `min (ENNReal.ofReal T) (volume E + volume F)`. -/
theorem raikov_exists_measurable_subset {E F : Set (AddCircle T)}
    (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hEne : E.Nonempty) (hFne : F.Nonempty) :
    ∃ M ⊆ E + F, MeasurableSet M ∧ min (ENNReal.ofReal T) (volume E + volume F) ≤ volume M := by
  by_cases hE0 : volume E = 0
  · obtain ⟨x, hx⟩ := hEne
    refine ⟨x +ᵥ F, ?_, measurableSet_vadd hF x, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩; exact ⟨x, hx, y, hy, rfl⟩
    · rw [measure_vadd, hE0, zero_add]
      exact min_le_right _ _
  by_cases hF0 : volume F = 0
  · obtain ⟨y, hy⟩ := hFne
    refine ⟨y +ᵥ E, ?_, measurableSet_vadd hE y, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, y, hy, add_comm x y⟩
    · rw [measure_vadd, hF0, add_zero]
      exact min_le_right _ _
  by_cases hgt : ENNReal.ofReal T < volume E + volume F
  · refine ⟨Set.univ, ?_, MeasurableSet.univ, ?_⟩
    · rw [add_eq_univ_of_measure_add_gt hF hgt]
    · rw [AddCircle.measure_univ]
      exact min_le_left _ _
  push Not at hgt
  have hE_pos : 0 < volume E := pos_iff_ne_zero.mpr hE0
  have hF_pos : 0 < volume F := pos_iff_ne_zero.mpr hF0
  have hT_pos : 0 < T := hT.out
  let st₀ : DysonState T E F :=
    { E := E
      F := F
      t := 0
      hE_meas := hE
      hF_meas := hF
      hE_pos := hE_pos
      hF_pos := hF_pos
      hsum_eq := rfl
      hsub := by simp }
  let seq : ℕ → DysonState T E F := fun k => Nat.iterate dysonStep k st₀
  let a : ℕ → ℝ := fun k => (volume (seq k).E).toReal / T
  let b : ℕ → ℝ := fun k => (volume (seq k).F).toReal / T
  have hb_step : ∀ k, b (k + 1) = a k * b k := by
    intro k
    have hsucc : seq (k + 1) = dysonStep (seq k) := Function.iterate_succ_apply' dysonStep k st₀
    have hspec : (volume (seq (k + 1)).F).toReal =
        (volume (seq k).E).toReal * (volume (seq k).F).toReal / T := by
      rw [hsucc]
      exact (exists_vadd_measure_inter_eq (seq k).hE_meas (seq k).hF_meas).choose_spec
    dsimp [a, b]
    rw [hspec]
    have hTne : T ≠ 0 := hT_pos.ne'
    field_simp [hTne]
  have hab_sum : ∀ k, a k + b k = a 0 + b 0 := by
    intro k
    have hsum : (volume (seq k).E).toReal + (volume (seq k).F).toReal =
        (volume E).toReal + (volume F).toReal := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
          ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
          (seq k).hsum_eq]
    dsimp [a, b]
    change (volume (seq k).E).toReal / T + (volume (seq k).F).toReal / T =
      (volume E).toReal / T + (volume F).toReal / T
    rw [← add_div, ← add_div, hsum]
  have hab_le_one : a 0 + b 0 ≤ 1 := by
    have hsum_real : (volume E).toReal + (volume F).toReal ≤ T := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hgt
      rwa [ENNReal.toReal_ofReal hT_pos.le] at h
    dsimp [a, b]
    change (volume E).toReal / T + (volume F).toReal / T ≤ 1
    rw [← add_div, div_le_one hT_pos]
    exact hsum_real
  have ha_pos : ∀ k, 0 < a k := fun k =>
    div_pos (ENNReal.toReal_pos (seq k).hE_pos.ne' (measure_ne_top _ _)) hT_pos
  have hb_pos : ∀ k, 0 < b k := fun k =>
    div_pos (ENNReal.toReal_pos (seq k).hF_pos.ne' (measure_ne_top _ _)) hT_pos
  have ha_le_one : ∀ k, a k ≤ 1 := fun k => by linarith [hab_sum k, hb_pos k]
  have ha_step : ∀ k, a (k + 1) = a k + b k - a k * b k := fun k => by
    linarith [hab_sum (k + 1), hab_sum k, hb_step k]
  have ha_mono : Monotone a := monotone_nat_of_le_succ fun k => by
    rw [ha_step k]
    nlinarith [hb_pos k, ha_le_one k]
  have hb_anti : Antitone b := antitone_nat_of_succ_le fun k => by
    rw [hb_step k]
    nlinarith [hb_pos k, ha_le_one k]
  have ha_bdd : BddAbove (range a) := ⟨1, by rintro _ ⟨k, rfl⟩; exact ha_le_one k⟩
  have hb_bdd : BddBelow (range b) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (hb_pos k).le⟩
  set a_lim : ℝ := ⨆ k, a k
  set b_lim : ℝ := ⨅ k, b k
  have ha_tend : Tendsto a atTop (𝓝 a_lim) := tendsto_atTop_ciSup ha_mono ha_bdd
  have hb_tend : Tendsto b atTop (𝓝 b_lim) := tendsto_atTop_ciInf hb_anti hb_bdd
  have hlim_mul : b_lim = a_lim * b_lim := by
    have h1 : Tendsto (fun k => b (k + 1)) atTop (𝓝 b_lim) :=
      hb_tend.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun k => a k * b k) atTop (𝓝 (a_lim * b_lim)) :=
      ha_tend.mul hb_tend
    exact tendsto_nhds_unique h1 (h2.congr fun k => (hb_step k).symm)
  have hlim_sum : a_lim + b_lim = a 0 + b 0 := by
    have h := ha_tend.add hb_tend
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun k => (hab_sum k).symm)
  have hb_nonneg : 0 ≤ b_lim := le_ciInf fun k => (hb_pos k).le
  have hb_lim_zero : b_lim = 0 := by
    by_contra hne
    have hpos : 0 < b_lim := lt_of_le_of_ne hb_nonneg (Ne.symm hne)
    have ha_eq : a_lim = 1 := by nlinarith
    linarith
  have ha_lim_eq : a_lim = a 0 + b 0 := by linarith
  have hF_ne : ∀ k, (seq k).F.Nonempty := fun k => by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have := (seq k).hF_pos
    rw [hemp, measure_empty] at this
    exact lt_irrefl _ this
  let y : ℕ → AddCircle T := fun k => (hF_ne k).choose
  have hy_mem : ∀ k, y k ∈ (seq k).F := fun k => (hF_ne k).choose_spec
  let M_seq : ℕ → Set (AddCircle T) := fun k => (y k - (seq k).t) +ᵥ (seq k).E
  have hM_sub : ∀ k, M_seq k ⊆ E + F := by
    intro k z hz
    obtain ⟨x, hxE, rfl⟩ := hz
    have hxy : x + y k ∈ (seq k).t +ᵥ (E + F) := (seq k).hsub ⟨x, hxE, y k, hy_mem k, rfl⟩
    obtain ⟨p, hp, hpt⟩ := hxy
    have heq : (y k - (seq k).t) + x = p := by
      change (seq k).t + p = x + y k at hpt
      have hsub := congrArg (fun w => w - (seq k).t) hpt
      have hL : (seq k).t + p - (seq k).t = p := by abel
      have hR : x + y k - (seq k).t = (y k - (seq k).t) + x := by abel
      rw [hL, hR] at hsub
      exact hsub.symm
    change (y k - (seq k).t) + x ∈ E + F
    rwa [heq]
  have hM_meas : ∀ k, MeasurableSet (M_seq k) := fun k => measurableSet_vadd (seq k).hE_meas _
  refine ⟨⋃ k : ℕ, M_seq k, iUnion_subset hM_sub, MeasurableSet.iUnion hM_meas, ?_⟩
  rw [min_eq_right hgt]
  have htarget : ENNReal.ofReal (T * a_lim) = volume E + volume F := by
    rw [ha_lim_eq]
    dsimp [a, b]
    change ENNReal.ofReal (T * ((volume E).toReal / T + (volume F).toReal / T)) = _
    rw [← add_div, mul_div_cancel₀ _ hT_pos.ne',
        ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)]
  rw [← htarget]
  have htend_vol : Tendsto (fun k => ENNReal.ofReal (T * a k)) atTop
      (𝓝 (ENNReal.ofReal (T * a_lim))) :=
    ENNReal.tendsto_ofReal (tendsto_const_nhds.mul ha_tend)
  refine le_of_tendsto' htend_vol fun k => ?_
  have heq : ENNReal.ofReal (T * a k) = volume (M_seq k) := by
    dsimp [a, M_seq]
    rw [measure_vadd, mul_div_cancel₀ _ hT_pos.ne', ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [heq]
  exact measure_mono (subset_iUnion M_seq k)

/-- **Raikov's Theorem on the Circle (1939)** for outer measure `volume`. -/
theorem raikov_measure_add {E F : Set (AddCircle T)}
    (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hEne : E.Nonempty) (hFne : F.Nonempty) :
    min (ENNReal.ofReal T) (volume E + volume F) ≤ volume (E + F) := by
  obtain ⟨M, hMsub, _, hMvol⟩ := raikov_exists_measurable_subset hE hF hEne hFne
  exact hMvol.trans (measure_mono hMsub)

/-- **Raikov's Theorem on the Circle (1939)** for Lebesgue inner measure. -/
theorem raikov_inner_measure_add {E F : Set (AddCircle T)}
    (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hEne : E.Nonempty) (hFne : F.Nonempty) :
    min (ENNReal.ofReal T) (volume E + volume F) ≤
      ⨆ (M : Set (AddCircle T)) (_ : M ⊆ E + F) (_ : MeasurableSet M), volume M := by
  obtain ⟨M, hMsub, hMmeas, hMvol⟩ := raikov_exists_measurable_subset hE hF hEne hFne
  exact hMvol.trans (le_iSup_of_le M (le_iSup_of_le hMsub (le_iSup_of_le hMmeas le_rfl)))

/-- Strengthening of `raikov_exists_measurable_subset` guaranteeing that the measurable witness `M`
is also nonempty. -/
theorem raikov_exists_nonempty_measurable_subset {E F : Set (AddCircle T)}
    (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hEne : E.Nonempty) (hFne : F.Nonempty) :
    ∃ M ⊆ E + F, MeasurableSet M ∧ M.Nonempty ∧
      min (ENNReal.ofReal T) (volume E + volume F) ≤ volume M := by
  obtain ⟨M, hMsub, hMmeas, hMvol⟩ := raikov_exists_measurable_subset hE hF hEne hFne
  obtain ⟨x, hx⟩ := hEne
  obtain ⟨y, hy⟩ := hFne
  refine ⟨insert (x + y) M, ?_, hMmeas.insert (x + y), insert_nonempty _ _, ?_⟩
  · exact insert_subset ⟨x, hx, y, hy, rfl⟩ hMsub
  · exact hMvol.trans (measure_mono (subset_insert _ _))

/-- **Iterated `r`-fold Raikov Theorem on `AddCircle T`**.
For `r ≥ 1` nonempty measurable sets `E₀, ..., E_{r-1} ⊆ AddCircle T`, their sumset contains a
nonempty measurable subset `M` of measure at least `min (ENNReal.ofReal T) (∑ j, volume (E j))`. -/
theorem raikov_fin_sum {r : ℕ} (hr : 1 ≤ r) (E : Fin r → Set (AddCircle T))
    (hmeas : ∀ j, MeasurableSet (E j)) (hne : ∀ j, (E j).Nonempty) :
    ∃ M ⊆ {z : AddCircle T | ∃ x : Fin r → AddCircle T, (∀ j, x j ∈ E j) ∧ ∑ j, x j = z},
      MeasurableSet M ∧ M.Nonempty ∧
      min (ENNReal.ofReal T) (∑ j : Fin r, volume (E j)) ≤ volume M := by
  induction r with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      refine ⟨E 0, ?_, hmeas 0, hne 0, ?_⟩
      · intro z hz
        exact ⟨fun _ => z, fun j => by rw [Fin.eq_zero j]; exact hz, by simp⟩
      · rw [Fin.sum_univ_one]
        exact min_le_right _ _
    · have hm_pos : 1 ≤ m := by omega
      let E' : Fin m → Set (AddCircle T) := fun j => E j.castSucc
      obtain ⟨M₁, hM₁_sub, hM₁_meas, hM₁_ne, hM₁_vol⟩ :=
        ih hm_pos E' (fun j => hmeas j.castSucc) (fun j => hne j.castSucc)
      obtain ⟨M, hM_sub, hM_meas, hM_ne, hM_vol⟩ :=
        raikov_exists_nonempty_measurable_subset hM₁_meas (hmeas (Fin.last m))
          hM₁_ne (hne (Fin.last m))
      refine ⟨M, ?_, hM_meas, hM_ne, ?_⟩
      · intro z hz
        obtain ⟨u, hu, v, hv, rfl⟩ := hM_sub hz
        obtain ⟨x', hx', hsum'⟩ := hM₁_sub hu
        refine ⟨Fin.snoc x' v, ?_, ?_⟩
        · intro j
          refine Fin.lastCases ?_ ?_ j
          · simpa [Fin.snoc_last] using hv
          · intro j'
            simpa [Fin.snoc_castSucc] using hx' j'
        · rw [Fin.sum_univ_castSucc]
          simp [Fin.snoc_castSucc, Fin.snoc_last, hsum']
      · rw [Fin.sum_univ_castSucc]
        set S : ℝ≥0∞ := ∑ j : Fin m, volume (E j.castSucc)
        set a : ℝ≥0∞ := volume (E (Fin.last m))
        have hmin_eq : min (ENNReal.ofReal T) (min (ENNReal.ofReal T) S + a) =
            min (ENNReal.ofReal T) (S + a) := by
          rcases le_total S (ENNReal.ofReal T) with hle | hge
          · rw [min_eq_right hle]
          · rw [min_eq_left hge,
                min_eq_left (le_self_add : ENNReal.ofReal T ≤ ENNReal.ofReal T + a),
                min_eq_left (hge.trans le_self_add)]
        calc min (ENNReal.ofReal T) (S + a)
            = min (ENNReal.ofReal T) (min (ENNReal.ofReal T) S + a) := hmin_eq.symm
          _ ≤ min (ENNReal.ofReal T) (volume M₁ + a) :=
              min_le_min_left _ (by gcongr)
          _ ≤ volume M := hM_vol

end AddCircle
