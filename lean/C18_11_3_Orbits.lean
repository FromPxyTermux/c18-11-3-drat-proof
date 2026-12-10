import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import C18_11_3_Lemma1
import C18_11_3_OrbitsData

/-!
# Exact `S_5 × S_17` 92-Orbit Classification & End-to-End Reduction for `C(18, 11, 3) > 9`

This module formalizes Step 3 of the proof of `C(18, 11, 3) = 10` completely in Lean 4's kernel
(no `sorry`, no `native_decide`, no `bv_decide`, no extra axioms):

1. **`ValidTop5`**: Exact specification of a valid 5-block derived-design multiplicity vector
   `n : ℕ → ℕ` on the 32 subsets of `{0..4}`.
2. **`validTop5_equiv_orbits92` (Completeness)**: Every `n` satisfying `ValidTop5 n` is
   `S_5`-equivalent to one of the **92** canonical orbits in `OrbitsData.orbits92` (matching
   `proof_c18_11_3/top5_orbits.txt` bit-for-bit).
3. **`orbits92_sound` & `orbits92_pairwise_nonisomorphic` (Soundness & Exact Count)**:
   Every orbit in `orbits92` satisfies `ValidTop5`, and no two distinct orbits in `orbits92` are
   `S_5`-equivalent.
4. **`covering9_reduces_to_orbits92` (End-to-End Reduction)**:
   Given ANY 9-block `(18, 11, 3)`-covering `B : Fin 9 → Finset (Fin 18)`, there exist a
   degree-5 point `p₀`, an ordering of its 5 incident blocks `eB : Fin 5 ↪ Fin 9`, an ordering of
   the remaining 17 points `eQ : Fin 17 ≃ {q : Fin 18 // q ≠ p₀}`, and an orbit `o ∈ orbits92`
   such that the top `5 × 17` incidence matrix of `B` equals `o`.
-/

namespace CoveringDesign.Orbits

open Finset CoveringDesign CoveringDesign.OrbitsData

/-! ### 1. Specification of `ValidTop5` and the `S_5` action -/

/-- A multiplicity vector `n : ℕ → ℕ` on 5-bit masks `0..31` is a valid top-half configuration
iff it represents 17 pairwise-intersecting subsets of `{0..4}` with uniform block degree 10. -/
structure ValidTop5 (n : ℕ → ℕ) : Prop where
  hsum  : ∑ A ∈ range 32, n A = 17
  hrow  : ∀ i < 5, ∑ A ∈ (range 32).filter (fun A => A.testBit i), n A = 10
  hdisj : ∀ A < 32, ∀ B < 32, A &&& B = 0 → n A = 0 ∨ n B = 0

private theorem aux5 : ∀ b0 b1 b2 b3 b4 : Bool,
    let m := b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat
    m < 32 ∧ m.testBit 0 = b0 ∧ m.testBit 1 = b1 ∧ m.testBit 2 = b2 ∧
      m.testBit 3 = b3 ∧ m.testBit 4 = b4 := by
  decide

private theorem eq_of_testBit5 {a b : ℕ} (ha : a < 32) (hb : b < 32)
    (h : ∀ i : Fin 5, a.testBit i = b.testBit i) : a = b := by
  have key : ∀ x < 32, ∀ y < 32,
      (x.testBit 0 = y.testBit 0 ∧ x.testBit 1 = y.testBit 1 ∧
       x.testBit 2 = y.testBit 2 ∧ x.testBit 3 = y.testBit 3 ∧
       x.testBit 4 = y.testBit 4) → x = y := by decide
  exact key a ha b hb ⟨h 0, h 1, h 2, h 3, h 4⟩

private theorem and_eq_zero_iff5 {a b : ℕ} (ha : a < 32) (hb : b < 32) :
    a &&& b = 0 ↔ ∀ i : Fin 5, ¬(a.testBit i = true ∧ b.testBit i = true) := by
  have key : ∀ x < 32, ∀ y < 32,
      (x &&& y = 0 ↔
        (¬(x.testBit 0 = true ∧ y.testBit 0 = true)) ∧
        (¬(x.testBit 1 = true ∧ y.testBit 1 = true)) ∧
        (¬(x.testBit 2 = true ∧ y.testBit 2 = true)) ∧
        (¬(x.testBit 3 = true ∧ y.testBit 3 = true)) ∧
        (¬(x.testBit 4 = true ∧ y.testBit 4 = true))) := by decide
  rw [key a ha b hb]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩ i; fin_cases i <;> assumption
  · intro h; exact ⟨h 0, h 1, h 2, h 3, h 4⟩

/-- Apply `σ ∈ S_5` to a 5-bit mask `m`: bit `c` of `permMask σ m` equals bit `σ.symm c` of `m`. -/
def permMask (σ : Equiv.Perm (Fin 5)) (m : ℕ) : ℕ :=
  (m.testBit (σ.symm 0)).toNat +
  2 * (m.testBit (σ.symm 1)).toNat +
  4 * (m.testBit (σ.symm 2)).toNat +
  8 * (m.testBit (σ.symm 3)).toNat +
  16 * (m.testBit (σ.symm 4)).toNat

theorem permMask_lt (σ : Equiv.Perm (Fin 5)) (m : ℕ) : permMask σ m < 32 :=
  (aux5 _ _ _ _ _).1

theorem permMask_testBit (σ : Equiv.Perm (Fin 5)) (m : ℕ) (c : Fin 5) :
    (permMask σ m).testBit c = m.testBit (σ.symm c) := by
  have h := aux5 (m.testBit (σ.symm 0)) (m.testBit (σ.symm 1)) (m.testBit (σ.symm 2))
    (m.testBit (σ.symm 3)) (m.testBit (σ.symm 4))
  fin_cases c
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2

theorem permMask_symm_left (σ : Equiv.Perm (Fin 5)) {m : ℕ} (hm : m < 32) :
    permMask σ.symm (permMask σ m) = m := by
  apply eq_of_testBit5 (permMask_lt _ _) hm
  intro i
  rw [permMask_testBit, permMask_testBit]
  simp

theorem permMask_symm_right (σ : Equiv.Perm (Fin 5)) {m : ℕ} (hm : m < 32) :
    permMask σ (permMask σ.symm m) = m := by
  simpa using permMask_symm_left σ.symm hm

theorem permMask_trans (σ τ : Equiv.Perm (Fin 5)) {m : ℕ} (_hm : m < 32) :
    permMask (σ.trans τ) m = permMask τ (permMask σ m) := by
  apply eq_of_testBit5 (permMask_lt _ _) (permMask_lt _ _)
  intro i
  rw [permMask_testBit, permMask_testBit, permMask_testBit]
  rfl

theorem permMask_and_zero (σ : Equiv.Perm (Fin 5)) {a b : ℕ} (ha : a < 32) (hb : b < 32) :
    permMask σ a &&& permMask σ b = 0 ↔ a &&& b = 0 := by
  rw [and_eq_zero_iff5 (permMask_lt _ _) (permMask_lt _ _), and_eq_zero_iff5 ha hb]
  constructor
  · intro h i
    have hi := h (σ i)
    rwa [permMask_testBit, permMask_testBit, Equiv.symm_apply_apply] at hi
  · intro h i
    rw [permMask_testBit, permMask_testBit]
    exact h (σ.symm i)

/-- Action of `σ ∈ S_5` on a count vector `n : ℕ → ℕ`: entry `permMask σ m` gets `n m`. -/
def permCount (σ : Equiv.Perm (Fin 5)) (n : ℕ → ℕ) (m : ℕ) : ℕ :=
  n (permMask σ.symm m)

theorem permCount_trans (σ τ : Equiv.Perm (Fin 5)) (n : ℕ → ℕ) {m : ℕ} (hm : m < 32) :
    permCount (σ.trans τ) n m = permCount τ (permCount σ n) m := by
  simp only [permCount]
  congr 1
  have : (σ.trans τ).symm = τ.symm.trans σ.symm := rfl
  rw [this, permMask_trans _ _ hm]

theorem permCount_symm_left (σ : Equiv.Perm (Fin 5)) (n : ℕ → ℕ) {m : ℕ} (hm : m < 32) :
    permCount σ.symm (permCount σ n) m = n m := by
  simp only [permCount, Equiv.symm_symm]
  rw [permMask_symm_left σ hm]

theorem validTop5_permCount (σ : Equiv.Perm (Fin 5)) {n : ℕ → ℕ} (hn : ValidTop5 n) :
    ValidTop5 (permCount σ n) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← hn.hsum]
    refine Finset.sum_nbij (permMask σ.symm) ?_ ?_ ?_ ?_
    · intro a _; exact mem_range.2 (permMask_lt _ _)
    · intro a ha b hb hab
      have ha' := mem_range.1 ha; have hb' := mem_range.1 hb
      have := congrArg (permMask σ) hab
      rwa [permMask_symm_right σ ha', permMask_symm_right σ hb'] at this
    · intro b hb
      have hb' := mem_range.1 hb
      exact ⟨permMask σ b, mem_range.2 (permMask_lt _ _), permMask_symm_left σ hb'⟩
    · intro _ _; rfl
  · intro i hi
    have hi' : (σ.symm ⟨i, hi⟩).val < 5 := (σ.symm ⟨i, hi⟩).isLt
    rw [← hn.hrow (σ.symm ⟨i, hi⟩).val hi']
    refine Finset.sum_nbij (permMask σ.symm) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [mem_filter, mem_range] at ha ⊢
      refine ⟨permMask_lt _ _, ?_⟩
      have := permMask_testBit σ.symm a (σ.symm ⟨i, hi⟩)
      simp only [Equiv.symm_symm, Equiv.apply_symm_apply] at this
      rw [this]; exact ha.2
    · intro a ha b hb hab
      have ha' := mem_range.1 (mem_filter.1 ha).1
      have hb' := mem_range.1 (mem_filter.1 hb).1
      have := congrArg (permMask σ) hab
      rwa [permMask_symm_right σ ha', permMask_symm_right σ hb'] at this
    · intro b hb
      simp only [mem_coe, mem_filter, mem_range] at hb
      refine ⟨permMask σ b, ?_, permMask_symm_left σ hb.1⟩
      simp only [mem_coe, mem_filter, mem_range]
      refine ⟨permMask_lt _ _, ?_⟩
      have := permMask_testBit σ b ⟨i, hi⟩
      rw [this]; exact hb.2
    · intro _ _; rfl
  · intro A hA B hB hAB
    apply hn.hdisj (permMask σ.symm A) (permMask_lt _ _) (permMask σ.symm B) (permMask_lt _ _)
    exact (permMask_and_zero σ.symm hA hB).2 hAB

/-! ### 2. Bridging `OrbitsData.allPerms5` and `Equiv.Perm (Fin 5)` -/

private theorem allPerms5_bijection :
    (List.range 120).all (fun pi =>
      let p := allPerms5[pi]!
      let pinv := invPerm5 p
      (List.range 5).all fun i =>
        p[i]! < 5 && pinv[i]! < 5 && pinv[p[i]!]! == i && p[pinv[i]!]! == i) = true := by
  decide +kernel

/-- The `Equiv.Perm (Fin 5)` corresponding to `allPerms5[pi]!` for `pi < 120`. -/
def perm5OfIdx (pi : ℕ) (hpi : pi < 120) : Equiv.Perm (Fin 5) :=
  let p := allPerms5[pi]!
  let pinv := invPerm5 p
  have hrow : ∀ i < 5, p[i]! < 5 ∧ pinv[i]! < 5 ∧ pinv[p[i]!]! = i ∧ p[pinv[i]!]! = i := by
    intro i hi
    have h := allPerms5_bijection
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    have := h pi hpi i hi
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  { toFun := fun i => ⟨p[i.val]!, (hrow i.val i.isLt).1⟩
    invFun := fun i => ⟨pinv[i.val]!, (hrow i.val i.isLt).2.1⟩
    left_inv := fun i => Fin.ext (hrow i.val i.isLt).2.2.1
    right_inv := fun i => Fin.ext (hrow i.val i.isLt).2.2.2 }

private theorem permMaskL_inv_eq :
    (List.range 120).all (fun pi =>
      let p := allPerms5[pi]!
      let pinv := invPerm5 p
      (List.range 32).all fun m =>
        let pm := (m.testBit pinv[0]!).toNat + 2 * (m.testBit pinv[1]!).toNat +
          4 * (m.testBit pinv[2]!).toNat + 8 * (m.testBit pinv[3]!).toNat +
          16 * (m.testBit pinv[4]!).toNat
        pm == permMaskL p m &&
        ((m.testBit p[0]!).toNat + 2 * (m.testBit p[1]!).toNat +
          4 * (m.testBit p[2]!).toNat + 8 * (m.testBit p[3]!).toNat +
          16 * (m.testBit p[4]!).toNat == permMaskL pinv m)) = true := by
  decide +kernel

theorem permMask_ofIdx (pi : ℕ) (hpi : pi < 120) {m : ℕ} (hm : m < 32) :
    permMask (perm5OfIdx pi hpi) m = permMaskL (allPerms5[pi]!) m := by
  have h := permMaskL_inv_eq
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
  exact (h pi hpi m hm).1

theorem permMask_symm_ofIdx (pi : ℕ) (hpi : pi < 120) {m : ℕ} (hm : m < 32) :
    permMask (perm5OfIdx pi hpi).symm m = permMaskL (invPerm5 (allPerms5[pi]!)) m := by
  have h := permMaskL_inv_eq
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
  exact (h pi hpi m hm).2

/-- Length-32 list representation of a count function `n : ℕ → ℕ`. -/
def vecOfFn (n : ℕ → ℕ) : List ℕ := (List.range 32).map n

theorem vecOfFn_getElem! (n : ℕ → ℕ) {m : ℕ} (hm : m < 32) : (vecOfFn n)[m]! = n m := by
  simp [vecOfFn, hm]

private theorem permVec_getElem! (p v : List ℕ) {m : ℕ} (hm : m < 32) :
    (permVec p v)[m]! = v[permMaskL (invPerm5 p) m]! := by
  simp [permVec, hm]

/-- Every solution verified by `checkCerts` is `S_5`-equivalent to an orbit in `orbits92`. -/
theorem exists_orbit_of_checkCerts {sols : List (List ℕ)} {wits : List (ℕ × ℕ)}
    (hcert : checkCerts sols wits = true) {n : ℕ → ℕ} (hmem : vecOfFn n ∈ sols) :
    ∃ (σ : Equiv.Perm (Fin 5)) (o : List ℕ), o ∈ orbits92 ∧
      ∀ A < 32, permCount σ n A = o.count A := by
  simp only [checkCerts, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcert
  obtain ⟨hlen, hall⟩ := hcert
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hmem
  have hzip_len : (sols.zip wits).length = sols.length := by simp [hlen]
  have hmem_zip : (sols[idx], wits[idx]'(hlen ▸ hidx)) ∈ sols.zip wits := by
    rw [List.mem_iff_getElem]
    exact ⟨idx, by rw [List.length_zip, hlen, Nat.min_self]; exact hlen ▸ hidx, by simp⟩
  have hpair := hall _ hmem_zip
  set pi := (wits[idx]'(hlen ▸ hidx)).1
  set oi := (wits[idx]'(hlen ▸ hidx)).2
  simp only [decide_eq_true_eq] at hpair
  obtain ⟨⟨hpi, hoi⟩, heq⟩ := hpair
  have hoi_mem : orbits92[oi]'(by rw [orbits92_length]; exact hoi) ∈ orbits92 :=
    List.getElem_mem _
  refine ⟨(perm5OfIdx pi hpi).symm, orbits92[oi]'(by rw [orbits92_length]; exact hoi), hoi_mem, ?_⟩
  intro A hA
  have hv : permVec (allPerms5[pi]!) (orbits92Vecs[oi]!) = vecOfFn n := by
    rw [heq, hget]
  have hA' : permMask (perm5OfIdx pi hpi) A < 32 := permMask_lt _ _
  have hidx_eq := congrArg (fun l => l[permMask (perm5OfIdx pi hpi) A]!) hv
  rw [permVec_getElem! _ _ hA', vecOfFn_getElem! _ hA'] at hidx_eq
  rw [← permMask_symm_ofIdx pi hpi hA', permMask_symm_left (perm5OfIdx pi hpi) hA] at hidx_eq
  have hov : orbits92Vecs[oi]! = orbitVec (orbits92[oi]'(by rw [orbits92_length]; exact hoi)) := by
    simp [orbits92Vecs, orbits92_length, hoi]
  rw [hov] at hidx_eq
  have hcnt : (orbitVec (orbits92[oi]'(by rw [orbits92_length]; exact hoi)))[A]! =
      (orbits92[oi]'(by rw [orbits92_length]; exact hoi)).count A := by
    simp [orbitVec, hA]
  rw [hcnt] at hidx_eq
  simpa [permCount] using hidx_eq.symm

/-! ### 3. Vanishing of size ≤ 1 masks & 5-case active-edge classification -/

private theorem expand_validTop5 {n : ℕ → ℕ} (hn : ValidTop5 n) :
    (n 0 + n 1 + n 2 + n 3 + n 4 + n 5 + n 6 + n 7 +
     n 8 + n 9 + n 10 + n 11 + n 12 + n 13 + n 14 + n 15 +
     n 16 + n 17 + n 18 + n 19 + n 20 + n 21 + n 22 + n 23 +
     n 24 + n 25 + n 26 + n 27 + n 28 + n 29 + n 30 + n 31 = 17) ∧
    (n 1 + n 3 + n 5 + n 7 + n 9 + n 11 + n 13 + n 15 +
     n 17 + n 19 + n 21 + n 23 + n 25 + n 27 + n 29 + n 31 = 10) ∧
    (n 2 + n 3 + n 6 + n 7 + n 10 + n 11 + n 14 + n 15 +
     n 18 + n 19 + n 22 + n 23 + n 26 + n 27 + n 30 + n 31 = 10) ∧
    (n 4 + n 5 + n 6 + n 7 + n 12 + n 13 + n 14 + n 15 +
     n 20 + n 21 + n 22 + n 23 + n 28 + n 29 + n 30 + n 31 = 10) ∧
    (n 8 + n 9 + n 10 + n 11 + n 12 + n 13 + n 14 + n 15 +
     n 24 + n 25 + n 26 + n 27 + n 28 + n 29 + n 30 + n 31 = 10) ∧
    (n 16 + n 17 + n 18 + n 19 + n 20 + n 21 + n 22 + n 23 +
     n 24 + n 25 + n 26 + n 27 + n 28 + n 29 + n 30 + n 31 = 10) := by
  have hs := hn.hsum
  have r0 := hn.hrow 0 (by omega)
  have r1 := hn.hrow 1 (by omega)
  have r2 := hn.hrow 2 (by omega)
  have r3 := hn.hrow 3 (by omega)
  have r4 := hn.hrow 4 (by omega)
  simp [Finset.sum_filter, Finset.sum_range_succ, Nat.testBit] at hs r0 r1 r2 r3 r4
  exact ⟨hs, r0, r1, r2, r3, r4⟩

/-- Uniform proof that every singleton mask `2^i` (`i < 5`) has count 0 in a `ValidTop5`. -/
private theorem validTop5_singleton_zero {n : ℕ → ℕ} (hn : ValidTop5 n) (i : Fin 5) :
    n (2 ^ i.val) = 0 := by
  by_contra hc
  have hlt : 2 ^ i.val < 32 := by fin_cases i <;> decide
  have hzero : ∀ B ∈ range 32, B.testBit i.val = false → n B = 0 := by
    intro B hB hbt
    have hBlt : B < 32 := mem_range.1 hB
    have hand : 2 ^ i.val &&& B = 0 := by
      rw [and_eq_zero_iff5 hlt hBlt]
      intro j ⟨hj1, hj2⟩
      have hji : j = i := by
        have aux : ∀ a b : Fin 5, (2 ^ a.val).testBit b.val = true → b = a := by decide
        exact aux i j hj1
      subst hji; simp [hbt] at hj2
    exact (hn.hdisj (2 ^ i.val) hlt B hBlt hand).resolve_left hc
  have hsum_eq : ∑ A ∈ (range 32).filter (fun A => A.testBit i.val = true), n A =
      ∑ A ∈ range 32, n A := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro A hA hnot
    simp only [mem_filter, hA, true_and, Bool.not_eq_true] at hnot
    exact hzero A hA hnot
  have hr := hn.hrow i.val i.isLt
  have hs := hn.hsum
  omega

/-- In any valid top-half configuration, the empty mask and all 5 singletons have count 0,
and at least one 2-subset has strictly positive count. -/
theorem validTop5_vanish_le1 {n : ℕ → ℕ} (hn : ValidTop5 n) :
    n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 0 ∧ n 4 = 0 ∧ n 8 = 0 ∧ n 16 = 0 ∧
    1 ≤ n 3 + n 5 + n 6 + n 9 + n 10 + n 12 + n 17 + n 18 + n 20 + n 24 := by
  have h0 : n 0 = 0 := by rcases hn.hdisj 0 (by omega) 0 (by omega) rfl with h | h <;> exact h
  have h1  : n 1  = 0 := validTop5_singleton_zero hn 0
  have h2  : n 2  = 0 := validTop5_singleton_zero hn 1
  have h4  : n 4  = 0 := validTop5_singleton_zero hn 2
  have h8  : n 8  = 0 := validTop5_singleton_zero hn 3
  have h16 : n 16 = 0 := validTop5_singleton_zero hn 4
  obtain ⟨hs, r0, r1, r2, r3, r4⟩ := expand_validTop5 hn
  exact ⟨h0, h1, h2, h4, h8, h16, by linarith⟩

/-- Active-edge bitmask `E < 1024` recording which of the 10 weight-2 masks have `n m ≠ 0`. -/
def activeEdgeBits (n : ℕ → ℕ) : ℕ :=
  (if n 3  != 0 then 1   else 0) + (if n 5  != 0 then 2   else 0) +
  (if n 6  != 0 then 4   else 0) + (if n 9  != 0 then 8   else 0) +
  (if n 10 != 0 then 16  else 0) + (if n 12 != 0 then 32  else 0) +
  (if n 17 != 0 then 64  else 0) + (if n 18 != 0 then 128 else 0) +
  (if n 20 != 0 then 256 else 0) + (if n 24 != 0 then 512 else 0)

private theorem activeEdgeBits_lt (n : ℕ → ℕ) : activeEdgeBits n < 1024 := by
  have hle : ∀ (b : Bool) (c : ℕ), (if b then c else 0) ≤ c := fun b c => by cases b <;> simp
  have h0 := hle (n 3  != 0) 1;   have h1 := hle (n 5  != 0) 2
  have h2 := hle (n 6  != 0) 4;   have h3 := hle (n 9  != 0) 8
  have h4 := hle (n 10 != 0) 16;  have h5 := hle (n 12 != 0) 32
  have h6 := hle (n 17 != 0) 64;  have h7 := hle (n 18 != 0) 128
  have h8 := hle (n 20 != 0) 256; have h9 := hle (n 24 != 0) 512
  simp only [activeEdgeBits]
  omega

private theorem testBit_add_mul32_lo {lo hi k : ℕ} (hk : k < 5) :
    (lo + 32 * hi).testBit k = lo.testBit k := by
  have h32 : 32 * hi = 2 ^ k * (2 ^ (5 - k) * hi) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add]
    have : k + (5 - k) = 5 := by omega
    rw [this]
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, h32,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
  have hdiv : 2 ^ (5 - k) * hi % 2 = 0 := by
    have hpos : 5 - k = (4 - k) + 1 := by omega
    rw [hpos, Nat.pow_succ, Nat.mul_right_comm, Nat.mul_mod_left]
  simp [Nat.add_mod, hdiv]

private theorem testBit_add_mul32_hi {lo hi r : ℕ} (hlo : lo < 32) :
    (lo + 32 * hi).testBit (5 + r) = hi.testBit r := by
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.pow_add, ← Nat.div_div_eq_div_mul]
  have h32 : (2 : ℕ) ^ 5 = 32 := rfl
  rw [h32, Nat.add_mul_div_left _ _ (by omega : 0 < 32), Nat.div_eq_of_lt hlo, zero_add]

private theorem activeEdgeBits_testBit (n : ℕ → ℕ) (k : ℕ) (hk : k < 10) :
    (activeEdgeBits n).testBit k = (n (edgeMasks[k]!) != 0) := by
  let lo := (n 3 != 0).toNat + 2 * (n 5 != 0).toNat + 4 * (n 6 != 0).toNat +
    8 * (n 9 != 0).toNat + 16 * (n 10 != 0).toNat
  let hi := (n 12 != 0).toNat + 2 * (n 17 != 0).toNat + 4 * (n 18 != 0).toNat +
    8 * (n 20 != 0).toNat + 16 * (n 24 != 0).toNat
  have hif : ∀ (b : Bool) (c : ℕ), (if b then c else 0) = c * b.toNat :=
    fun b c => by cases b <;> simp
  have hsplit : activeEdgeBits n = lo + 32 * hi := by
    simp only [activeEdgeBits, lo, hi, hif]
    omega
  have hlo := aux5 (n 3 != 0) (n 5 != 0) (n 6 != 0) (n 9 != 0) (n 10 != 0)
  have hhi := aux5 (n 12 != 0) (n 17 != 0) (n 18 != 0) (n 20 != 0) (n 24 != 0)
  rw [hsplit]
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by
    omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [testBit_add_mul32_lo (by omega)]; exact hlo.2.1
  · rw [testBit_add_mul32_lo (by omega)]; exact hlo.2.2.1
  · rw [testBit_add_mul32_lo (by omega)]; exact hlo.2.2.2.1
  · rw [testBit_add_mul32_lo (by omega)]; exact hlo.2.2.2.2.1
  · rw [testBit_add_mul32_lo (by omega)]; exact hlo.2.2.2.2.2
  · rw [show (5 : ℕ) = 5 + 0 from rfl, testBit_add_mul32_hi hlo.1]; exact hhi.2.1
  · rw [show (6 : ℕ) = 5 + 1 from rfl, testBit_add_mul32_hi hlo.1]; exact hhi.2.2.1
  · rw [show (7 : ℕ) = 5 + 2 from rfl, testBit_add_mul32_hi hlo.1]; exact hhi.2.2.2.1
  · rw [show (8 : ℕ) = 5 + 3 from rfl, testBit_add_mul32_hi hlo.1]; exact hhi.2.2.2.2.1
  · rw [show (9 : ℕ) = 5 + 4 from rfl, testBit_add_mul32_hi hlo.1]; exact hhi.2.2.2.2.2

private theorem permEdgeBits_bit_lemma :
    (List.range 120).all (fun pi =>
      let p := allPerms5[pi]!
      let pinv := invPerm5 p
      (List.range 10).all fun j =>
        let pm := permMaskL p (edgeMasks[j]!)
        match edgeMasks.findIdx? (· == pm) with
        | some k => k < 10 && edgeMasks[k]! == pm && permMaskL pinv (edgeMasks[k]!) == edgeMasks[j]!
        | none => false) = true := by
  decide +kernel

private theorem permEdgeBits_find_some (pi : ℕ) (hpi : pi < 120) (j : ℕ) (hj : j < 10) :
    ∃ k2 < 10,
      edgeMasks.findIdx? (· == permMaskL (allPerms5[pi]!) (edgeMasks[j]!)) = some k2 ∧
      edgeMasks[k2]! = permMaskL (allPerms5[pi]!) (edgeMasks[j]!) := by
  have h := permEdgeBits_bit_lemma
  simp only [List.all_eq_true, List.mem_range] at h
  have h1 := h pi hpi j hj
  revert h1
  generalize hf : edgeMasks.findIdx? (· == permMaskL (allPerms5[pi]!) (edgeMasks[j]!)) = opt
  cases opt with
  | none => intro h1; cases h1
  | some k2 =>
    intro h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    exact ⟨k2, h1.1.1, rfl, h1.1.2⟩

private theorem permEdgeBits_testBit_eq (pi : ℕ) (hpi : pi < 120) (E : ℕ) (k : ℕ) (hk : k < 10) :
    (permEdgeBits (allPerms5[pi]!) E).testBit k = true ↔
      ∃ j < 10, E.testBit j = true ∧
        permMaskL (allPerms5[pi]!) (edgeMasks[j]!) = edgeMasks[k]! := by
  have hfold : ∀ m ≤ 10, ∀ acc : ℕ,
      ((List.range m).foldl (fun a j =>
        if E.testBit j then
          match edgeMasks.findIdx? (· == permMaskL (allPerms5[pi]!) (edgeMasks[j]!)) with
          | some k2 => a ||| (1 <<< k2)
          | none => a
        else a) acc).testBit k =
      (acc.testBit k ||
        decide (∃ j < m, E.testBit j = true ∧
          permMaskL (allPerms5[pi]!) (edgeMasks[j]!) = edgeMasks[k]!)) := by
    intro m hm
    induction m with
    | zero => intro acc; simp
    | succ m ih =>
      intro acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hm' : m < 10 := Nat.lt_of_succ_le hm
      obtain ⟨k2, hk2, hfind, heq⟩ := permEdgeBits_find_some pi hpi m hm'
      have hstep := ih (Nat.le_of_succ_le hm) acc
      cases hEm : E.testBit m
      · simp only [Bool.false_eq_true, ↓reduceIte, hstep]
        congr 1; apply Bool.eq_iff_iff.2
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨j, hj, hEj, hj'⟩; exact ⟨j, Nat.lt_succ_of_lt hj, hEj, hj'⟩
        · rintro ⟨j, hj, hEj, hj'⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
          · exact ⟨j, hlt, hEj, hj'⟩
          · simp [hEm] at hEj
      · simp only [↓reduceIte, hfind, Nat.testBit_or, hstep, Nat.testBit_shiftLeft]
        have hbit : (k2 ≤ k && (1 : ℕ).testBit (k - k2)) = decide (k2 = k) := by
          have aux : ∀ a < 10, ∀ b < 10,
              (a ≤ b && (1 : ℕ).testBit (b - a)) = decide (a = b) := by decide
          exact aux k2 hk2 k hk
        rw [hbit]
        cases ha : acc.testBit k <;> simp only [Bool.true_or, Bool.false_or]
        · apply Bool.eq_iff_iff.2
          have heq_iff : k2 = k ↔ permMaskL (allPerms5[pi]!) (edgeMasks[m]!) = edgeMasks[k]! := by
            constructor
            · rintro rfl; exact heq.symm
            · intro h
              have hnodup : ∀ a < 10, ∀ b < 10, edgeMasks[a]! = edgeMasks[b]! → a = b := by decide
              exact hnodup k2 hk2 k hk (heq.trans h)
          simp only [Bool.or_eq_true, decide_eq_true_eq, heq_iff]
          constructor
          · rintro (⟨j, hj, hEj, hj'⟩ | hm_eq)
            · exact ⟨j, Nat.lt_succ_of_lt hj, hEj, hj'⟩
            · exact ⟨m, Nat.lt_succ_self m, hEm, hm_eq⟩
          · rintro ⟨j, hj, hEj, hj'⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
            · exact Or.inl ⟨j, hlt, hEj, hj'⟩
            · exact Or.inr hj'
  have h10 := hfold 10 (le_refl 10) 0
  have h10' : (permEdgeBits (allPerms5[pi]!) E).testBit k = _ := h10
  rw [h10']
  simp

private theorem eq10 {a b : ℕ} (ha : a < 1024) (hb : b < 1024)
    (h : ∀ k < 10, a.testBit k = b.testBit k) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 10
  · exact h k hk
  · have h2 : 1024 ≤ 2 ^ k := by
      calc 1024 = 2 ^ 10 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha h2),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hb h2)]

private theorem permEdgeBits_lt1024 (pi : ℕ) (hpi : pi < 120) (E : ℕ) :
    permEdgeBits (allPerms5[pi]!) E < 1024 := by
  have hfold : ∀ m ≤ 10, ∀ acc < 1024,
      (List.range m).foldl (fun a j =>
        if E.testBit j then
          match edgeMasks.findIdx? (· == permMaskL (allPerms5[pi]!) (edgeMasks[j]!)) with
          | some k2 => a ||| (1 <<< k2)
          | none => a
        else a) acc < 1024 := by
    intro m hm
    induction m with
    | zero => intro acc hacc; simpa using hacc
    | succ m ih =>
      intro acc hacc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hprev := ih (Nat.le_of_succ_le hm) acc hacc
      obtain ⟨k2, hk2, hfind, _⟩ := permEdgeBits_find_some pi hpi m (Nat.lt_of_succ_le hm)
      by_cases hEm : E.testBit m = true
      · simp only [hEm, ↓reduceIte, hfind]
        have hbit : 1 <<< k2 < 2 ^ 10 := by
          rw [Nat.shiftLeft_eq, one_mul]
          exact Nat.pow_lt_pow_right (by omega) hk2
        exact Nat.or_lt_two_pow (n := 10) hprev hbit
      · simp only [hEm]; exact hprev
  exact hfold 10 (le_refl 10) 0 (by omega)

private theorem edgeMasks_lt32 : ∀ k < 10, edgeMasks[k]! < 32 := by decide

private theorem permEdgeBits_preimage_exists :
    (List.range 120).all (fun p => (List.range 10).all fun k' =>
      (List.range 10).any fun j =>
        edgeMasks[j]! == permMaskL (invPerm5 (allPerms5[p]!)) (edgeMasks[k']!)) = true := by
  decide +kernel

theorem activeEdgeBits_permCount (pi : ℕ) (hpi : pi < 120) (n : ℕ → ℕ) :
    activeEdgeBits (permCount (perm5OfIdx pi hpi) n) =
      permEdgeBits (allPerms5[pi]!) (activeEdgeBits n) := by
  apply eq10 (activeEdgeBits_lt _) (permEdgeBits_lt1024 pi hpi _)
  intro k hk
  rw [activeEdgeBits_testBit _ k hk]
  apply Bool.eq_iff_iff.2
  rw [permEdgeBits_testBit_eq pi hpi (activeEdgeBits n) k hk]
  have hbi : ∃ j < 10, edgeMasks[j]! = permMask (perm5OfIdx pi hpi).symm (edgeMasks[k]!) := by
    have h := permEdgeBits_preimage_exists
    simp only [List.all_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq] at h
    obtain ⟨j, hj, heq⟩ := h pi hpi k hk
    exact ⟨j, hj, heq.trans (permMask_symm_ofIdx pi hpi (edgeMasks_lt32 k hk)).symm⟩
  obtain ⟨j0, hj0, hj0_eq⟩ := hbi
  simp only [permCount, bne_iff_ne]
  constructor
  · intro hne
    refine ⟨j0, hj0, ?_, ?_⟩
    · rw [activeEdgeBits_testBit _ j0 hj0, bne_iff_ne, hj0_eq]; exact hne
    · rw [← permMask_ofIdx pi hpi (edgeMasks_lt32 j0 hj0), hj0_eq,
        permMask_symm_right (perm5OfIdx pi hpi) (edgeMasks_lt32 k hk)]
  · rintro ⟨j, hj, hEj, hpm⟩
    rw [activeEdgeBits_testBit _ j hj, bne_iff_ne] at hEj
    rw [← permMask_ofIdx pi hpi (edgeMasks_lt32 j hj)] at hpm
    have := congrArg (permMask (perm5OfIdx pi hpi).symm) hpm
    rw [permMask_symm_left (perm5OfIdx pi hpi) (edgeMasks_lt32 j hj)] at this
    rwa [← this]

/-- Every `ValidTop5 n` can be permuted by some `σ ∈ S_5` so that its active 2-subsets match one
of the 5 canonical edge sets (`canonEdgeBits[ci]` for `ci < 5`). -/
theorem validTop5_exists_canon_edge_case {n : ℕ → ℕ} (hn : ValidTop5 n) :
    ∃ (σ : Equiv.Perm (Fin 5)) (ci : ℕ), ci < 5 ∧
      activeEdgeBits (permCount σ n) = canonEdgeBits[ci]! := by
  have hvan := validTop5_vanish_le1 hn
  have hE_ne : activeEdgeBits n ≠ 0 := by
    intro h0
    have hsum1 := hvan.2.2.2.2.2.2
    have hbit0 : ∀ k < 10, n (edgeMasks[k]!) = 0 := by
      intro k hk
      have htb := activeEdgeBits_testBit n k hk
      rw [h0] at htb
      simp only [Nat.zero_testBit] at htb
      by_contra hne
      have : (n (edgeMasks[k]!) != 0) = true := bne_iff_ne.2 hne
      rw [this] at htb; cases htb
    have e0 := hbit0 0 (by omega); have e1 := hbit0 1 (by omega)
    have e2 := hbit0 2 (by omega); have e3 := hbit0 3 (by omega)
    have e4 := hbit0 4 (by omega); have e5 := hbit0 5 (by omega)
    have e6 := hbit0 6 (by omega); have e7 := hbit0 7 (by omega)
    have e8 := hbit0 8 (by omega); have e9 := hbit0 9 (by omega)
    simp only [edgeMasks] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
    change n 3 = 0 at e0; change n 5 = 0 at e1; change n 6 = 0 at e2
    change n 9 = 0 at e3; change n 10 = 0 at e4; change n 12 = 0 at e5
    change n 17 = 0 at e6; change n 18 = 0 at e7; change n 20 = 0 at e8; change n 24 = 0 at e9
    omega
  have hE_int : isIntersectingEdgeBits (activeEdgeBits n) = true := by
    simp only [isIntersectingEdgeBits, Bool.and_eq_true, bne_iff_ne, List.all_eq_true,
      List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨hE_ne, ?_⟩
    intro i hi
    by_cases hti : (activeEdgeBits n).testBit i = false
    · left; exact hti
    · right; intro j hj
      by_cases htj : (activeEdgeBits n).testBit j = false
      · left; exact htj
      · right
        have hi' : n (edgeMasks[i]!) ≠ 0 := by
          have := activeEdgeBits_testBit n i hi
          cases h : (activeEdgeBits n).testBit i
          · exact absurd h hti
          · rw [h] at this; simpa using this.symm
        have hj' : n (edgeMasks[j]!) ≠ 0 := by
          have := activeEdgeBits_testBit n j hj
          cases h : (activeEdgeBits n).testBit j
          · exact absurd h htj
          · rw [h] at this; simpa using this.symm
        intro hand
        rcases hn.hdisj (edgeMasks[i]!) (edgeMasks_lt32 i hi)
            (edgeMasks[j]!) (edgeMasks_lt32 j hj) hand with h0 | h0
        · exact hi' h0
        · exact hj' h0
  have hw := edgeWitnesses_ok
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at hw
  have hcase := hw (activeEdgeBits n) (activeEdgeBits_lt n)
  rcases hcase with hbad | hgood
  · rw [hE_int] at hbad; cases hbad
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hgood
    set pi := (edgeWitnesses[activeEdgeBits n]!).1
    set ci := (edgeWitnesses[activeEdgeBits n]!).2
    obtain ⟨⟨hpi, hci⟩, heq⟩ := hgood
    refine ⟨perm5OfIdx pi hpi, ci, hci, ?_⟩
    rw [activeEdgeBits_permCount pi hpi n, heq]

/-! ### 4. Analyzing the 5 canonical edge-set cases -/

/-- Helper extracting individual edge positivity/vanishing from `activeEdgeBits n = E`. -/
private theorem edge_bit_iff {n : ℕ → ℕ} {E : ℕ} (hE : activeEdgeBits n = E)
    (k : ℕ) (hk : k < 10) : (n (edgeMasks[k]!) ≠ 0) ↔ E.testBit k = true := by
  have h := activeEdgeBits_testBit n k hk
  rw [hE] at h
  cases hb : E.testBit k
  · simp [hb] at h; simp [h]
  · simp [hb] at h; simp [h]

/-- Completeness of `tuplesSumEq (k + 1) s`: every list of length `k + 1` summing to `s` appears in it. -/
private theorem mem_tuplesSumEq : ∀ k s (l : List ℕ),
    l.length = k + 1 → l.sum = s → l ∈ tuplesSumEq (k + 1) s
  | 0, s, [a], _, hsum => by
      simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
      subst hsum; simp [tuplesSumEq]
  | 0, _, [], hlen, _ => by simp at hlen
  | 0, _, _ :: _ :: _, hlen, _ => by simp at hlen
  | k + 1, s, [], hlen, _ => by simp at hlen
  | k + 1, s, a :: rest, hlen, hsum => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.sum_cons] at hsum
      have ha : a < s + 1 := by omega
      have hrest : rest.sum = s - a := by omega
      have hmem := mem_tuplesSumEq k (s - a) rest hlen hrest
      simp only [tuplesSumEq, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨a, ha, rest, hmem, rfl⟩

/-- Case 2 (`3-star {3, 5, 9}`): impossible by `d_4 - d_0 ≤ n(30) - n_2 ≤ -1`. -/
private theorem case_3star_false {n : ℕ → ℕ} (hn : ValidTop5 n)
    (hE : activeEdgeBits n = 11) : False := by
  obtain ⟨hs, r0, r1, r2, r3, r4⟩ := expand_validTop5 hn
  obtain ⟨z0, z1, z2, z4, z8, z16, _⟩ := validTop5_vanish_le1 hn
  have p3  : n 3  ≠ 0 := (edge_bit_iff hE 0 (by omega)).2 rfl
  have p5  : n 5  ≠ 0 := (edge_bit_iff hE 1 (by omega)).2 rfl
  have p9  : n 9  ≠ 0 := (edge_bit_iff hE 3 (by omega)).2 rfl
  have z6  : n 6  = 0 := by_contra fun h => by have := (edge_bit_iff hE 2 (by omega)).1 h; cases this
  have z10 : n 10 = 0 := by_contra fun h => by have := (edge_bit_iff hE 4 (by omega)).1 h; cases this
  have z12 : n 12 = 0 := by_contra fun h => by have := (edge_bit_iff hE 5 (by omega)).1 h; cases this
  have z17 : n 17 = 0 := by_contra fun h => by have := (edge_bit_iff hE 6 (by omega)).1 h; cases this
  have z18 : n 18 = 0 := by_contra fun h => by have := (edge_bit_iff hE 7 (by omega)).1 h; cases this
  have z20 : n 20 = 0 := by_contra fun h => by have := (edge_bit_iff hE 8 (by omega)).1 h; cases this
  have z24 : n 24 = 0 := by_contra fun h => by have := (edge_bit_iff hE 9 (by omega)).1 h; cases this
  have z28 : n 28 = 0 := (hn.hdisj 3 (by omega) 28 (by omega) rfl).resolve_left p3
  have z26 : n 26 = 0 := (hn.hdisj 5 (by omega) 26 (by omega) rfl).resolve_left p5
  have z22 : n 22 = 0 := (hn.hdisj 9 (by omega) 22 (by omega) rfl).resolve_left p9
  linarith

/-- Case 4 (`triangle {3, 5, 6}`): impossible by `d_3 + d_4 ≤ 16 - n_5 < 20`. -/
private theorem case_triangle_false {n : ℕ → ℕ} (hn : ValidTop5 n)
    (hE : activeEdgeBits n = 7) : False := by
  obtain ⟨hs, r0, r1, r2, r3, r4⟩ := expand_validTop5 hn
  obtain ⟨z0, z1, z2, z4, z8, z16, _⟩ := validTop5_vanish_le1 hn
  have p3  : n 3  ≠ 0 := (edge_bit_iff hE 0 (by omega)).2 rfl
  have p5  : n 5  ≠ 0 := (edge_bit_iff hE 1 (by omega)).2 rfl
  have p6  : n 6  ≠ 0 := (edge_bit_iff hE 2 (by omega)).2 rfl
  have z9  : n 9  = 0 := by_contra fun h => by have := (edge_bit_iff hE 3 (by omega)).1 h; cases this
  have z10 : n 10 = 0 := by_contra fun h => by have := (edge_bit_iff hE 4 (by omega)).1 h; cases this
  have z12 : n 12 = 0 := by_contra fun h => by have := (edge_bit_iff hE 5 (by omega)).1 h; cases this
  have z17 : n 17 = 0 := by_contra fun h => by have := (edge_bit_iff hE 6 (by omega)).1 h; cases this
  have z18 : n 18 = 0 := by_contra fun h => by have := (edge_bit_iff hE 7 (by omega)).1 h; cases this
  have z20 : n 20 = 0 := by_contra fun h => by have := (edge_bit_iff hE 8 (by omega)).1 h; cases this
  have z24 : n 24 = 0 := by_contra fun h => by have := (edge_bit_iff hE 9 (by omega)).1 h; cases this
  have z28 : n 28 = 0 := (hn.hdisj 3 (by omega) 28 (by omega) rfl).resolve_left p3
  have z26 : n 26 = 0 := (hn.hdisj 5 (by omega) 26 (by omega) rfl).resolve_left p5
  have z25 : n 25 = 0 := (hn.hdisj 6 (by omega) 25 (by omega) rfl).resolve_left p6
  linarith

/-- Helper to prove `vecOfFn n = v` by verifying all 32 coordinates. -/
private theorem vecOfFn_eq_of_forall {n : ℕ → ℕ} {v : List ℕ} (hv : v.length = 32)
    (h : ∀ m < 32, n m = v[m]!) : vecOfFn n = v := by
  apply List.ext_getElem (by simp [vecOfFn, hv])
  intro m hm1 hm2
  have hm : m < 32 := by simpa [vecOfFn] using hm1
  simp only [vecOfFn, List.getElem_map, List.getElem_range]
  have h2 : v[m]'hm2 = v[m]! := by simp [hm2]
  rw [h2]
  exact h m hm

private def entrySum (m : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (k, v) :: rest =>
    match k == m with
    | true =>
      match entrySum m rest with
      | 0 => v
      | r => v + r
    | false => entrySum m rest

private theorem entrySum_cons (m k v : ℕ) (rest : List (ℕ × ℕ)) :
    entrySum m ((k, v) :: rest) = (if k = m then v else 0) + entrySum m rest := by
  simp only [entrySum]
  cases hk : (k == m)
  · have hne : k ≠ m := by simpa [beq_iff_eq] using hk
    simp [hne]
  · have heq : k = m := by simpa [beq_iff_eq] using hk
    simp only [heq, ↓reduceIte]
    cases entrySum m rest <;> simp

private theorem mkVec_getElem! (entries : List (ℕ × ℕ)) {m : ℕ} (hm : m < 32) :
    (mkVec entries)[m]! = entrySum m entries := by
  simp only [mkVec, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm,
    Option.map_some, Option.getD_some]
  suffices ∀ acc, entries.foldl (fun a (k, v) => if k == m then a + v else a) acc =
      acc + entrySum m entries by
    simpa using this 0
  induction entries with
  | nil => intro acc; simp [entrySum]
  | cons kv rest ih =>
    intro acc
    rcases kv with ⟨k, v⟩
    rw [List.foldl_cons, ih, entrySum_cons]
    simp only [beq_iff_eq]
    split_ifs <;> omega

private theorem mkVec_length (entries : List (ℕ × ℕ)) : (mkVec entries).length = 32 := by
  simp [mkVec]

private theorem vecOfFn_eq_mkVec {n : ℕ → ℕ} {entries : List (ℕ × ℕ)}
    (h0 : n 0 = entrySum 0 entries) (h1 : n 1 = entrySum 1 entries)
    (h2 : n 2 = entrySum 2 entries) (h3 : n 3 = entrySum 3 entries)
    (h4 : n 4 = entrySum 4 entries) (h5 : n 5 = entrySum 5 entries)
    (h6 : n 6 = entrySum 6 entries) (h7 : n 7 = entrySum 7 entries)
    (h8 : n 8 = entrySum 8 entries) (h9 : n 9 = entrySum 9 entries)
    (h10 : n 10 = entrySum 10 entries) (h11 : n 11 = entrySum 11 entries)
    (h12 : n 12 = entrySum 12 entries) (h13 : n 13 = entrySum 13 entries)
    (h14 : n 14 = entrySum 14 entries) (h15 : n 15 = entrySum 15 entries)
    (h16 : n 16 = entrySum 16 entries) (h17 : n 17 = entrySum 17 entries)
    (h18 : n 18 = entrySum 18 entries) (h19 : n 19 = entrySum 19 entries)
    (h20 : n 20 = entrySum 20 entries) (h21 : n 21 = entrySum 21 entries)
    (h22 : n 22 = entrySum 22 entries) (h23 : n 23 = entrySum 23 entries)
    (h24 : n 24 = entrySum 24 entries) (h25 : n 25 = entrySum 25 entries)
    (h26 : n 26 = entrySum 26 entries) (h27 : n 27 = entrySum 27 entries)
    (h28 : n 28 = entrySum 28 entries) (h29 : n 29 = entrySum 29 entries)
    (h30 : n 30 = entrySum 30 entries) (h31 : n 31 = entrySum 31 entries) :
    vecOfFn n = mkVec entries := by
  apply vecOfFn_eq_of_forall (mkVec_length _)
  intro m hm
  rw [mkVec_getElem! _ hm]
  match m with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7
  | 8 => exact h8 | 9 => exact h9 | 10 => exact h10 | 11 => exact h11
  | 12 => exact h12 | 13 => exact h13 | 14 => exact h14 | 15 => exact h15
  | 16 => exact h16 | 17 => exact h17 | 18 => exact h18 | 19 => exact h19
  | 20 => exact h20 | 21 => exact h21 | 22 => exact h22 | 23 => exact h23
  | 24 => exact h24 | 25 => exact h25 | 26 => exact h26 | 27 => exact h27
  | 28 => exact h28 | 29 => exact h29 | 30 => exact h30 | 31 => exact h31
  | _ + 32 => omega

/-- Every 6-tuple of naturals summing to 2 corresponds to one of the 21 pairs `(i, i + d)` in
`enum4Star` subcase 2. -/
private theorem tuples6_2_in_enum4Star :
    (tuplesSumEq 6 2).all (fun t =>
      let a0 := t[0]!; let a1 := t[1]!; let a2 := t[2]!
      let a3 := t[3]!; let a4 := t[4]!; let a5 := t[5]!
      let e1 := 3 - (a0 + a1 + a2)
      let e2 := 3 - (a0 + a3 + a4)
      let e3 := 3 - (a1 + a3 + a5)
      let e4 := 3 - (a2 + a4 + a5)
      enum4Star.contains
        (mkVec [(30, 7), (7, a0), (11, a1), (19, a2), (13, a3), (21, a4), (25, a5),
                (3, e1), (5, e2), (9, e3), (17, e4)])) = true := by
  decide +kernel

/-- Case 3 (`4-star {3, 5, 9, 17}`): every valid solution lies in `enum4Star` (25 solutions). -/
private theorem case_4star_mem {n : ℕ → ℕ} (hn : ValidTop5 n)
    (hE : activeEdgeBits n = 75) : vecOfFn n ∈ enum4Star := by
  obtain ⟨hs, r0, r1, r2, r3, r4⟩ := expand_validTop5 hn
  obtain ⟨z0, z1, z2, z4, z8, z16, _⟩ := validTop5_vanish_le1 hn
  have p3  : n 3  ≠ 0 := (edge_bit_iff hE 0 (by omega)).2 rfl
  have p5  : n 5  ≠ 0 := (edge_bit_iff hE 1 (by omega)).2 rfl
  have p9  : n 9  ≠ 0 := (edge_bit_iff hE 3 (by omega)).2 rfl
  have p17 : n 17 ≠ 0 := (edge_bit_iff hE 6 (by omega)).2 rfl
  have z6  : n 6  = 0 := by_contra fun h => by have := (edge_bit_iff hE 2 (by omega)).1 h; cases this
  have z10 : n 10 = 0 := by_contra fun h => by have := (edge_bit_iff hE 4 (by omega)).1 h; cases this
  have z12 : n 12 = 0 := by_contra fun h => by have := (edge_bit_iff hE 5 (by omega)).1 h; cases this
  have z18 : n 18 = 0 := by_contra fun h => by have := (edge_bit_iff hE 7 (by omega)).1 h; cases this
  have z20 : n 20 = 0 := by_contra fun h => by have := (edge_bit_iff hE 8 (by omega)).1 h; cases this
  have z24 : n 24 = 0 := by_contra fun h => by have := (edge_bit_iff hE 9 (by omega)).1 h; cases this
  have z28 : n 28 = 0 := (hn.hdisj 3  (by omega) 28 (by omega) rfl).resolve_left p3
  have z26 : n 26 = 0 := (hn.hdisj 5  (by omega) 26 (by omega) rfl).resolve_left p5
  have z22 : n 22 = 0 := (hn.hdisj 9  (by omega) 22 (by omega) rfl).resolve_left p9
  have z14 : n 14 = 0 := (hn.hdisj 17 (by omega) 14 (by omega) rfl).resolve_left p17
  simp only [z0, z1, z2, z4, z6, z8, z10, z12, z14, z16, z18, z20, z22, z24, z26, z28,
    zero_add, add_zero] at hs r0 r1 r2 r3 r4
  have h30 : n 30 = 7 := by linarith only [hs, r0]
  have hcomb : n 7 + n 11 + n 19 + n 13 + n 21 + n 25 +
      2 * (n 29 + n 27 + n 23 + n 15) + 3 * n 31 = 2 := by
    linarith only [r0, r1, r2, r3, r4, h30]
  have h31 : n 31 = 0 := by omega
  have hs4 : n 29 + n 27 + n 23 + n 15 ≤ 1 := by omega
  have hsum3_rel : n 7 + n 11 + n 19 + n 13 + n 21 + n 25 + 2 * (n 29 + n 27 + n 23 + n 15) = 2 := by
    omega
  have hd1 : n 3 + n 7 + n 11 + n 19 + n 27 + n 23 + n 15 = 3 := by linarith only [r1, h30, h31]
  have hd2 : n 5 + n 7 + n 13 + n 21 + n 29 + n 23 + n 15 = 3 := by linarith only [r2, h30, h31]
  have hd3 : n 9 + n 11 + n 13 + n 25 + n 29 + n 27 + n 15 = 3 := by linarith only [r3, h30, h31]
  have hd4 : n 17 + n 19 + n 21 + n 25 + n 29 + n 27 + n 23 = 3 := by linarith only [r4, h30, h31]
  clear hs r0 r1 r2 r3 r4 hcomb hn hE p3 p5 p9 p17
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hs4 with hs4_0 | hs4_1
  · -- Subcase 2: 6 three-subsets with 0 sum to 2
    have z29 : n 29 = 0 := by omega
    have z27 : n 27 = 0 := by omega
    have z23 : n 23 = 0 := by omega
    have z15 : n 15 = 0 := by omega
    have ht : [n 7, n 11, n 19, n 13, n 21, n 25] ∈ tuplesSumEq 6 2 :=
      mem_tuplesSumEq 5 2 _ rfl (by simp; omega)
    have hchk := tuples6_2_in_enum4Star
    simp only [List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hchk
    have hmem := hchk [n 7, n 11, n 19, n 13, n 21, n 25] ht
    simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at hmem
    have h3 : n 3 = 3 - (n 7 + n 11 + n 19) := by omega
    have h5 : n 5 = 3 - (n 7 + n 13 + n 21) := by omega
    have h9 : n 9 = 3 - (n 11 + n 13 + n 25) := by omega
    have h17 : n 17 = 3 - (n 19 + n 21 + n 25) := by omega
    have hvec : vecOfFn n =
        mkVec [(30, 7), (7, n 7), (11, n 11), (19, n 19), (13, n 13), (21, n 21), (25, n 25),
               (3, 3 - (n 7 + n 11 + n 19)), (5, 3 - (n 7 + n 13 + n 21)),
               (9, 3 - (n 11 + n 13 + n 25)), (17, 3 - (n 19 + n 21 + n 25))] :=
      vecOfFn_eq_mkVec z0 z1 z2 h3 z4 h5 z6 rfl z8 h9 z10 rfl z12 rfl z14 z15
        z16 h17 z18 rfl z20 rfl z22 z23 z24 rfl z26 z27 z28 z29 h30 h31
    rwa [hvec]
  · -- Subcase 1: exactly one of n 29, n 27, n 23, n 15 is 1
    have z7  : n 7  = 0 := by omega
    have z11 : n 11 = 0 := by omega
    have z19 : n 19 = 0 := by omega
    have z13 : n 13 = 0 := by omega
    have z21 : n 21 = 0 := by omega
    have z25 : n 25 = 0 := by omega
    simp only [enum4Star, List.mem_append, List.mem_map]
    left
    rcases (by omega : (n 29 = 1 ∧ n 27 = 0 ∧ n 23 = 0 ∧ n 15 = 0) ∨
      (n 29 = 0 ∧ n 27 = 1 ∧ n 23 = 0 ∧ n 15 = 0) ∨
      (n 29 = 0 ∧ n 27 = 0 ∧ n 23 = 1 ∧ n 15 = 0) ∨
      (n 29 = 0 ∧ n 27 = 0 ∧ n 23 = 0 ∧ n 15 = 1)) with
      ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · have h3 : n 3 = 3 := by omega
      have h5 : n 5 = 2 := by omega
      have h9 : n 9 = 2 := by omega
      have h17 : n 17 = 2 := by omega
      exact ⟨(0, 29), by simp, (vecOfFn_eq_mkVec z0 z1 z2 h3 z4 h5 z6 z7 z8 h9 z10 z11 z12 z13 z14 d
        z16 h17 z18 z19 z20 z21 z22 c z24 z25 z26 b z28 a h30 h31).symm⟩
    · have h3 : n 3 = 2 := by omega
      have h5 : n 5 = 3 := by omega
      have h9 : n 9 = 2 := by omega
      have h17 : n 17 = 2 := by omega
      exact ⟨(1, 27), by simp, (vecOfFn_eq_mkVec z0 z1 z2 h3 z4 h5 z6 z7 z8 h9 z10 z11 z12 z13 z14 d
        z16 h17 z18 z19 z20 z21 z22 c z24 z25 z26 b z28 a h30 h31).symm⟩
    · have h3 : n 3 = 2 := by omega
      have h5 : n 5 = 2 := by omega
      have h9 : n 9 = 3 := by omega
      have h17 : n 17 = 2 := by omega
      exact ⟨(2, 23), by simp, (vecOfFn_eq_mkVec z0 z1 z2 h3 z4 h5 z6 z7 z8 h9 z10 z11 z12 z13 z14 d
        z16 h17 z18 z19 z20 z21 z22 c z24 z25 z26 b z28 a h30 h31).symm⟩
    · have h3 : n 3 = 2 := by omega
      have h5 : n 5 = 2 := by omega
      have h9 : n 9 = 2 := by omega
      have h17 : n 17 = 3 := by omega
      exact ⟨(3, 15), by simp, (vecOfFn_eq_mkVec z0 z1 z2 h3 z4 h5 z6 z7 z8 h9 z10 z11 z12 z13 z14 d
        z16 h17 z18 z19 z20 z21 z22 c z24 z25 z26 b z28 a h30 h31).symm⟩

/-- Case 1 (`2-star {3, 5}`): every valid solution lies in `enum2Star` (128 solutions). -/
private theorem case_2star_mem {n : ℕ → ℕ} (hn : ValidTop5 n)
    (hE : activeEdgeBits n = 3) : vecOfFn n ∈ enum2Star := by
  obtain ⟨hs, r0, r1, r2, r3, r4⟩ := expand_validTop5 hn
  obtain ⟨z0, z1, z2, z4, z8, z16, _⟩ := validTop5_vanish_le1 hn
  have p3  : n 3  ≠ 0 := (edge_bit_iff hE 0 (by omega)).2 rfl
  have p5  : n 5  ≠ 0 := (edge_bit_iff hE 1 (by omega)).2 rfl
  have z6  : n 6  = 0 := by_contra fun h => by have := (edge_bit_iff hE 2 (by omega)).1 h; cases this
  have z9  : n 9  = 0 := by_contra fun h => by have := (edge_bit_iff hE 3 (by omega)).1 h; cases this
  have z10 : n 10 = 0 := by_contra fun h => by have := (edge_bit_iff hE 4 (by omega)).1 h; cases this
  have z12 : n 12 = 0 := by_contra fun h => by have := (edge_bit_iff hE 5 (by omega)).1 h; cases this
  have z17 : n 17 = 0 := by_contra fun h => by have := (edge_bit_iff hE 6 (by omega)).1 h; cases this
  have z18 : n 18 = 0 := by_contra fun h => by have := (edge_bit_iff hE 7 (by omega)).1 h; cases this
  have z20 : n 20 = 0 := by_contra fun h => by have := (edge_bit_iff hE 8 (by omega)).1 h; cases this
  have z24 : n 24 = 0 := by_contra fun h => by have := (edge_bit_iff hE 9 (by omega)).1 h; cases this
  have z28 : n 28 = 0 := (hn.hdisj 3 (by omega) 28 (by omega) rfl).resolve_left p3
  have z26 : n 26 = 0 := (hn.hdisj 5 (by omega) 26 (by omega) rfl).resolve_left p5
  have h3pos : 1 ≤ n 3 := Nat.pos_of_ne_zero p3
  have h5pos : 1 ≤ n 5 := Nat.pos_of_ne_zero p5
  simp only [z0, z1, z2, z4, z6, z8, z9, z10, z12, z16, z17, z18, z20, z24, z26, z28,
    zero_add, add_zero] at hs r0 r1 r2 r3 r4
  set sD := n 7 + n 15 + n 23 + n 31 with hsD_def
  have hAsum : n 14 + n 22 + n 30 = 7 := by linarith only [hs, r0]
  have hCsum : n 3 + n 11 + n 19 + n 27 + sD = 3 := by linarith only [r1, hAsum, hsD_def]
  have hBsum : n 5 + n 13 + n 21 + n 29 + sD = 3 := by linarith only [r2, hAsum, hsD_def]
  have h25 : n 25 = 4 + sD := by linarith only [r0, hBsum, hCsum, hsD_def]
  have hm3 : n 7 + n 23 + n 5 + n 21 + n 3 + n 19 + n 22 = 7 := by linarith only [hs, r3]
  have hm4 : n 7 + n 15 + n 5 + n 13 + n 3 + n 11 + n 14 = 7 := by linarith only [hs, r4]
  have hsD : sD < 3 := by omega
  clear hs r0 r1 r2 r3 r4 hn hE p3 p5
  have hdt : [n 7, n 15, n 23, n 31] ∈ tuplesSumEq 4 sD :=
    mem_tuplesSumEq 3 sD _ rfl (by simp; omega)
  have hbt : [n 5 - 1, n 13, n 21, n 29] ∈ tuplesSumEq 4 (3 - sD - 1) :=
    mem_tuplesSumEq 3 (3 - sD - 1) _ rfl (by simp; omega)
  have hct : [n 3 - 1, n 11, n 19, n 27] ∈ tuplesSumEq 4 (3 - sD - 1) :=
    mem_tuplesSumEq 3 (3 - sD - 1) _ rfl (by simp; omega)
  simp only [enum2Star, List.mem_flatMap, List.mem_range]
  refine ⟨sD, hsD, [n 7, n 15, n 23, n 31], hdt, [n 5 - 1, n 13, n 21, n 29], hbt,
    [n 3 - 1, n 11, n 19, n 27], hct, ?_⟩
  have hcond :
      (n 7 + n 23 + (n 5 - 1 + 1) + n 21 + (n 3 - 1 + 1) + n 19 ≤ 7 &&
       n 7 + n 15 + (n 5 - 1 + 1) + n 13 + (n 3 - 1 + 1) + n 11 ≤ 7 &&
       (7 - (n 7 + n 23 + (n 5 - 1 + 1) + n 21 + (n 3 - 1 + 1) + n 19)) +
       (7 - (n 7 + n 15 + (n 5 - 1 + 1) + n 13 + (n 3 - 1 + 1) + n 11)) ≤ 7) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, hcond, ↓reduceIte, List.mem_singleton]
  have h3  : n 3  = n 3 - 1 + 1 := by omega
  have h5  : n 5  = n 5 - 1 + 1 := by omega
  have h22 : n 22 = 7 - (n 7 + n 23 + (n 5 - 1 + 1) + n 21 + (n 3 - 1 + 1) + n 19) := by omega
  have h14 : n 14 = 7 - (n 7 + n 15 + (n 5 - 1 + 1) + n 13 + (n 3 - 1 + 1) + n 11) := by omega
  have h30 : n 30 = 7 - (7 - (n 7 + n 23 + (n 5 - 1 + 1) + n 21 + (n 3 - 1 + 1) + n 19)) -
      (7 - (n 7 + n 15 + (n 5 - 1 + 1) + n 13 + (n 3 - 1 + 1) + n 11)) := by omega
  exact vecOfFn_eq_mkVec z0 z1 z2 h3 z4 h5 z6 rfl z8 z9 z10 rfl z12 rfl h14 rfl
    z16 z17 z18 rfl z20 rfl h22 rfl z24 h25 z26 rfl z28 rfl h30 rfl

/-- Case 0 (`1-edge {3}`): every valid solution lies in `enum1Edge` (394 solutions). -/
private theorem case_1edge_mem {n : ℕ → ℕ} (hn : ValidTop5 n)
    (hE : activeEdgeBits n = 1) : vecOfFn n ∈ enum1Edge := by
  obtain ⟨hs, r0, r1, r2, r3, r4⟩ := expand_validTop5 hn
  obtain ⟨z0, z1, z2, z4, z8, z16, _⟩ := validTop5_vanish_le1 hn
  have p3  : n 3  ≠ 0 := (edge_bit_iff hE 0 (by omega)).2 rfl
  have z5  : n 5  = 0 := by_contra fun h => by have := (edge_bit_iff hE 1 (by omega)).1 h; cases this
  have z6  : n 6  = 0 := by_contra fun h => by have := (edge_bit_iff hE 2 (by omega)).1 h; cases this
  have z9  : n 9  = 0 := by_contra fun h => by have := (edge_bit_iff hE 3 (by omega)).1 h; cases this
  have z10 : n 10 = 0 := by_contra fun h => by have := (edge_bit_iff hE 4 (by omega)).1 h; cases this
  have z12 : n 12 = 0 := by_contra fun h => by have := (edge_bit_iff hE 5 (by omega)).1 h; cases this
  have z17 : n 17 = 0 := by_contra fun h => by have := (edge_bit_iff hE 6 (by omega)).1 h; cases this
  have z18 : n 18 = 0 := by_contra fun h => by have := (edge_bit_iff hE 7 (by omega)).1 h; cases this
  have z20 : n 20 = 0 := by_contra fun h => by have := (edge_bit_iff hE 8 (by omega)).1 h; cases this
  have z24 : n 24 = 0 := by_contra fun h => by have := (edge_bit_iff hE 9 (by omega)).1 h; cases this
  have z28 : n 28 = 0 := (hn.hdisj 3 (by omega) 28 (by omega) rfl).resolve_left p3
  have h3pos : 1 ≤ n 3 := Nat.pos_of_ne_zero p3
  simp only [z0, z1, z2, z4, z5, z6, z8, z9, z10, z12, z16, z17, z18, z20, z24, z28,
    zero_add, add_zero] at hs r0 r1 r2 r3 r4
  have hAsum : n 26 + n 22 + n 14 + n 30 = 7 := by linarith only [hs, r0]
  have hBsum : n 25 + n 21 + n 13 + n 29 = 7 := by linarith only [hs, r1]
  have hCsum : n 3 + n 7 + n 11 + n 19 + n 15 + n 23 + n 27 + n 31 = 3 := by
    linarith only [hs, hAsum, hBsum]
  have hm2 : n 3 + n 11 + n 19 + n 27 + n 26 + n 25 = 7 := by linarith only [hs, r2]
  have hm3 : n 3 + n 7 + n 19 + n 23 + n 22 + n 21 = 7 := by linarith only [hs, r3]
  have hm4 : n 3 + n 7 + n 11 + n 15 + n 14 + n 13 = 7 := by linarith only [hs, r4]
  clear hs r0 r1 r2 r3 r4 hn hE p3
  have hct : [n 3 - 1, n 7, n 11, n 19, n 15, n 23, n 27, n 31] ∈ tuplesSumEq 8 2 :=
    mem_tuplesSumEq 7 2 _ rfl (by simp; omega)
  simp only [enum1Edge, List.mem_flatMap, List.mem_range]
  refine ⟨[n 3 - 1, n 7, n 11, n 19, n 15, n 23, n 27, n 31], hct, ?_⟩
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]
  refine ⟨n 26, by omega, n 22, by omega, n 14, by omega, ?_⟩
  have hcond :
      (7 - (n 3 - 1 + 1 + n 11 + n 19 + n 27) - n 26) +
      (7 - (n 3 - 1 + 1 + n 7 + n 19 + n 23) - n 22) +
      (7 - (n 3 - 1 + 1 + n 7 + n 11 + n 15) - n 14) ≤ 7 := by omega
  simp only [hcond, ↓reduceIte, List.mem_singleton]
  have h3  : n 3  = n 3 - 1 + 1 := by omega
  have h30 : n 30 = 7 - n 26 - n 22 - n 14 := by omega
  have h25 : n 25 = 7 - (n 3 - 1 + 1 + n 11 + n 19 + n 27) - n 26 := by omega
  have h21 : n 21 = 7 - (n 3 - 1 + 1 + n 7 + n 19 + n 23) - n 22 := by omega
  have h13 : n 13 = 7 - (n 3 - 1 + 1 + n 7 + n 11 + n 15) - n 14 := by omega
  have h29 : n 29 = 7 - (7 - (n 3 - 1 + 1 + n 11 + n 19 + n 27) - n 26) -
      (7 - (n 3 - 1 + 1 + n 7 + n 19 + n 23) - n 22) -
      (7 - (n 3 - 1 + 1 + n 7 + n 11 + n 15) - n 14) := by omega
  exact vecOfFn_eq_mkVec z0 z1 z2 h3 z4 z5 z6 rfl z8 z9 z10 rfl z12 h13 rfl rfl
    z16 z17 z18 rfl z20 h21 rfl rfl z24 h25 rfl rfl z28 h29 h30 rfl

/-! ### 5. Main Classification Theorems: Completeness, Soundness, Pairwise Non-Isomorphism -/

/-- **Main Orbit Completeness Theorem**:
Every valid top-half configuration `n : ℕ → ℕ` (`ValidTop5 n`) is `S_5`-equivalent to one of
the 92 canonical orbits in `OrbitsData.orbits92`. -/
theorem validTop5_equiv_orbits92 {n : ℕ → ℕ} (hn : ValidTop5 n) :
    ∃ (σ : Equiv.Perm (Fin 5)) (o : List ℕ), o ∈ orbits92 ∧
      ∀ A < 32, permCount σ n A = o.count A := by
  obtain ⟨σ₁, ci, hci, hE⟩ := validTop5_exists_canon_edge_case hn
  have hn1 : ValidTop5 (permCount σ₁ n) := validTop5_permCount σ₁ hn
  have hcases : ci = 0 ∨ ci = 1 ∨ ci = 2 ∨ ci = 3 ∨ ci = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · have hmem := case_1edge_mem hn1 hE
    obtain ⟨σ₂, o, ho, heq⟩ := exists_orbit_of_checkCerts cert_1edge_ok hmem
    refine ⟨σ₁.trans σ₂, o, ho, fun A hA => ?_⟩
    rw [permCount_trans σ₁ σ₂ n hA]; exact heq A hA
  · have hmem := case_2star_mem hn1 hE
    obtain ⟨σ₂, o, ho, heq⟩ := exists_orbit_of_checkCerts cert_2star_ok hmem
    refine ⟨σ₁.trans σ₂, o, ho, fun A hA => ?_⟩
    rw [permCount_trans σ₁ σ₂ n hA]; exact heq A hA
  · exact False.elim (case_3star_false hn1 hE)
  · have hmem := case_4star_mem hn1 hE
    obtain ⟨σ₂, o, ho, heq⟩ := exists_orbit_of_checkCerts cert_4star_ok hmem
    refine ⟨σ₁.trans σ₂, o, ho, fun A hA => ?_⟩
    rw [permCount_trans σ₁ σ₂ n hA]; exact heq A hA
  · exact False.elim (case_triangle_false hn1 hE)

private theorem sum_range_eq_foldl (f : ℕ → ℕ) : ∀ N : ℕ,
    ∑ A ∈ range N, f A = ((List.range N).map f).foldl (· + ·) 0 := by
  intro N
  have hfold : ∀ acc (l : List ℕ), l.foldl (· + ·) acc = acc + l.sum := by
    intro acc l; induction l generalizing acc with
    | nil => simp
    | cons a t ih => simp [List.foldl_cons, ih]; omega
  rw [hfold, zero_add]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, ih]

private theorem sum_filter_range_eq_foldl (f : ℕ → ℕ) (P : ℕ → Bool) : ∀ N : ℕ,
    ∑ A ∈ (range N).filter (fun A => P A = true), f A =
      (List.range N).foldl (fun acc m => if P m then acc + f m else acc) 0 := by
  intro N
  have aux : ∀ M acc,
      (List.range M).foldl (fun a m => if P m then a + f m else a) acc =
        acc + ∑ A ∈ (range M).filter (fun A => P A = true), f A := by
    intro M
    induction M with
    | zero => intro acc; simp
    | succ M ih =>
      intro acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Finset.range_add_one, Finset.filter_insert]
      have hnotmem : M ∉ (range M).filter (fun A => P A = true) := by simp
      cases hP : P M
      · simp
      · simp [Finset.sum_insert, hnotmem]; omega
  simpa using (aux N 0).symm

/-- **Orbit Soundness Theorem**: Every one of the 92 orbits in `orbits92` has length 17,
entries in `{0..31}`, and satisfies `ValidTop5 (fun A => o.count A)`. -/
theorem orbits92_sound :
    ∀ o ∈ orbits92, o.length = 17 ∧ (∀ x ∈ o, x < 32) ∧ ValidTop5 (fun A => o.count A) := by
  intro o ho
  have h := orbits92_all_valid
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hlen, hlt⟩, hval⟩ := h o ho
  refine ⟨hlen, hlt, ?_⟩
  simp only [validVec, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne] at hval
  obtain ⟨⟨⟨_, hfold⟩, hrows⟩, hdisj⟩ := hval
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_range_eq_foldl]; exact hfold
  · intro i hi
    have hri := hrows i hi
    rw [sum_filter_range_eq_foldl]
    have hfold_eq :
        (List.range 32).foldl (fun acc m => if m.testBit i then acc + o.count m else acc) 0 =
        (List.range 32).foldl (fun acc m => if m.testBit i then acc + (orbitVec o)[m]! else acc) 0 := by
      have aux : ∀ M ≤ 32, ∀ acc,
          (List.range M).foldl (fun a m => if m.testBit i then a + o.count m else a) acc =
          (List.range M).foldl (fun a m => if m.testBit i then a + (orbitVec o)[m]! else a) acc := by
        intro M hM
        induction M with
        | zero => intro acc; rfl
        | succ M ih =>
          intro acc
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
              List.foldl_append, List.foldl_cons, List.foldl_nil, ih (Nat.le_of_succ_le hM)]
          have hMm : M < 32 := Nat.lt_of_succ_le hM
          have hget : (orbitVec o)[M]! = o.count M := by simp [orbitVec, hMm]
          rw [hget]
      exact aux 32 (le_refl 32) 0
    rw [hfold_eq]; exact hri
  · intro A hA B hB hAB
    have hd := hdisj A hA B hB
    have hgetA : (orbitVec o)[A]! = o.count A := by simp [orbitVec, hA]
    have hgetB : (orbitVec o)[B]! = o.count B := by simp [orbitVec, hB]
    rw [hgetA, hgetB] at hd
    rcases hd with (hne | h0) | h0
    · exact absurd hAB hne
    · exact Or.inl h0
    · exact Or.inr h0

/-! #### Pairwise non-isomorphism of all 92 orbits -/

private theorem allDistinct_getElem_ne : ∀ (xs : List (List ℕ)),
    allDistinct xs = true → ∀ i j (hi : i < xs.length) (hj : j < xs.length),
      xs[i] = xs[j] → i = j
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | x :: rest, h, i, j, hi, hj, heq => by
    simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      beq_iff_eq] at h
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        exfalso
        have hmem : rest[j]'(Nat.lt_of_succ_lt_succ hj) ∈ rest := List.getElem_mem _
        exact h.1 _ hmem (by simpa using heq.symm)
    | succ i =>
      cases j with
      | zero =>
        exfalso
        have hmem : rest[i]'(Nat.lt_of_succ_lt_succ hi) ∈ rest := List.getElem_mem _
        exact h.1 _ hmem (by simpa using heq)
      | succ j =>
        congr 1
        exact allDistinct_getElem_ne rest h.2 i j (Nat.lt_of_succ_lt_succ hi)
          (Nat.lt_of_succ_lt_succ hj) (by simpa using heq)

private theorem allPerms5_distinct : allDistinct allPerms5 = true := by decide +kernel

/-- Every `σ ∈ S_5` appears at some index `pi < 120` in `allPerms5` (by pigeonhole on
`|Fin 120| = |Equiv.Perm (Fin 5)| = 120`). -/
theorem exists_idx_of_perm5 (σ : Equiv.Perm (Fin 5)) :
    ∃ (pi : ℕ) (hpi : pi < 120), perm5OfIdx pi hpi = σ := by
  let f : Fin 120 → Equiv.Perm (Fin 5) := fun i => perm5OfIdx i.val i.isLt
  have hlen5 : ∀ i < 120, (allPerms5[i]!).length = 5 := by
    have h := allPerms5_valid
    simp only [List.all_eq_true, isPerm5, Bool.and_eq_true, beq_iff_eq] at h
    intro i hi
    have hi' : i < allPerms5.length := by rwa [allPerms5_length]
    have hget : allPerms5[i]! = allPerms5[i] := by simp [hi']
    rw [hget]; exact (h _ (List.getElem_mem _)).1
  have hinj : Function.Injective f := by
    intro i j hij
    have heq_list : allPerms5[i.val]'(by rw [allPerms5_length]; exact i.isLt) =
        allPerms5[j.val]'(by rw [allPerms5_length]; exact j.isLt) := by
      have hi' : i.val < allPerms5.length := by rw [allPerms5_length]; exact i.isLt
      have hj' : j.val < allPerms5.length := by rw [allPerms5_length]; exact j.isLt
      have hli : (allPerms5[i.val]'hi').length = 5 := by
        have := hlen5 i.val i.isLt; simpa [hi'] using this
      have hlj : (allPerms5[j.val]'hj').length = 5 := by
        have := hlen5 j.val j.isLt; simpa [hj'] using this
      apply List.ext_getElem (hli.trans hlj.symm)
      intro k hk1 hk2
      have hk5 : k < 5 := hli ▸ hk1
      have hfk := congrArg (fun τ : Equiv.Perm (Fin 5) => (τ ⟨k, hk5⟩).val) hij
      change (allPerms5[i.val]!)[k]! = (allPerms5[j.val]!)[k]! at hfk
      simpa [hi', hj', hk1, hk2] using hfk
    have hidx : i.val = j.val :=
      allDistinct_getElem_ne allPerms5 allPerms5_distinct i.val j.val
        (by rw [allPerms5_length]; exact i.isLt) (by rw [allPerms5_length]; exact j.isLt) heq_list
    exact Fin.ext hidx
  have hcard : Fintype.card (Fin 120) = Fintype.card (Equiv.Perm (Fin 5)) := by
    simp only [Fintype.card_fin, Fintype.card_perm]; decide
  have hsurj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩ |>.2
  obtain ⟨i, hi⟩ := hsurj σ
  exact ⟨i.val, i.isLt, hi⟩

private theorem listLexGt_irrefl : ∀ a : List ℕ, listLexGt a a = false
  | [] => rfl
  | x :: xs => by simp [listLexGt, listLexGt_irrefl xs]

private theorem listLexGt_asym : ∀ a b : List ℕ, listLexGt a b = true → listLexGt b a = false
  | [], _, h => by simp [listLexGt] at h
  | _ :: _, [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [listLexGt] at h ⊢
    by_cases hxy : x = y
    · subst hxy; simp only [beq_self_eq_true, ↓reduceIte] at h ⊢; exact listLexGt_asym xs ys h
    · have hne : (x == y) = false := beq_false_of_ne hxy
      have hne' : (y == x) = false := beq_false_of_ne (Ne.symm hxy)
      simp only [hne, hne', Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
        decide_eq_false_iff_not] at h ⊢
      omega

private theorem listLexGt_trans : ∀ a b c : List ℕ,
    listLexGt a b = true → listLexGt b c = true → listLexGt a c = true
  | [], _, _, h, _ => by simp [listLexGt] at h
  | _ :: _, [], _, _, h => by simp [listLexGt] at h
  | _ :: _, _ :: _, [], _, _ => rfl
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    simp only [listLexGt] at h1 h2 ⊢
    by_cases hxy : x = y
    · subst hxy
      simp only [beq_self_eq_true, ↓reduceIte] at h1
      by_cases hyz : x = z
      · subst hyz
        simp only [beq_self_eq_true, ↓reduceIte] at h2 ⊢
        exact listLexGt_trans xs ys zs h1 h2
      · have hne : (x == z) = false := beq_false_of_ne hyz
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
        exact h2
    · have hne1 : (x == y) = false := beq_false_of_ne hxy
      simp only [hne1, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h1
      by_cases hyz : y = z
      · subst hyz
        simp only [hne1, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]; exact h1
      · have hne2 : (y == z) = false := beq_false_of_ne hyz
        simp only [hne2, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h2
        have hxz : (x == z) = false := beq_false_of_ne (by omega)
        simp only [hxz, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]; omega

private theorem listLexGt_total : ∀ a b : List ℕ, a.length = b.length →
    a = b ∨ listLexGt a b = true ∨ listLexGt b a = true
  | [], [], _ => Or.inl rfl
  | x :: xs, y :: ys, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    by_cases hxy : x = y
    · subst hxy
      rcases listLexGt_total xs ys hlen with rfl | h | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (by simp [listLexGt, h]))
      · exact Or.inr (Or.inr (by simp [listLexGt, h]))
    · by_cases hlt : x > y
      · right; left; simp [listLexGt, beq_false_of_ne hxy, hlt]
      · right; right; simp [listLexGt, beq_false_of_ne (Ne.symm hxy)]; omega

private theorem foldl_lexMax_spec (f : List ℕ → List ℕ) (ps : List (List ℕ)) (init : List ℕ)
    (hinit : init.length = 32) (hf : ∀ p ∈ ps, (f p).length = 32) :
    let m := ps.foldl (fun best p => let cur := f p; if listLexGt cur best then cur else best) init
    m.length = 32 ∧
    (m = init ∨ ∃ p ∈ ps, m = f p) ∧
    (∀ x, (x = init ∨ ∃ p ∈ ps, x = f p) → x = m ∨ listLexGt m x = true) := by
  induction ps generalizing init with
  | nil =>
    refine ⟨hinit, Or.inl rfl, fun x hx => ?_⟩
    rcases hx with rfl | ⟨_, h, _⟩
    · exact Or.inl rfl
    · cases h
  | cons p ps ih =>
    simp only [List.foldl_cons]
    have hfp : (f p).length = 32 := hf p (by simp)
    have hps : ∀ q ∈ ps, (f q).length = 32 := fun q hq => hf q (by simp [hq])
    set init' := if listLexGt (f p) init then f p else init with hinit'_def
    have hinit' : init'.length = 32 := by
      rw [hinit'_def]; split_ifs <;> assumption
    obtain ⟨hm_len, hm_mem, hm_max⟩ := ih init' hinit' hps
    refine ⟨hm_len, ?_, ?_⟩
    · rcases hm_mem with h | ⟨q, hq, h⟩
      · by_cases hcmp : listLexGt (f p) init = true
        · have heq' : init' = f p := by simp only [hinit'_def, hcmp, ↓reduceIte]
          exact Or.inr ⟨p, by simp, h.trans heq'⟩
        · have heq' : init' = init := by simp [hinit'_def, hcmp]
          exact Or.inl (h.trans heq')
      · exact Or.inr ⟨q, by simp [hq], h⟩
    · intro x hx
      have hge_init' : init' = init ∨ listLexGt init' init = true := by
        rw [hinit'_def]; split_ifs with h
        · exact Or.inr h
        · exact Or.inl rfl
      have hge_fp : f p = init' ∨ listLexGt init' (f p) = true := by
        rw [hinit'_def]; split_ifs with h
        · exact Or.inl rfl
        · rcases listLexGt_total (f p) init (hfp.trans hinit.symm) with heq | h1 | h2
          · exact Or.inl heq
          · exact absurd h1 h
          · exact Or.inr h2
      have hm_ge_init' := hm_max init' (Or.inl rfl)
      rcases hx with rfl | ⟨q, hq, rfl⟩
      · rcases hge_init' with heq | hgt
        · rw [← heq]; exact hm_ge_init'
        · rcases hm_ge_init' with hm_eq | hmgt
          · rw [← hm_eq]; exact Or.inr hgt
          · exact Or.inr (listLexGt_trans _ _ _ hmgt hgt)
      · simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · rcases hge_fp with heq | hgt
          · rw [heq]; exact hm_ge_init'
          · rcases hm_ge_init' with hm_eq | hmgt
            · rw [← hm_eq]; exact Or.inr hgt
            · exact Or.inr (listLexGt_trans _ _ _ hmgt hgt)
        · exact hm_max (f q) (Or.inr ⟨q, hq, rfl⟩)

private theorem permVec_eq_vecOfFn (pi : ℕ) (hpi : pi < 120) (n : ℕ → ℕ) :
    permVec (allPerms5[pi]!) (vecOfFn n) = vecOfFn (permCount (perm5OfIdx pi hpi) n) := by
  apply List.ext_getElem (by simp [permVec, vecOfFn])
  intro m hm1 _
  have hm : m < 32 := by simpa [permVec] using hm1
  simp only [permVec, vecOfFn, List.getElem_map, List.getElem_range, permCount]
  rw [← permMask_symm_ofIdx pi hpi hm]
  have hlt := permMask_lt (perm5OfIdx pi hpi).symm m
  simp [hlt]

private theorem canonVec_permCount (σ : Equiv.Perm (Fin 5)) (n : ℕ → ℕ) :
    canonVec (vecOfFn (permCount σ n)) = canonVec (vecOfFn n) := by
  have hlen1 : (vecOfFn n).length = 32 := by simp [vecOfFn]
  have hlen2 : (vecOfFn (permCount σ n)).length = 32 := by simp [vecOfFn]
  have hplen : ∀ v : List ℕ, ∀ p ∈ allPerms5, (permVec p v).length = 32 := fun v p _ => by
    simp [permVec]
  obtain ⟨m1_len, m1_mem, m1_max⟩ :=
    foldl_lexMax_spec (fun p => permVec p (vecOfFn n)) allPerms5 (vecOfFn n) hlen1 (hplen _)
  obtain ⟨m2_len, m2_mem, m2_max⟩ :=
    foldl_lexMax_spec (fun p => permVec p (vecOfFn (permCount σ n))) allPerms5
      (vecOfFn (permCount σ n)) hlen2 (hplen _)
  have hrep : ∀ (f : ℕ → ℕ) (τ : Equiv.Perm (Fin 5)),
      ∃ p ∈ allPerms5, vecOfFn (permCount τ f) = permVec p (vecOfFn f) := by
    intro f τ
    obtain ⟨pi, hpi, hpeq⟩ := exists_idx_of_perm5 τ
    refine ⟨allPerms5[pi]!, ?_, ?_⟩
    · have hpi' : pi < allPerms5.length := by rwa [allPerms5_length]
      have : allPerms5[pi]! = allPerms5[pi] := by simp [hpi']
      rw [this]; exact List.getElem_mem _
    · rw [permVec_eq_vecOfFn pi hpi f, hpeq]
  have hsub21 : ∀ x, (x = vecOfFn (permCount σ n) ∨ ∃ p ∈ allPerms5, x = permVec p (vecOfFn (permCount σ n))) →
      x = vecOfFn n ∨ ∃ q ∈ allPerms5, x = permVec q (vecOfFn n) := by
    intro x hx
    rcases hx with rfl | ⟨p, hp, rfl⟩
    · right; exact hrep n σ
    · obtain ⟨pi, hpi_len, hpi_eq⟩ := List.mem_iff_getElem.1 hp
      have hpi : pi < 120 := by rwa [allPerms5_length] at hpi_len
      have hpe : p = allPerms5[pi]! := by simp [hpi_len, hpi_eq]
      rw [hpe, permVec_eq_vecOfFn pi hpi]
      have heq : vecOfFn (permCount (perm5OfIdx pi hpi) (permCount σ n)) =
          vecOfFn (permCount (σ.trans (perm5OfIdx pi hpi)) n) := by
        apply vecOfFn_eq_of_forall (by simp [vecOfFn])
        intro m hm; rw [vecOfFn_getElem! _ hm, permCount_trans σ _ n hm]
      rw [heq]; right; exact hrep n _
  have hsub12 : ∀ x, (x = vecOfFn n ∨ ∃ p ∈ allPerms5, x = permVec p (vecOfFn n)) →
      x = vecOfFn (permCount σ n) ∨ ∃ q ∈ allPerms5, x = permVec q (vecOfFn (permCount σ n)) := by
    intro x hx
    have hback : vecOfFn n = vecOfFn (permCount σ.symm (permCount σ n)) := by
      apply vecOfFn_eq_of_forall (by simp [vecOfFn])
      intro m hm; rw [vecOfFn_getElem! _ hm, permCount_symm_left σ n hm]
    rcases hx with rfl | ⟨p, hp, rfl⟩
    · rw [hback]; right; exact hrep _ σ.symm
    · obtain ⟨pi, hpi_len, hpi_eq⟩ := List.mem_iff_getElem.1 hp
      have hpi : pi < 120 := by rwa [allPerms5_length] at hpi_len
      have hpe : p = allPerms5[pi]! := by simp [hpi_len, hpi_eq]
      rw [hpe, permVec_eq_vecOfFn pi hpi]
      have heq : vecOfFn (permCount (perm5OfIdx pi hpi) n) =
          vecOfFn (permCount (σ.symm.trans (perm5OfIdx pi hpi)) (permCount σ n)) := by
        apply vecOfFn_eq_of_forall (by simp [vecOfFn])
        intro m hm
        rw [vecOfFn_getElem! _ hm, permCount_trans σ.symm _ _ hm]
        simp only [permCount, Equiv.symm_symm]
        rw [permMask_symm_left σ (permMask_lt _ _)]
      rw [heq]; right; exact hrep _ _
  have h12 := m1_max _ (hsub21 _ m2_mem)
  have h21 := m2_max _ (hsub12 _ m1_mem)
  change _ = _
  rcases h12 with h | h1
  · exact h
  · rcases h21 with h | h2
    · exact h.symm
    · exact absurd (listLexGt_asym _ _ h1) (by simp [h2])

/-- **Exact Pairwise Non-Isomorphism Theorem**:
No two distinct orbits in `orbits92` are `S_5`-equivalent; hence there are **exact 92**
non-isomorphic `S_5 × S_17` top-half orbits. -/
theorem orbits92_pairwise_nonisomorphic (i j : ℕ) (hi : i < 92) (hj : j < 92)
    (σ : Equiv.Perm (Fin 5))
    (heq : ∀ A < 32, permCount σ (fun m => (orbits92[i]'(by rw [orbits92_length]; exact hi)).count m) A =
      (orbits92[j]'(by rw [orbits92_length]; exact hj)).count A) :
    i = j := by
  let ni : ℕ → ℕ := fun m => (orbits92[i]'(by rw [orbits92_length]; exact hi)).count m
  let nj : ℕ → ℕ := fun m => (orbits92[j]'(by rw [orbits92_length]; exact hj)).count m
  have hvec : vecOfFn (permCount σ ni) = vecOfFn nj := by
    apply vecOfFn_eq_of_forall (by simp [vecOfFn])
    intro m hm; rw [vecOfFn_getElem! _ hm]; exact heq m hm
  have hcan : canonVec (vecOfFn ni) = canonVec (vecOfFn nj) := by
    rw [← canonVec_permCount σ ni, hvec]
  have hlen : (orbits92Vecs.map canonVec).length = 92 := by
    simp only [List.length_map, orbits92Vecs, orbits92_length]
  have hget : ∀ k (hk : k < 92),
      (orbits92Vecs.map canonVec)[k]'(hlen ▸ hk) =
        canonVec (vecOfFn (fun m => (orbits92[k]'(by rw [orbits92_length]; exact hk)).count m)) := by
    intro k hk
    simp only [List.getElem_map, orbits92Vecs]
    rfl
  apply allDistinct_getElem_ne _ orbits92_canon_distinct i j (hlen ▸ hi) (hlen ▸ hj)
  rw [hget i hi, hget j hj]
  exact hcan

/-! ### 6. End-to-End Reduction from ANY 9-block `(18, 11, 3)`-covering to `orbits92` -/

/-- **End-to-End Reduction Theorem**:
Given ANY 9-block `(18, 11, 3)`-covering `B`, there exist a degree-5 point `p₀`, an
embedding `eB : Fin 5 ↪ Fin 9` enumerating its 5 incident blocks, a bijection
`eQ : Fin 17 ≃ {q : Fin 18 // q ≠ p₀}`, and an orbit `o ∈ orbits92` (matching
`proof_c18_11_3/top5_orbits.txt` verbatim) such that every column's 5-bit incidence mask
equals `o[k]`. -/
theorem covering9_reduces_to_orbits92 (B : Fin 9 → Finset (Fin 18)) (hB : ∀ j, (B j).card = 11)
    (hcov : ∀ x y z : Fin 18, x ≠ y → x ≠ z → y ≠ z → ∃ j, x ∈ B j ∧ y ∈ B j ∧ z ∈ B j) :
    ∃ (p₀ : Fin 18) (eB : Fin 5 ↪ Fin 9) (eQ : Fin 17 ≃ {q : Fin 18 // q ≠ p₀})
      (o : List ℕ), o ∈ orbits92 ∧
      (∀ i : Fin 5, p₀ ∈ B (eB i)) ∧
      (∀ j : Fin 9, p₀ ∈ B j → ∃ i : Fin 5, eB i = j) ∧
      (∀ k : Fin 17,
        (decide ((eQ k).val ∈ B (eB 0))).toNat +
        2 * (decide ((eQ k).val ∈ B (eB 1))).toNat +
        4 * (decide ((eQ k).val ∈ B (eB 2))).toNat +
        8 * (decide ((eQ k).val ∈ B (eB 3))).toNat +
        16 * (decide ((eQ k).val ∈ B (eB 4))).toNat =
        o[k.val]!) := by
  classical
  obtain ⟨p₀, hp₀⟩ := exists_degree_five B hB hcov
  set F : Finset (Fin 9) := univ.filter fun j => p₀ ∈ B j
  have hFcard : Fintype.card F = 5 := by rw [Fintype.card_coe]; exact hp₀
  let eF0 : Fin 5 ≃ F := (Fintype.equivFinOfCardEq hFcard).symm
  let Q : Finset (Fin 18) := univ.erase p₀
  have hQcard : Q.card = 17 := by simp [Q]
  let code0 : Fin 18 → ℕ := fun q =>
    (decide (q ∈ B (eF0 0).val)).toNat +
    2 * (decide (q ∈ B (eF0 1).val)).toNat +
    4 * (decide (q ∈ B (eF0 2).val)).toNat +
    8 * (decide (q ∈ B (eF0 3).val)).toNat +
    16 * (decide (q ∈ B (eF0 4).val)).toNat
  have hcode0_lt : ∀ q, code0 q < 32 := fun q => (aux5 _ _ _ _ _).1
  have hcode0_bit : ∀ (i : Fin 5) q, (code0 q).testBit i ↔ q ∈ B (eF0 i).val := by
    intro i q
    have h := aux5 (decide (q ∈ B (eF0 0).val)) (decide (q ∈ B (eF0 1).val))
      (decide (q ∈ B (eF0 2).val)) (decide (q ∈ B (eF0 3).val)) (decide (q ∈ B (eF0 4).val))
    fin_cases i
    · change (code0 q).testBit 0 = true ↔ _; rw [h.2.1]; simp
    · change (code0 q).testBit 1 = true ↔ _; rw [h.2.2.1]; simp
    · change (code0 q).testBit 2 = true ↔ _; rw [h.2.2.2.1]; simp
    · change (code0 q).testBit 3 = true ↔ _; rw [h.2.2.2.2.1]; simp
    · change (code0 q).testBit 4 = true ↔ _; rw [h.2.2.2.2.2]; simp
  let n0 : ℕ → ℕ := fun A => (Q.filter fun q => code0 q = A).card
  have hn0 : ValidTop5 n0 := by
    refine ⟨?_, ?_, ?_⟩
    · have := Finset.card_eq_sum_card_fiberwise (s := Q) (t := range 32) (f := code0)
        (by intro q _; simpa using hcode0_lt q)
      simpa [hQcard, n0] using this.symm
    · intro i hi
      have key := fiber_sum Q code0 (fun A => A.testBit i) (fun q _ => hcode0_lt q)
      rw [key]
      have hfil : (Q.filter fun q => (code0 q).testBit i) = (B (eF0 ⟨i, hi⟩).val).erase p₀ := by
        ext q
        simp only [mem_filter, mem_erase, Q, mem_univ, and_true]
        rw [hcode0_bit ⟨i, hi⟩ q]
      rw [hfil, Finset.card_erase_of_mem, hB]
      exact (mem_filter.1 (eF0 ⟨i, hi⟩).property).2
    · intro A hA B' hB' hAB
      by_contra hcon
      push Not at hcon
      obtain ⟨hA0, hB0⟩ := hcon
      obtain ⟨q, hq⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hA0)
      obtain ⟨s, hs⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hB0)
      simp only [mem_filter] at hq hs
      have hqp : q ≠ p₀ := (mem_erase.1 hq.1).1
      have hsp : s ≠ p₀ := (mem_erase.1 hs.1).1
      by_cases hqs : q = s
      · subst hqs
        have hAB' : A = B' := by rw [← hq.2, ← hs.2]
        subst hAB'
        have hA0' : A = 0 := by simpa using hAB
        obtain ⟨s', hs'Q, hs'⟩ : ∃ s' ∈ Q, s' ≠ q := by
          by_contra hno
          push Not at hno
          have : Q ⊆ {q} := fun x hx => by simpa using hno x hx
          have := Finset.card_le_card this
          simp [hQcard] at this
        have hs'p : s' ≠ p₀ := (mem_erase.1 hs'Q).1
        obtain ⟨j, hpj, hqj, _⟩ := hcov p₀ q s' hqp.symm hs'p.symm (Ne.symm hs')
        have hjF : j ∈ F := mem_filter.2 ⟨mem_univ _, hpj⟩
        let i : Fin 5 := eF0.symm ⟨j, hjF⟩
        have hbit : (code0 q).testBit i = true :=
          (hcode0_bit i q).2 (by simpa [i] using hqj)
        rw [hq.2, hA0'] at hbit; simp at hbit
      · obtain ⟨j, hpj, hqj, hsj⟩ := hcov p₀ q s hqp.symm hsp.symm hqs
        have hjF : j ∈ F := mem_filter.2 ⟨mem_univ _, hpj⟩
        let i : Fin 5 := eF0.symm ⟨j, hjF⟩
        have h1 : (code0 q).testBit i = true := (hcode0_bit i q).2 (by simpa [i] using hqj)
        have h2 : (code0 s).testBit i = true := (hcode0_bit i s).2 (by simpa [i] using hsj)
        rw [hq.2] at h1; rw [hs.2] at h2
        have : (A &&& B').testBit i = true := by simp [Nat.testBit_and, h1, h2]
        rw [hAB] at this; simp at this
  obtain ⟨σ, o, ho, hperm⟩ := validTop5_equiv_orbits92 hn0
  let eF : Fin 5 ≃ F := σ.symm.trans eF0
  let eB : Fin 5 ↪ Fin 9 := ⟨fun i => (eF i).val, fun i j hij => eF.injective (Subtype.ext hij)⟩
  let code : Fin 18 → ℕ := fun q =>
    (decide (q ∈ B (eB 0))).toNat +
    2 * (decide (q ∈ B (eB 1))).toNat +
    4 * (decide (q ∈ B (eB 2))).toNat +
    8 * (decide (q ∈ B (eB 3))).toNat +
    16 * (decide (q ∈ B (eB 4))).toNat
  have hcode_eq : ∀ q, code q = permMask σ (code0 q) := by
    intro q
    apply eq_of_testBit5 (aux5 _ _ _ _ _).1 (permMask_lt _ _)
    intro i
    rw [permMask_testBit]
    have h1 := aux5 (decide (q ∈ B (eB 0))) (decide (q ∈ B (eB 1)))
      (decide (q ∈ B (eB 2))) (decide (q ∈ B (eB 3))) (decide (q ∈ B (eB 4)))
    have h2 : (code0 q).testBit (σ.symm i) = decide (q ∈ B (eF0 (σ.symm i)).val) := by
      have hb := hcode0_bit (σ.symm i) q
      by_cases hmem : q ∈ B (eF0 (σ.symm i)).val
      · simp [hmem, hb.2 hmem]
      · simp only [hmem, decide_false]
        cases h : (code0 q).testBit (σ.symm i)
        · rfl
        · exact absurd (hb.1 h) hmem
    rw [h2]
    fin_cases i
    · exact h1.2.1
    · exact h1.2.2.1
    · exact h1.2.2.2.1
    · exact h1.2.2.2.2.1
    · exact h1.2.2.2.2.2
  have hmult : ∀ A < 32, (Q.filter fun q => code q = A).card = o.count A := by
    intro A hA
    rw [← hperm A hA]
    simp only [permCount, n0]
    congr 1; ext q
    simp only [mem_filter, hcode_eq]
    constructor
    · rintro ⟨hq, h⟩; refine ⟨hq, ?_⟩
      have := congrArg (permMask σ.symm) h
      rwa [permMask_symm_left σ (hcode0_lt q)] at this
    · rintro ⟨hq, h⟩; refine ⟨hq, ?_⟩
      rw [h, permMask_symm_right σ hA]
  have ho_info := orbits92_all_valid
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ho_info
  obtain ⟨⟨ho_len, ho_lt⟩, _⟩ := ho_info o ho
  let fQ : {q : Fin 18 // q ≠ p₀} → ℕ := fun q => code q.val
  let fO : Fin 17 → ℕ := fun k => o[k.val]'(by rw [ho_len]; exact k.isLt)
  have hfib : ∀ A : ℕ, Fintype.card {q : {q : Fin 18 // q ≠ p₀} // fQ q = A} =
      Fintype.card {k : Fin 17 // fO k = A} := by
    intro A
    by_cases hA : A < 32
    · have hL : Fintype.card {q : {q : Fin 18 // q ≠ p₀} // fQ q = A} =
          (Q.filter fun q => code q = A).card := by
        rw [Fintype.card_subtype]
        refine Finset.card_nbij (fun q => q.val) ?_ ?_ ?_
        · intro q hq; simp only [mem_coe, mem_filter, mem_univ, true_and, fQ] at hq
          exact mem_coe.2 (mem_filter.2 ⟨mem_erase.2 ⟨q.property, mem_univ _⟩, hq⟩)
        · intro q1 _ q2 _ h; exact Subtype.ext h
        · intro q hq; simp only [mem_coe, mem_filter, Q, mem_erase, mem_univ, and_true] at hq
          exact ⟨⟨q, hq.1⟩, by simp [fQ, hq.2], rfl⟩
      have hR : Fintype.card {k : Fin 17 // fO k = A} = o.count A := by
        rw [Fintype.card_subtype]
        have : o.count A = ((List.finRange 17).filter fun k => fO k == A).length := by
          have hmap : o = (List.finRange 17).map fO := by
            apply List.ext_getElem (by simp [ho_len])
            intro i hi1 hi2; simp [fO]
          conv_lhs => rw [hmap]
          rw [List.count_eq_length_filter, List.filter_map]
          simp [Function.comp_def]
        rw [this]
        have hnodup : (List.finRange 17).Nodup := List.nodup_finRange 17
        rw [← List.toFinset_card_of_nodup (hnodup.filter _)]
        congr 1; ext k; simp
      rw [hL, hR, hmult A hA]
    · have hL : Fintype.card {q : {q : Fin 18 // q ≠ p₀} // fQ q = A} = 0 := by
        rw [Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨q, hq⟩ => hA ?_⟩
        rw [← hq]; exact (aux5 _ _ _ _ _).1
      have hR : Fintype.card {k : Fin 17 // fO k = A} = 0 := by
        rw [Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨k, hk⟩ => hA ?_⟩
        rw [← hk]; exact ho_lt _ (List.getElem_mem _)
      rw [hL, hR]
  let g : ∀ A : ℕ, {k : Fin 17 // fO k = A} ≃ {q : {q : Fin 18 // q ≠ p₀} // fQ q = A} :=
    fun A => Classical.choice (Fintype.card_eq.1 (hfib A).symm)
  let e1 : Fin 17 ≃ Σ A : ℕ, {k : Fin 17 // fO k = A} :=
    (Equiv.sigmaFiberEquiv fO).symm
  let e2 : (Σ A : ℕ, {k : Fin 17 // fO k = A}) ≃ (Σ A : ℕ, {q : {q : Fin 18 // q ≠ p₀} // fQ q = A}) :=
    Equiv.sigmaCongrRight g
  let e3 : (Σ A : ℕ, {q : {q : Fin 18 // q ≠ p₀} // fQ q = A}) ≃ {q : Fin 18 // q ≠ p₀} :=
    Equiv.sigmaFiberEquiv fQ
  let eQ : Fin 17 ≃ {q : Fin 18 // q ≠ p₀} := (e1.trans e2).trans e3
  refine ⟨p₀, eB, eQ, o, ho, ?_, ?_, ?_⟩
  · intro i; exact (mem_filter.1 (eF i).property).2
  · intro j hj
    have hjF : j ∈ F := mem_filter.2 ⟨mem_univ _, hj⟩
    have hpre : eB (eF.symm ⟨j, hjF⟩) = j := by
      change (eF (eF.symm ⟨j, hjF⟩)).val = j
      simp
    exact ⟨eF.symm ⟨j, hjF⟩, hpre⟩
  · intro k
    have hk : fQ (eQ k) = fO k := (g (fO k) ⟨k, rfl⟩).property
    simpa [fQ, fO, code, ho_len, k.isLt] using hk

#print axioms validTop5_equiv_orbits92
#print axioms orbits92_sound
#print axioms orbits92_pairwise_nonisomorphic
#print axioms covering9_reduces_to_orbits92

end CoveringDesign.Orbits

