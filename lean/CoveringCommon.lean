import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Push

/-!
# Shared Covering-Design Infrastructure

Basic definitions and Schönheim recursion lemmas for finite `(V, k, t)`-covering designs,
using zero `sorry`, zero `native_decide`, and zero `bv_decide`.
-/

namespace CoveringDesign

open Finset

/-- A family of blocks `B` indexed by `F` is a `(V, k, t)`-covering design if every block
is a `k`-subset of `V` and every `t`-subset of `V` is contained in at least one block. -/
def IsCovering {α ι : Type*} [DecidableEq α]
    (V : Finset α) (k t : ℕ) (F : Finset ι) (B : ι → Finset α) : Prop :=
  (∀ j ∈ F, B j ⊆ V ∧ (B j).card = k) ∧
  (∀ S : Finset α, S ⊆ V → S.card = t → ∃ j ∈ F, S ⊆ B j)

/-- Any subset `S ⊆ V` of size `≤ t ≤ |V|` extends to a `t`-subset of `V`. -/
theorem extend_to_card {α : Type*} [DecidableEq α] {V S : Finset α} {t : ℕ}
    (hSV : S ⊆ V) (hSt : S.card ≤ t) (htV : t ≤ V.card) :
    ∃ T : Finset α, S ⊆ T ∧ T ⊆ V ∧ T.card = t := by
  have aux : ∀ d : ℕ, ∀ S : Finset α, S ⊆ V → S.card + d = t →
      ∃ T : Finset α, S ⊆ T ∧ T ⊆ V ∧ T.card = t := by
    intro d
    induction d with
    | zero =>
      intro S hSV hcard
      exact ⟨S, Subset.rfl, hSV, by omega⟩
    | succ d ih =>
      intro S hSV hcard
      have hne : (V \ S).Nonempty := by
        refine Finset.card_pos.1 ?_
        have hsd : (V \ S).card = V.card - S.card := Finset.card_sdiff_of_subset hSV
        omega
      obtain ⟨x, hx⟩ := hne
      simp only [Finset.mem_sdiff] at hx
      have hS'V : insert x S ⊆ V := Finset.insert_subset hx.1 hSV
      have hS'card : (insert x S).card + d = t := by
        rw [Finset.card_insert_of_notMem hx.2]
        omega
      obtain ⟨T, hST, hTV, hTc⟩ := ih (insert x S) hS'V hS'card
      exact ⟨T, (Finset.subset_insert x S).trans hST, hTV, hTc⟩
  exact aux (t - S.card) S hSV (by omega)

/-- Derived (link) covering at a point `p ∈ V`. -/
theorem link_covering {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {V : Finset α} {k t : ℕ} {F : Finset ι} {B : ι → Finset α}
    (hcov : IsCovering V k (t + 1) F B) {p : α} (hp : p ∈ V) :
    IsCovering (V.erase p) (k - 1) t (F.filter fun j => p ∈ B j) (fun j => (B j).erase p) := by
  constructor
  · intro j hj
    simp only [Finset.mem_filter] at hj
    obtain ⟨hBV, hBc⟩ := hcov.1 j hj.1
    refine ⟨Finset.erase_subset_erase p hBV, ?_⟩
    rw [Finset.card_erase_of_mem hj.2, hBc]
  · intro S hSV hSc
    have hpS : p ∉ S := fun h => (Finset.mem_erase.1 (hSV h)).1 rfl
    have hsub : insert p S ⊆ V :=
      Finset.insert_subset hp (hSV.trans (Finset.erase_subset p V))
    have hcard : (insert p S).card = t + 1 := by
      rw [Finset.card_insert_of_notMem hpS, hSc]
    obtain ⟨j, hjF, hjS⟩ := hcov.2 (insert p S) hsub hcard
    have hpB : p ∈ B j := hjS (Finset.mem_insert_self p S)
    refine ⟨j, Finset.mem_filter.2 ⟨hjF, hpB⟩, ?_⟩
    intro x hx
    exact Finset.mem_erase.2 ⟨fun h => hpS (h ▸ hx), hjS (Finset.mem_insert_of_mem hx)⟩

/-- Base case `t = 1` of the Schönheim bound: `|V| ≤ |F| * k`. -/
theorem covering_t1 {α ι : Type*} [DecidableEq α]
    {V : Finset α} {k : ℕ} {F : Finset ι} {B : ι → Finset α}
    (hcov : IsCovering V k 1 F B) :
    V.card ≤ F.card * k := by
  have hsub : V ⊆ F.biUnion B := by
    intro x hx
    obtain ⟨j, hjF, hjS⟩ := hcov.2 {x} (Finset.singleton_subset_iff.2 hx) (Finset.card_singleton x)
    exact Finset.mem_biUnion.2 ⟨j, hjF, hjS (Finset.mem_singleton_self x)⟩
  calc V.card
      ≤ (F.biUnion B).card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ F, (B j).card := Finset.card_biUnion_le
    _ = ∑ _j ∈ F, k := Finset.sum_congr rfl fun j hj => (hcov.1 j hj).2
    _ = F.card * k := by simp

/-- Double-counting incidence identity for a covering design. -/
theorem sum_deg_eq {α ι : Type*} [DecidableEq α]
    {V : Finset α} {k t : ℕ} {F : Finset ι} {B : ι → Finset α}
    (hcov : IsCovering V k t F B) :
    ∑ p ∈ V, (F.filter fun j => p ∈ B j).card = F.card * k := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ j ∈ F, ∑ p ∈ V, (if p ∈ B j then (1 : ℕ) else 0) = k := by
    intro j hj
    rw [← Finset.card_filter]
    have hEq : V.filter (fun p => p ∈ B j) = B j := by
      ext p
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨(hcov.1 j hj).1 h, h⟩⟩
    rw [hEq, (hcov.1 j hj).2]
  rw [Finset.sum_congr rfl hinner]
  simp

/-- Schönheim counting step: uniform degree lower bound `r` gives `|V| * r ≤ |F| * k`. -/
theorem schonheim_step {α ι : Type*} [DecidableEq α]
    {V : Finset α} {k t r : ℕ} {F : Finset ι} {B : ι → Finset α}
    (hcov : IsCovering V k t F B)
    (hdeg : ∀ p ∈ V, r ≤ (F.filter fun j => p ∈ B j).card) :
    V.card * r ≤ F.card * k := by
  calc V.card * r
      = ∑ _p ∈ V, r := by simp
    _ ≤ ∑ p ∈ V, (F.filter fun j => p ∈ B j).card := Finset.sum_le_sum hdeg
    _ = F.card * k := sum_deg_eq hcov

/-- Pigeonhole corollary: if every point has degree `≥ r` and `|F| * k < |V| * (r + 1)`,
then some point has exact degree `r`. -/
theorem exists_exact_deg {α ι : Type*} [DecidableEq α]
    {V : Finset α} {k t r : ℕ} {F : Finset ι} {B : ι → Finset α}
    (hcov : IsCovering V k t F B)
    (hdeg : ∀ p ∈ V, r ≤ (F.filter fun j => p ∈ B j).card)
    (hlt : F.card * k < V.card * (r + 1)) :
    ∃ p ∈ V, (F.filter fun j => p ∈ B j).card = r := by
  by_contra hno
  push Not at hno
  have hdeg' : ∀ p ∈ V, r + 1 ≤ (F.filter fun j => p ∈ B j).card := fun p hp =>
    Nat.succ_le_of_lt (lt_of_le_of_ne (hdeg p hp) (Ne.symm (hno p hp)))
  have hle := schonheim_step hcov hdeg'
  omega

/-- Reindex a `Finset ι` of cardinality `m` via an equivalence `Fin m ≃ F`. -/
noncomputable def reindexFinset {ι : Type*} {F : Finset ι} {m : ℕ} (hcard : F.card = m) :
    Fin m ≃ F :=
  (Fintype.equivFinOfCardEq (by simp [hcard])).symm

/-- Pad any `(V, k, t)`-covering with at most `L` blocks to a `Fin L`-indexed covering
by repeating an existing block (requires `1 ≤ t ≤ |V|`). -/
theorem pad_covering {α ι : Type*} [DecidableEq α]
    {V : Finset α} {k t L : ℕ} {F : Finset ι} {B : ι → Finset α}
    (hcov : IsCovering V k t F B) (_ht : 1 ≤ t) (htV : t ≤ V.card) (hFL : F.card ≤ L) :
    ∃ B' : Fin L → Finset α, IsCovering V k t univ B' := by
  classical
  obtain ⟨T, _, hTV, hTc⟩ := extend_to_card (Finset.empty_subset V) (by simp) htV
  obtain ⟨j₀, hj₀F, _⟩ := hcov.2 T hTV hTc
  let e : Fin F.card ≃ F := reindexFinset rfl
  let B' : Fin L → Finset α := fun i =>
    if h : i.val < F.card then B (e ⟨i.val, h⟩).1 else B j₀
  refine ⟨B', ?_, ?_⟩
  · intro i _
    dsimp [B']
    split_ifs with h
    · exact hcov.1 (e ⟨i.val, h⟩).1 (e ⟨i.val, h⟩).2
    · exact hcov.1 j₀ hj₀F
  · intro S hSV hSc
    obtain ⟨j, hjF, hjS⟩ := hcov.2 S hSV hSc
    let idx : Fin F.card := e.symm ⟨j, hjF⟩
    have hlt : idx.val < L := lt_of_lt_of_le idx.isLt hFL
    refine ⟨⟨idx.val, hlt⟩, mem_univ _, ?_⟩
    have hEq : B' ⟨idx.val, hlt⟩ = B j := by
      simp [B', idx.isLt, idx]
    rwa [hEq]

end CoveringDesign
