import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

/-!
# Lemmas 1 & 2 for C(18, 11, 3) > 9

Machine-checked proofs of the first two structural lemmas for any hypothetical
9-block `(18, 11, 3)`-covering design `B : Fin 9 → Finset (Fin 18)`:

1. **`point_degree` (Lemma 1)**: Every point `p : Fin 18` lies in at least `5` blocks.
2. **`exists_degree_five` (Corollary)**: Since `∑ p, r_p = 9 × 11 = 99 < 18 × 6 = 108`,
   there exists a point `p₀ : Fin 18` lying in **exactly** `5` blocks.
3. **`pair_cooccurrence` (Lemma 2)**: Any two distinct points `p ≠ q` lie together in
   at least `2` blocks.

The proof is completely elementary (no `bv_decide`, no `native_decide`, no extra axioms).
-/

namespace CoveringDesign

open Finset

/-- Elementary arithmetic core of Lemma 1: 17 pairwise-intersecting 4-bit codes cannot
have every bit position appearing either 0 or 10 times. -/
theorem coreN (n : ℕ → ℕ)
    (hs : ∑ A ∈ range 16, n A = 17)
    (hr : ∀ i < 4, (∑ A ∈ (range 16).filter (fun A => A.testBit i), n A = 0 ∨
                    ∑ A ∈ (range 16).filter (fun A => A.testBit i), n A = 10))
    (hd : ∀ A < 16, ∀ B < 16, A &&& B = 0 → n A = 0 ∨ n B = 0) : False := by
  have es : ∑ A ∈ range 16, n A =
      n 0 + n 1 + n 2 + n 3 + n 4 + n 5 + n 6 + n 7 +
      n 8 + n 9 + n 10 + n 11 + n 12 + n 13 + n 14 + n 15 := by
    simp [Finset.sum_range_succ]
  have hr0 := hr 0 (by omega)
  have hr1 := hr 1 (by omega)
  have hr2 := hr 2 (by omega)
  have hr3 := hr 3 (by omega)
  have e0 : ∑ A ∈ (range 16).filter (fun A => A.testBit 0), n A =
      n 1 + n 3 + n 5 + n 7 + n 9 + n 11 + n 13 + n 15 := by
    simp [Finset.sum_filter, Finset.sum_range_succ, Nat.testBit]
  have e1 : ∑ A ∈ (range 16).filter (fun A => A.testBit 1), n A =
      n 2 + n 3 + n 6 + n 7 + n 10 + n 11 + n 14 + n 15 := by
    simp [Finset.sum_filter, Finset.sum_range_succ, Nat.testBit]
  have e2 : ∑ A ∈ (range 16).filter (fun A => A.testBit 2), n A =
      n 4 + n 5 + n 6 + n 7 + n 12 + n 13 + n 14 + n 15 := by
    simp [Finset.sum_filter, Finset.sum_range_succ, Nat.testBit]
  have e3 : ∑ A ∈ (range 16).filter (fun A => A.testBit 3), n A =
      n 8 + n 9 + n 10 + n 11 + n 12 + n 13 + n 14 + n 15 := by
    simp [Finset.sum_filter, Finset.sum_range_succ, Nat.testBit]
  rw [es] at hs
  rw [e0] at hr0; rw [e1] at hr1; rw [e2] at hr2; rw [e3] at hr3
  have disj : ∀ A B, A < 16 → B < 16 → A &&& B = 0 → n A = 0 ∨ n B = 0 :=
    fun A B hA hB h => hd A hA B hB h
  have hn0 : n 0 = 0 := by rcases disj 0 0 (by omega) (by omega) rfl with h | h <;> exact h
  have hn1 : n 1 = 0 := by
    by_contra h1
    have h2  := (disj 1 2  (by omega) (by omega) rfl).resolve_left h1
    have h4  := (disj 1 4  (by omega) (by omega) rfl).resolve_left h1
    have h6  := (disj 1 6  (by omega) (by omega) rfl).resolve_left h1
    have h8  := (disj 1 8  (by omega) (by omega) rfl).resolve_left h1
    have h10 := (disj 1 10 (by omega) (by omega) rfl).resolve_left h1
    have h12 := (disj 1 12 (by omega) (by omega) rfl).resolve_left h1
    have h14 := (disj 1 14 (by omega) (by omega) rfl).resolve_left h1
    rcases hr0 with h | h <;> omega
  have hn2 : n 2 = 0 := by
    by_contra h2
    have h1  := (disj 2 1  (by omega) (by omega) rfl).resolve_left h2
    have h4  := (disj 2 4  (by omega) (by omega) rfl).resolve_left h2
    have h5  := (disj 2 5  (by omega) (by omega) rfl).resolve_left h2
    have h8  := (disj 2 8  (by omega) (by omega) rfl).resolve_left h2
    have h9  := (disj 2 9  (by omega) (by omega) rfl).resolve_left h2
    have h12 := (disj 2 12 (by omega) (by omega) rfl).resolve_left h2
    have h13 := (disj 2 13 (by omega) (by omega) rfl).resolve_left h2
    rcases hr1 with h | h <;> omega
  have hn4 : n 4 = 0 := by
    by_contra h4
    have h1  := (disj 4 1  (by omega) (by omega) rfl).resolve_left h4
    have h2  := (disj 4 2  (by omega) (by omega) rfl).resolve_left h4
    have h3  := (disj 4 3  (by omega) (by omega) rfl).resolve_left h4
    have h8  := (disj 4 8  (by omega) (by omega) rfl).resolve_left h4
    have h9  := (disj 4 9  (by omega) (by omega) rfl).resolve_left h4
    have h10 := (disj 4 10 (by omega) (by omega) rfl).resolve_left h4
    have h11 := (disj 4 11 (by omega) (by omega) rfl).resolve_left h4
    rcases hr2 with h | h <;> omega
  have hn8 : n 8 = 0 := by
    by_contra h8
    have h1  := (disj 8 1  (by omega) (by omega) rfl).resolve_left h8
    have h2  := (disj 8 2  (by omega) (by omega) rfl).resolve_left h8
    have h3  := (disj 8 3  (by omega) (by omega) rfl).resolve_left h8
    have h4  := (disj 8 4  (by omega) (by omega) rfl).resolve_left h8
    have h5  := (disj 8 5  (by omega) (by omega) rfl).resolve_left h8
    have h6  := (disj 8 6  (by omega) (by omega) rfl).resolve_left h8
    have h7  := (disj 8 7  (by omega) (by omega) rfl).resolve_left h8
    rcases hr3 with h | h <;> omega
  -- Every remaining nonzero code has popcount ≥ 2, so the sum of the 4 row sums is ≥ 34;
  -- hence no row sum can be 0 (else the sum of all 4 row sums would be ≤ 30).
  have hle0 : n 1 + n 3 + n 5 + n 7 + n 9 + n 11 + n 13 + n 15 ≤ 10 := by
    rcases hr0 with h | h <;> omega
  have hle1 : n 2 + n 3 + n 6 + n 7 + n 10 + n 11 + n 14 + n 15 ≤ 10 := by
    rcases hr1 with h | h <;> omega
  have hle2 : n 4 + n 5 + n 6 + n 7 + n 12 + n 13 + n 14 + n 15 ≤ 10 := by
    rcases hr2 with h | h <;> omega
  have hle3 : n 8 + n 9 + n 10 + n 11 + n 12 + n 13 + n 14 + n 15 ≤ 10 := by
    rcases hr3 with h | h <;> omega
  have hr0' : n 1 + n 3 + n 5 + n 7 + n 9 + n 11 + n 13 + n 15 = 10 := by
    rcases hr0 with h | h <;> omega
  have hr1' : n 2 + n 3 + n 6 + n 7 + n 10 + n 11 + n 14 + n 15 = 10 := by
    rcases hr1 with h | h <;> omega
  have hr2' : n 4 + n 5 + n 6 + n 7 + n 12 + n 13 + n 14 + n 15 = 10 := by
    rcases hr2 with h | h <;> omega
  have hr3' : n 8 + n 9 + n 10 + n 11 + n 12 + n 13 + n 14 + n 15 = 10 := by
    rcases hr3 with h | h <;> omega
  -- The 3 complementary pairs of weight-2 codes force either a star (center deg ≥ 11 > 10)
  -- or a triangle on 3 bits (4th bit deg ≤ 17 - 11 = 6 < 10).
  have h3_12 := disj 3 12 (by omega) (by omega) rfl
  have h5_10 := disj 5 10 (by omega) (by omega) rfl
  have h6_9  := disj 6 9  (by omega) (by omega) rfl
  clear hr hr0 hr1 hr2 hr3 hle0 hle1 hle2 hle3 hd disj es e0 e1 e2 e3
  rcases h3_12 with h3 | h12 <;> rcases h5_10 with h5 | h10 <;> rcases h6_9 with h6 | h9 <;> omega

/-- General fiberwise-sum helper for counting codes matching a predicate `P`. -/
theorem fiber_sum {α : Type*} [DecidableEq α] {M : ℕ} (Q : Finset α) (c : α → ℕ)
    (P : ℕ → Prop) [DecidablePred P] (hc : ∀ q ∈ Q, c q < M) :
    ∑ A ∈ (range M).filter P, (Q.filter fun q => c q = A).card
      = (Q.filter fun q => P (c q)).card := by
  symm
  refine (Finset.card_eq_sum_card_fiberwise (s := Q.filter fun q => P (c q)) (f := c)
    (t := (range M).filter P) ?_).trans ?_
  · intro q hq
    simp only [Finset.mem_coe, mem_filter, mem_range] at hq ⊢
    exact ⟨hc q hq.1, hq.2⟩
  · apply Finset.sum_congr rfl
    intro A hA
    simp only [mem_filter] at hA
    congr 1
    ext q
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hq, _⟩, h⟩; exact ⟨hq, h⟩
    · rintro ⟨hq, h⟩; exact ⟨⟨hq, h ▸ hA.2⟩, h⟩

/-- **Lemma 1**: In any 9-block `(18, 11, 3)`-covering design, every point belongs to at
least 5 blocks. -/
theorem point_degree (B : Fin 9 → Finset (Fin 18)) (hB : ∀ j, (B j).card = 11)
    (hcov : ∀ x y z : Fin 18, x ≠ y → x ≠ z → y ≠ z → ∃ j, x ∈ B j ∧ y ∈ B j ∧ z ∈ B j)
    (p : Fin 18) : 5 ≤ (univ.filter fun j => p ∈ B j).card := by
  classical
  by_contra hlt
  push Not at hlt
  set F : Finset (Fin 9) := univ.filter fun j => p ∈ B j with hF
  have hFc : F.card ≤ 4 := by omega
  obtain ⟨ι⟩ : Nonempty (F ↪ Fin 4) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hFc)
  let g : Fin 9 → Fin 4 := fun j => if h : j ∈ F then ι ⟨j, h⟩ else 0
  have hg : ∀ j ∈ F, ∀ j' ∈ F, g j = g j' → j = j' := by
    intro j hj j' hj' h
    simp only [g, dite_eq_left, hj, hj'] at h
    exact congrArg Subtype.val (ι.injective h)
  let b : Fin 4 → Fin 18 → Prop := fun i q => ∃ j ∈ F, g j = i ∧ q ∈ B j
  let Q : Finset (Fin 18) := univ.erase p
  have hQ : Q.card = 17 := by simp [Q]
  have hmemQ : ∀ q, q ∈ Q ↔ q ≠ p := by intro q; simp [Q]
  let cb : Fin 4 → Fin 18 → Bool := fun i q => decide (b i q)
  let code : Fin 18 → ℕ := fun q =>
    (cb 0 q).toNat + 2 * (cb 1 q).toNat + 4 * (cb 2 q).toNat + 8 * (cb 3 q).toNat
  have aux : ∀ c0 c1 c2 c3 : Bool,
      (c0.toNat + 2 * c1.toNat + 4 * c2.toNat + 8 * c3.toNat < 16) ∧
      (c0.toNat + 2 * c1.toNat + 4 * c2.toNat + 8 * c3.toNat).testBit 0 = c0 ∧
      (c0.toNat + 2 * c1.toNat + 4 * c2.toNat + 8 * c3.toNat).testBit 1 = c1 ∧
      (c0.toNat + 2 * c1.toNat + 4 * c2.toNat + 8 * c3.toNat).testBit 2 = c2 ∧
      (c0.toNat + 2 * c1.toNat + 4 * c2.toNat + 8 * c3.toNat).testBit 3 = c3 := by decide
  have hcode_lt : ∀ q, code q < 16 := fun q => (aux _ _ _ _).1
  have hbit : ∀ (i : Fin 4) q, (code q).testBit i ↔ b i q := by
    intro i q
    have h := aux (cb 0 q) (cb 1 q) (cb 2 q) (cb 3 q)
    have e : ∀ i, cb i q = true ↔ b i q := fun i => by simp [cb]
    fin_cases i
    · simp only [Fin.zero_eta]; rw [h.2.1]; exact e 0
    · simp only [Fin.mk_one]; rw [h.2.2.1]; exact e 1
    · show (code q).testBit 2 ↔ _; rw [h.2.2.2.1]; exact e 2
    · show (code q).testBit 3 ↔ _; rw [h.2.2.2.2]; exact e 3
  have hshare : ∀ q ∈ Q, ∀ s ∈ Q, q ≠ s → ∃ i, b i q ∧ b i s := by
    intro q hq s hs hqs
    rw [hmemQ] at hq hs
    obtain ⟨j, hp, hq', hs'⟩ := hcov p q s hq.symm hs.symm hqs
    have hjF : j ∈ F := by simp [hF, hp]
    exact ⟨g j, ⟨j, hjF, rfl, hq'⟩, ⟨j, hjF, rfl, hs'⟩⟩
  have hc : ∀ q ∈ Q, code q < 16 := fun q _ => hcode_lt q
  apply coreN (fun A => (Q.filter fun q => code q = A).card)
  · have := Finset.card_eq_sum_card_fiberwise (s := Q) (t := range 16) (f := code)
      (by intro q _; simpa using hcode_lt q)
    simpa [hQ] using this.symm
  · intro i hi
    have key := fiber_sum Q code (fun A => A.testBit i) hc
    rw [key]
    have hfil : (Q.filter fun q => (code q).testBit i) = Q.filter fun q => b ⟨i, hi⟩ q := by
      apply Finset.filter_congr
      intro q _
      exact hbit ⟨i, hi⟩ q
    rw [hfil]
    by_cases h : ∃ j ∈ F, g j = ⟨i, hi⟩
    · right
      obtain ⟨j, hjF, hji⟩ := h
      have : (Q.filter fun q => b ⟨i, hi⟩ q) = (B j).erase p := by
        ext q
        simp only [mem_filter, hmemQ, mem_erase, b]
        constructor
        · rintro ⟨hq, j', hj'F, hj'i, hqj'⟩
          have : j' = j := hg j' hj'F j hjF (by rw [hj'i, hji])
          subst this
          exact ⟨hq, hqj'⟩
        · rintro ⟨hq, hqj⟩
          exact ⟨hq, j, hjF, hji, hqj⟩
      rw [this, Finset.card_erase_of_mem, hB]
      simpa [hF] using hjF
    · left
      push Not at h
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro q _ ⟨j, hjF, hji, _⟩
      exact h j hjF hji
  · intro A _ B' _ hAB
    by_contra hcon
    push Not at hcon
    obtain ⟨hA0, hB0⟩ := hcon
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hA0)
    obtain ⟨s, hs⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hB0)
    simp only [mem_filter] at hq hs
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
        simp at this
        omega
      obtain ⟨i, hi, _⟩ := hshare q hq.1 s' hs'Q (Ne.symm hs')
      have := (hbit i q).2 hi
      rw [hq.2, hA0'] at this
      simp at this
    · obtain ⟨i, hi1, hi2⟩ := hshare q hq.1 s hs.1 hqs
      have h1 := (hbit i q).2 hi1
      have h2 := (hbit i s).2 hi2
      rw [hq.2] at h1
      rw [hs.2] at h2
      have : (A &&& B').testBit i = true := by simp [Nat.testBit_and, h1, h2]
      rw [hAB] at this
      simp at this

/-- **Corollary**: Every 9-block `(18, 11, 3)`-covering has at least one point lying in
exactly 5 blocks. -/
theorem exists_degree_five (B : Fin 9 → Finset (Fin 18)) (hB : ∀ j, (B j).card = 11)
    (hcov : ∀ x y z : Fin 18, x ≠ y → x ≠ z → y ≠ z → ∃ j, x ∈ B j ∧ y ∈ B j ∧ z ∈ B j) :
    ∃ p : Fin 18, (univ.filter fun j => p ∈ B j).card = 5 := by
  by_contra hno
  push Not at hno
  have h6 : ∀ p : Fin 18, 6 ≤ (univ.filter fun j => p ∈ B j).card := fun p =>
    lt_of_le_of_ne (point_degree B hB hcov p) (Ne.symm (hno p))
  have hsum : ∑ p : Fin 18, (univ.filter fun j => p ∈ B j).card = 99 := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ j : Fin 9, ∑ p : Fin 18, (if p ∈ B j then 1 else 0) = 11 := by
      intro j
      rw [← Finset.card_filter]
      simpa [Finset.filter_mem_eq_inter] using hB j
    simp [this]
  have : ∑ p : Fin 18, 6 ≤ ∑ p : Fin 18, (univ.filter fun j => p ∈ B j).card :=
    Finset.sum_le_sum fun p _ => h6 p
  simp at this
  omega

/-- **Lemma 2**: In any `(18, 11, 3)`-covering design (for any number of blocks `m`),
every pair of distinct points `p ≠ q` lies together in at least 2 blocks. -/
theorem pair_cooccurrence {m : ℕ} (B : Fin m → Finset (Fin 18)) (hB : ∀ j, (B j).card = 11)
    (hcov : ∀ x y z : Fin 18, x ≠ y → x ≠ z → y ≠ z → ∃ j, x ∈ B j ∧ y ∈ B j ∧ z ∈ B j)
    (p q : Fin 18) (hpq : p ≠ q) :
    2 ≤ (univ.filter fun j => p ∈ B j ∧ q ∈ B j).card := by
  classical
  set S : Finset (Fin m) := univ.filter fun j => p ∈ B j ∧ q ∈ B j
  by_contra hlt
  push Not at hlt
  have hR : ((univ.erase p).erase q).card = 16 := by
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem]
    · simp
    · exact Finset.mem_univ p
    · exact Finset.mem_erase.2 ⟨hpq.symm, Finset.mem_univ q⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.lt_succ_iff.1 hlt) with h0 | h1
  · -- 0 common blocks: pick any third point r and cover {p, q, r}
    obtain ⟨r, hr⟩ := Finset.card_pos.1 (by omega : 0 < ((univ.erase p).erase q).card)
    simp only [mem_erase, mem_univ, and_true] at hr
    obtain ⟨j, hp, hq, _⟩ := hcov p q r hpq hr.2.symm hr.1.symm
    have hj : j ∈ S := by simp [S, hp, hq]
    have := Finset.card_pos.2 ⟨j, hj⟩
    omega
  · -- 1 common block j₀: it would have to contain all 16 remaining points plus p and q
    obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.1 h1
    have hsub : (univ.erase p).erase q ⊆ B j₀ := by
      intro r hr
      simp only [mem_erase, mem_univ, and_true] at hr
      obtain ⟨j, hp, hq, hr'⟩ := hcov p q r hpq hr.2.symm hr.1.symm
      have hjS : j ∈ S := by simp [S, hp, hq]
      rw [hj₀, Finset.mem_singleton] at hjS
      subst hjS
      exact hr'
    have hle := Finset.card_le_card hsub
    rw [hR, hB] at hle
    omega

#print axioms point_degree
#print axioms exists_degree_five
#print axioms pair_cooccurrence

end CoveringDesign
