/-!
# C(18,11,3) ≤ 10 : machine-checked upper bound

An explicit family of 10 blocks of size 11 on points {1..18} such that every
3-subset of {1..18} lies in at least one block.  Checked by the Lean kernel
(`decide +kernel`, no `native_decide`, no extra axioms).
-/

namespace CoveringDesign

/-- The 10 blocks (points are 1..18). -/
def blocks : List (List Nat) :=
  [ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  , [1, 2, 3, 4, 12, 13, 14, 15, 16, 17, 18]
  , [1, 3, 5, 6, 7, 8, 9, 12, 13, 14, 15]
  , [1, 4, 5, 6, 10, 11, 12, 13, 16, 17, 18]
  , [1, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18]
  , [2, 4, 5, 10, 11, 12, 13, 14, 15, 16, 17]
  , [2, 4, 5, 6, 7, 8, 9, 13, 14, 15, 18]
  , [2, 3, 6, 10, 11, 12, 14, 15, 16, 17, 18]
  , [2, 3, 4, 5, 7, 8, 9, 12, 16, 17, 18]
  , [3, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17] ]

/-- Every block has 11 distinct points, all within 1..18. -/
def wellFormed : Bool :=
  blocks.all fun B => B.length == 11 && B.Nodup && B.all fun x => 1 ≤ x && x ≤ 18

/-- Every triple a<b<c in 1..18 is contained in some block. -/
def covers : Bool :=
  (List.range 19).all fun a => (List.range 19).all fun b => (List.range 19).all fun c =>
    !(1 ≤ a && a < b && b < c && c ≤ 18) ||
      blocks.any fun B => B.contains a && B.contains b && B.contains c

theorem blocks_length : blocks.length = 10 := by decide
theorem wellFormed_true : wellFormed = true := by decide +kernel
theorem covers_true : covers = true := by decide +kernel

/-- Semantic statement of the covering property. -/
theorem covering_property :
    ∀ a b c : Nat, 1 ≤ a → a < b → b < c → c ≤ 18 →
      ∃ B ∈ blocks, a ∈ B ∧ b ∈ B ∧ c ∈ B := by
  intro a b c ha hab hbc hc
  have h := covers_true
  simp only [covers, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.contains, List.elem_eq_mem] at h
  have := h a (by omega) b (by omega) c (by omega)
  rcases this with h1 | ⟨B, hB, h2⟩
  · exfalso; simp at h1; omega
  · obtain ⟨⟨h3, h4⟩, h5⟩ := by simpa using h2
    exact ⟨B, hB, h3, h4, h5⟩

end CoveringDesign

#print axioms CoveringDesign.covering_property
