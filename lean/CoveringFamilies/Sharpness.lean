import CoveringCommon
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Sharpness Witnesses for All Three Infinite Covering-Design Families

Explicit kernel-verified covering designs demonstrating that every threshold `m₀` in our three
infinite families is **exact**:
* `C13_9_4_covering_10`: `C(13, 9, 4) ≤ 10` (sharpness of `m ≥ 3` in Family I: `C(6m+1, 4m+1, 4) ≥ 11`).
* `C9_7_5_covering_9` / `C9_7_5_covering_10`: `C(9, 7, 5) ≤ 9 ≤ 10` (sharpness of `m ≥ 2` in Family II: `C(8m+1, 6m+1, 5) ≥ 11`).
* `C11_9_6_covering_10`: `C(11, 9, 6) ≤ 10` (sharpness of `m ≥ 2` in Family III: `C(10m+1, 8m+1, 6) ≥ 11`).

Zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, strictly standard Lean axioms.
-/

namespace CoveringDesign.Families

open Finset CoveringDesign

/-! ## 1. Sharpness of Family II: `C(9, 7, 5) ≤ 9` (`K₃ ⊔ K₃ ⊔ K₃` complement) -/

/-- The 9 complement-edge blocks of `K₃ ⊔ K₃ ⊔ K₃` on `Fin 9`. -/
def miss9 : Fin 9 → Finset (Fin 9) :=
  ![{0, 1}, {0, 2}, {1, 2}, {3, 4}, {3, 5}, {4, 5}, {6, 7}, {6, 8}, {7, 8}]

def blocks9 : Fin 9 → Finset (Fin 9) := fun j => univ \ miss9 j

private lemma hit_pair_miss9 : ∀ (a b : Fin 9), a ≠ b → a.val / 3 = b.val / 3 →
    ∃ j : Fin 9, miss9 j ⊆ {a, b} := by
  decide

private lemma part9_cover (x : Fin 9) :
    x ∈ ({0, 1, 2} : Finset (Fin 9)) ∨
    x ∈ ({3, 4, 5} : Finset (Fin 9)) ∨
    x ∈ ({6, 7, 8} : Finset (Fin 9)) := by
  decide +revert

private lemma part9_div (x : Fin 9) (c : Fin 3) :
    (c = 0 → x ∈ ({0, 1, 2} : Finset (Fin 9)) → x.val / 3 = 0) ∧
    (c = 1 → x ∈ ({3, 4, 5} : Finset (Fin 9)) → x.val / 3 = 1) ∧
    (c = 2 → x ∈ ({6, 7, 8} : Finset (Fin 9)) → x.val / 3 = 2) := by
  revert x c; decide

/-- **Sharpness for Family II (`m = 1`)**: `C(9, 7, 5) ≤ 9`. -/
theorem C9_7_5_covering_9 : IsCovering (univ : Finset (Fin 9)) 7 5 univ blocks9 := by
  refine ⟨fun j _ => ⟨Finset.subset_univ _, ?_⟩, fun S _ hSc => ?_⟩
  · fin_cases j <;> decide
  · let C : Finset (Fin 9) := univ \ S
    have hCc : C.card = 4 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hSc]
    let p0 : Finset (Fin 9) := {0, 1, 2}
    let p1 : Finset (Fin 9) := {3, 4, 5}
    let p2 : Finset (Fin 9) := {6, 7, 8}
    have hd01 : Disjoint (C ∩ p0) (C ∩ p1) :=
      (show Disjoint p0 p1 by decide).mono Finset.inter_subset_right Finset.inter_subset_right
    have hd012 : Disjoint ((C ∩ p0) ∪ (C ∩ p1)) (C ∩ p2) :=
      Finset.disjoint_union_left.2
        ⟨(show Disjoint p0 p2 by decide).mono Finset.inter_subset_right Finset.inter_subset_right,
         (show Disjoint p1 p2 by decide).mono Finset.inter_subset_right Finset.inter_subset_right⟩
    have hU : (C ∩ p0) ∪ (C ∩ p1) ∪ (C ∩ p2) = C := by
      ext x; constructor
      · intro hx
        rcases Finset.mem_union.1 hx with h01 | h2
        · rcases Finset.mem_union.1 h01 with h0 | h1
          · exact (Finset.mem_inter.1 h0).1
          · exact (Finset.mem_inter.1 h1).1
        · exact (Finset.mem_inter.1 h2).1
      · intro hx
        rcases part9_cover x with h | h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hx, h⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hx, h⟩))
        · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hx, h⟩)
    have hpart : (C ∩ p0).card + (C ∩ p1).card + (C ∩ p2).card = 4 := by
      rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd012, hU, hCc]
    have hfinish : ∀ {a b : Fin 9}, a ≠ b → a.val / 3 = b.val / 3 → a ∈ C → b ∈ C →
        ∃ j ∈ (univ : Finset (Fin 9)), S ⊆ blocks9 j := by
      intro a b hab hdiv haC hbC
      obtain ⟨j, hj⟩ := hit_pair_miss9 a b hab hdiv
      refine ⟨j, mem_univ _, fun x hx => Finset.mem_sdiff.2 ⟨mem_univ x, fun hxm => ?_⟩⟩
      have hsub := hj hxm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hsub
      rcases hsub with rfl | rfl
      · exact (Finset.mem_sdiff.1 haC).2 hx
      · exact (Finset.mem_sdiff.1 hbC).2 hx
    by_cases h0 : 2 ≤ (C ∩ p0).card
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < (C ∩ p0).card)
      exact hfinish hab
        (by rw [(part9_div a 0).1 rfl (Finset.mem_inter.1 ha).2, (part9_div b 0).1 rfl (Finset.mem_inter.1 hb).2])
        (Finset.mem_inter.1 ha).1 (Finset.mem_inter.1 hb).1
    · by_cases h1 : 2 ≤ (C ∩ p1).card
      · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < (C ∩ p1).card)
        exact hfinish hab
          (by rw [(part9_div a 1).2.1 rfl (Finset.mem_inter.1 ha).2, (part9_div b 1).2.1 rfl (Finset.mem_inter.1 hb).2])
          (Finset.mem_inter.1 ha).1 (Finset.mem_inter.1 hb).1
      · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < (C ∩ p2).card)
        exact hfinish hab
          (by rw [(part9_div a 2).2.2 rfl (Finset.mem_inter.1 ha).2, (part9_div b 2).2.2 rfl (Finset.mem_inter.1 hb).2])
          (Finset.mem_inter.1 ha).1 (Finset.mem_inter.1 hb).1

/-- Padded 10-block witness for `C(9, 7, 5) ≤ 10`. -/
theorem C9_7_5_covering_10 :
    ∃ B : Fin 10 → Finset (Fin 9), IsCovering (univ : Finset (Fin 9)) 7 5 univ B :=
  pad_covering C9_7_5_covering_9 (by decide) (by decide) (by decide)

/-! ## 2. Sharpness of Family III: `C(11, 9, 6) ≤ 10` (`K₃ ⊔ K₃ ⊔ K₃ ⊔ K₂` complement) -/

/-- The 10 complement-edge blocks of `K₃ ⊔ K₃ ⊔ K₃ ⊔ K₂` on `Fin 11`. -/
def miss11 : Fin 10 → Finset (Fin 11) :=
  ![{0, 1}, {0, 2}, {1, 2}, {3, 4}, {3, 5}, {4, 5}, {6, 7}, {6, 8}, {7, 8}, {9, 10}]

def blocks11 : Fin 10 → Finset (Fin 11) := fun j => univ \ miss11 j

private lemma hit_pair_miss11 : ∀ (a b : Fin 11), a ≠ b → a.val / 3 = b.val / 3 →
    ∃ j : Fin 10, miss11 j ⊆ {a, b} := by
  decide

private lemma part11_cover (x : Fin 11) :
    x ∈ ({0, 1, 2} : Finset (Fin 11)) ∨
    x ∈ ({3, 4, 5} : Finset (Fin 11)) ∨
    x ∈ ({6, 7, 8} : Finset (Fin 11)) ∨
    x ∈ ({9, 10} : Finset (Fin 11)) := by
  decide +revert

private lemma part11_div (x : Fin 11) (c : Fin 4) :
    (c = 0 → x ∈ ({0, 1, 2} : Finset (Fin 11)) → x.val / 3 = 0) ∧
    (c = 1 → x ∈ ({3, 4, 5} : Finset (Fin 11)) → x.val / 3 = 1) ∧
    (c = 2 → x ∈ ({6, 7, 8} : Finset (Fin 11)) → x.val / 3 = 2) ∧
    (c = 3 → x ∈ ({9, 10} : Finset (Fin 11)) → x.val / 3 = 3) := by
  revert x c; decide

/-- **Sharpness for Family III (`m = 1`)**: `C(11, 9, 6) ≤ 10`. -/
theorem C11_9_6_covering_10 : IsCovering (univ : Finset (Fin 11)) 9 6 univ blocks11 := by
  refine ⟨fun j _ => ⟨Finset.subset_univ _, ?_⟩, fun S _ hSc => ?_⟩
  · fin_cases j <;> decide
  · let C : Finset (Fin 11) := univ \ S
    have hCc : C.card = 5 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hSc]
    let p0 : Finset (Fin 11) := {0, 1, 2}
    let p1 : Finset (Fin 11) := {3, 4, 5}
    let p2 : Finset (Fin 11) := {6, 7, 8}
    let p3 : Finset (Fin 11) := {9, 10}
    have hd01 : Disjoint (C ∩ p0) (C ∩ p1) :=
      (show Disjoint p0 p1 by decide).mono Finset.inter_subset_right Finset.inter_subset_right
    have hd012 : Disjoint ((C ∩ p0) ∪ (C ∩ p1)) (C ∩ p2) :=
      Finset.disjoint_union_left.2
        ⟨(show Disjoint p0 p2 by decide).mono Finset.inter_subset_right Finset.inter_subset_right,
         (show Disjoint p1 p2 by decide).mono Finset.inter_subset_right Finset.inter_subset_right⟩
    have hd0123 : Disjoint ((C ∩ p0) ∪ (C ∩ p1) ∪ (C ∩ p2)) (C ∩ p3) :=
      Finset.disjoint_union_left.2
        ⟨Finset.disjoint_union_left.2
          ⟨(show Disjoint p0 p3 by decide).mono Finset.inter_subset_right Finset.inter_subset_right,
           (show Disjoint p1 p3 by decide).mono Finset.inter_subset_right Finset.inter_subset_right⟩,
         (show Disjoint p2 p3 by decide).mono Finset.inter_subset_right Finset.inter_subset_right⟩
    have hU : (C ∩ p0) ∪ (C ∩ p1) ∪ (C ∩ p2) ∪ (C ∩ p3) = C := by
      ext x; constructor
      · intro hx
        rcases Finset.mem_union.1 hx with h012 | h3
        · rcases Finset.mem_union.1 h012 with h01 | h2
          · rcases Finset.mem_union.1 h01 with h0 | h1
            · exact (Finset.mem_inter.1 h0).1
            · exact (Finset.mem_inter.1 h1).1
          · exact (Finset.mem_inter.1 h2).1
        · exact (Finset.mem_inter.1 h3).1
      · intro hx
        rcases part11_cover x with h | h | h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hx, h⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hx, h⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hx, h⟩))
        · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hx, h⟩)
    have hpart : (C ∩ p0).card + (C ∩ p1).card + (C ∩ p2).card + (C ∩ p3).card = 5 := by
      rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd012,
          ← Finset.card_union_of_disjoint hd0123, hU, hCc]
    have hfinish : ∀ {a b : Fin 11}, a ≠ b → a.val / 3 = b.val / 3 → a ∈ C → b ∈ C →
        ∃ j ∈ (univ : Finset (Fin 10)), S ⊆ blocks11 j := by
      intro a b hab hdiv haC hbC
      obtain ⟨j, hj⟩ := hit_pair_miss11 a b hab hdiv
      refine ⟨j, mem_univ _, fun x hx => Finset.mem_sdiff.2 ⟨mem_univ x, fun hxm => ?_⟩⟩
      have hsub := hj hxm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hsub
      rcases hsub with rfl | rfl
      · exact (Finset.mem_sdiff.1 haC).2 hx
      · exact (Finset.mem_sdiff.1 hbC).2 hx
    by_cases h0 : 2 ≤ (C ∩ p0).card
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < (C ∩ p0).card)
      exact hfinish hab
        (by rw [(part11_div a 0).1 rfl (Finset.mem_inter.1 ha).2, (part11_div b 0).1 rfl (Finset.mem_inter.1 hb).2])
        (Finset.mem_inter.1 ha).1 (Finset.mem_inter.1 hb).1
    · by_cases h1 : 2 ≤ (C ∩ p1).card
      · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < (C ∩ p1).card)
        exact hfinish hab
          (by rw [(part11_div a 1).2.1 rfl (Finset.mem_inter.1 ha).2, (part11_div b 1).2.1 rfl (Finset.mem_inter.1 hb).2])
          (Finset.mem_inter.1 ha).1 (Finset.mem_inter.1 hb).1
      · by_cases h2 : 2 ≤ (C ∩ p2).card
        · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < (C ∩ p2).card)
          exact hfinish hab
            (by rw [(part11_div a 2).2.2.1 rfl (Finset.mem_inter.1 ha).2, (part11_div b 2).2.2.1 rfl (Finset.mem_inter.1 hb).2])
            (Finset.mem_inter.1 ha).1 (Finset.mem_inter.1 hb).1
        · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < (C ∩ p3).card)
          exact hfinish hab
            (by rw [(part11_div a 3).2.2.2 rfl (Finset.mem_inter.1 ha).2, (part11_div b 3).2.2.2 rfl (Finset.mem_inter.1 hb).2])
            (Finset.mem_inter.1 ha).1 (Finset.mem_inter.1 hb).1

/-! ## 3. Sharpness of Family I: `C(13, 9, 4) ≤ 10` -/

/-- Missing 4-sets of the 10-block `(13, 9, 4)`-covering (anchor `12`, unique `K₃ ⊔ K₃ × 2` link). -/
def miss13 : Fin 10 → Finset (Fin 13) :=
  ![{0, 1, 2, 3}, {0, 1, 4, 5}, {2, 3, 4, 5},
    {6, 7, 8, 9}, {6, 7, 10, 11}, {8, 9, 10, 11},
    {12, 0, 2, 4}, {12, 0, 3, 5}, {12, 1, 2, 5}, {12, 1, 3, 4}]

def blocks13 : Fin 10 → Finset (Fin 13) := fun j => univ \ miss13 j

private lemma link13_sub_T : ∀ (j : Fin 3), miss13 ⟨j.val, by omega⟩ ⊆ {0, 1, 2, 3, 4, 5} := by
  decide

private lemma link13_sub_U : ∀ (j : Fin 3), miss13 ⟨j.val + 3, by omega⟩ ⊆ {6, 7, 8, 9, 10, 11} := by
  decide

private lemma link13_no_common_T : ∀ x : Fin 13,
    ¬ (x ∈ miss13 0 ∧ x ∈ miss13 1 ∧ x ∈ miss13 2) := by
  decide

private lemma link13_no_common_U : ∀ x : Fin 13,
    ¬ (x ∈ miss13 3 ∧ x ∈ miss13 4 ∧ x ∈ miss13 5) := by
  decide

private lemma same_cls_miss_T : ∀ (x y : Fin 13),
    x ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 13)) →
    y ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 13)) →
    x.val / 2 = y.val / 2 →
    ∃ j : Fin 3, x ∉ miss13 ⟨j.val, by omega⟩ ∧ y ∉ miss13 ⟨j.val, by omega⟩ := by
  decide

private lemma free_miss13_pair : ∀ (x y : Fin 6), x.val / 2 ≠ y.val / 2 →
    ∃ f : Fin 4,
      (⟨x.val, by omega⟩ : Fin 13) ∉ miss13 ⟨f.val + 6, by omega⟩ ∧
      (⟨y.val, by omega⟩ : Fin 13) ∉ miss13 ⟨f.val + 6, by omega⟩ := by
  decide

private lemma free_miss13_disj_U : ∀ (f : Fin 4) (z : Fin 13),
    z ∈ ({6, 7, 8, 9, 10, 11} : Finset (Fin 13)) →
    z ∉ miss13 ⟨f.val + 6, by omega⟩ := by
  decide

private lemma mem_T13_lt6 : ∀ z : Fin 13,
    z ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 13)) → z.val < 6 := by
  decide

/-- **Sharpness for Family I (`m = 2`)**: `C(13, 9, 4) ≤ 10`. -/
theorem C13_9_4_covering_10 : IsCovering (univ : Finset (Fin 13)) 9 4 univ blocks13 := by
  refine ⟨fun j _ => ⟨Finset.subset_univ _, ?_⟩, fun S _ hSc => ?_⟩
  · fin_cases j <;> decide
  · by_cases hL : ∃ j : Fin 6, Disjoint S (miss13 ⟨j.val, by omega⟩)
    · obtain ⟨j, hdj⟩ := hL
      refine ⟨⟨j.val, by omega⟩, mem_univ _, fun x hx => Finset.mem_sdiff.2 ⟨mem_univ x, ?_⟩⟩
      exact Finset.disjoint_left.1 hdj hx
    · push Not at hL
      let T_all : Finset (Fin 13) := {0, 1, 2, 3, 4, 5}
      let U_all : Finset (Fin 13) := {6, 7, 8, 9, 10, 11}
      have hhit : ∀ j : Fin 6, (S ∩ miss13 ⟨j.val, by omega⟩).Nonempty := fun j =>
        Finset.not_disjoint_iff_nonempty_inter.1 (hL j)
      have hT_ge2 : 2 ≤ (S ∩ T_all).card := by
        by_contra hlt
        obtain ⟨a, ha⟩ := hhit 0
        have haT : a ∈ T_all := link13_sub_T 0 (Finset.mem_inter.1 ha).2
        have hpos : 0 < (S ∩ T_all).card := Finset.card_pos.2 ⟨a, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 ha).1, haT⟩⟩
        obtain ⟨x, hxEq⟩ := Finset.card_eq_one.1 (by omega : (S ∩ T_all).card = 1)
        have hmem : ∀ z, z ∈ S → z ∈ T_all → z = x := fun z hzS hzT => by
          have : z ∈ S ∩ T_all := Finset.mem_inter.2 ⟨hzS, hzT⟩
          rwa [hxEq, Finset.mem_singleton] at this
        obtain ⟨b, hb⟩ := hhit 1
        obtain ⟨c, hc⟩ := hhit 2
        have ha_eq : a = x := hmem a (Finset.mem_inter.1 ha).1 haT
        have hb_eq : b = x := hmem b (Finset.mem_inter.1 hb).1 (link13_sub_T 1 (Finset.mem_inter.1 hb).2)
        have hc_eq : c = x := hmem c (Finset.mem_inter.1 hc).1 (link13_sub_T 2 (Finset.mem_inter.1 hc).2)
        exact link13_no_common_T x ⟨ha_eq ▸ (Finset.mem_inter.1 ha).2,
          hb_eq ▸ (Finset.mem_inter.1 hb).2, hc_eq ▸ (Finset.mem_inter.1 hc).2⟩
      have hU_ge2 : 2 ≤ (S ∩ U_all).card := by
        by_contra hlt
        obtain ⟨a, ha⟩ := hhit 3
        have haU : a ∈ U_all := link13_sub_U 0 (Finset.mem_inter.1 ha).2
        have hpos : 0 < (S ∩ U_all).card := Finset.card_pos.2 ⟨a, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 ha).1, haU⟩⟩
        obtain ⟨x, hxEq⟩ := Finset.card_eq_one.1 (by omega : (S ∩ U_all).card = 1)
        have hmem : ∀ z, z ∈ S → z ∈ U_all → z = x := fun z hzS hzU => by
          have : z ∈ S ∩ U_all := Finset.mem_inter.2 ⟨hzS, hzU⟩
          rwa [hxEq, Finset.mem_singleton] at this
        obtain ⟨b, hb⟩ := hhit 4
        obtain ⟨c, hc⟩ := hhit 5
        have ha_eq : a = x := hmem a (Finset.mem_inter.1 ha).1 haU
        have hb_eq : b = x := hmem b (Finset.mem_inter.1 hb).1 (link13_sub_U 1 (Finset.mem_inter.1 hb).2)
        have hc_eq : c = x := hmem c (Finset.mem_inter.1 hc).1 (link13_sub_U 2 (Finset.mem_inter.1 hc).2)
        exact link13_no_common_U x ⟨ha_eq ▸ (Finset.mem_inter.1 ha).2,
          hb_eq ▸ (Finset.mem_inter.1 hb).2, hc_eq ▸ (Finset.mem_inter.1 hc).2⟩
      have hTU_d : Disjoint (S ∩ T_all) (S ∩ U_all) :=
        (show Disjoint T_all U_all by decide).mono Finset.inter_subset_right Finset.inter_subset_right
      have hTU_sub : (S ∩ T_all) ∪ (S ∩ U_all) ⊆ S :=
        Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
      have hTU_card_le : (S ∩ T_all).card + (S ∩ U_all).card ≤ 4 := by
        rw [← Finset.card_union_of_disjoint hTU_d]
        exact (Finset.card_le_card hTU_sub).trans (by omega)
      have hS_eq : S = (S ∩ T_all) ∪ (S ∩ U_all) :=
        (Finset.eq_of_subset_of_card_le hTU_sub (by rw [Finset.card_union_of_disjoint hTU_d]; omega)).symm
      have hST_c : (S ∩ T_all).card = 2 := by omega
      obtain ⟨x, y, _, hST_eq⟩ := Finset.card_eq_two.1 hST_c
      have hxT : x ∈ T_all := (Finset.mem_inter.1 (by rw [hST_eq]; simp)).2
      have hyT : y ∈ T_all := (Finset.mem_inter.1 (by rw [hST_eq]; simp)).2
      have hdiff_cls : x.val / 2 ≠ y.val / 2 := by
        intro hcls
        obtain ⟨j, hxj, hyj⟩ := same_cls_miss_T x y hxT hyT hcls
        obtain ⟨z, hz⟩ := hhit ⟨j.val, by omega⟩
        have hz_pair : z ∈ ({x, y} : Finset (Fin 13)) := by
          rw [← hST_eq]
          exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hz).1, link13_sub_T j (Finset.mem_inter.1 hz).2⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz_pair
        rcases hz_pair with rfl | rfl
        · exact hxj (Finset.mem_inter.1 hz).2
        · exact hyj (Finset.mem_inter.1 hz).2
      obtain ⟨f, hxf, hyf⟩ := free_miss13_pair ⟨x.val, mem_T13_lt6 x hxT⟩ ⟨y.val, mem_T13_lt6 y hyT⟩ hdiff_cls
      refine ⟨⟨f.val + 6, by omega⟩, mem_univ _, fun z hz => ?_⟩
      refine Finset.mem_sdiff.2 ⟨mem_univ z, fun hzm => ?_⟩
      rw [hS_eq] at hz
      rcases Finset.mem_union.1 hz with hzT | hzU
      · rw [hST_eq] at hzT
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzT
        rcases hzT with rfl | rfl
        · exact hxf (by simpa using hzm)
        · exact hyf (by simpa using hzm)
      · exact free_miss13_disj_U f z (Finset.mem_inter.1 hzU).2 hzm

end CoveringDesign.Families
