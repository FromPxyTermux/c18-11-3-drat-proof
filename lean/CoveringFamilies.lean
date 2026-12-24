import CoveringFamilies.LinkClassification
import CoveringFamilies.FamilyT4
import CoveringFamilies.FamilyT5
import CoveringFamilies.FamilyT6
import CoveringFamilies.Sharpness

/-!
# Sharp Infinite Families of Covering-Design Lower Bounds

Pure Lean 4 (v4.36.0) kernel-verified library proving:

1. `CoveringFamilies.LinkClassification`: unified classification of all
   `((2r - 6)m, (2r - 8)m, r - 3, r)`-coverings with minimum degree `≥ r - 2` (`r ≥ 6, m ≥ 1`).
2. `CoveringFamilies.FamilyT4`: `∀ m ≥ 3, C(6m + 1, 4m + 1, 4) ≥ 11` (beats Schönheim `9` by `+2`),
   closing `ljcr-c-31-21-4` (`C(31, 21, 4) ≥ 11`) and `C(25, 17, 4) ≥ 11` with zero SAT/DRAT dependency.
3. `CoveringFamilies.FamilyT5`: `∀ m ≥ 2, C(8m + 1, 6m + 1, 5) ≥ 11` (beats Schönheim `10` by `+1`),
   generalizing `ljcr-c-33-25-5` (`C(33, 25, 5) ≥ 11`).
4. `CoveringFamilies.FamilyT6`: `∀ m ≥ 2, C(10m + 1, 8m + 1, 6) ≥ 11` (beats Schönheim `10` by `+1`),
   including `C(21, 17, 6) ≥ 11`, `C(31, 25, 6) ≥ 11`, and `C(41, 33, 6) ≥ 11`.
5. `CoveringFamilies.Sharpness`: exact threshold witnesses `C(13, 9, 4) ≤ 10`,
   `C(9, 7, 5) ≤ 9 ≤ 10`, and `C(11, 9, 6) ≤ 10`.
-/
