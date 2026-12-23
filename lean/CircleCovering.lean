/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CircleCovering.Raikov
public import CircleCovering.Dilation
public import CircleCovering.JuVarga
public import CircleCovering.Sharpness

/-!
# CircleCovering

Self-contained Lean 4 formalization of:
1. `CircleCovering.Raikov`: Raikov's sumset measure inequality on `AddCircle T` (1939),
   proved via Dyson's `e`-transform (1945), `L¹` translation continuity, Tonelli, and IVT.
2. `CircleCovering.Dilation`: measurability of dilate images, Lebesgue density expansion
   `volume (m • A) → volume univ`, and preimage level-set double counting on `AddCircle T`.
3. `CircleCovering.JuVarga`: Varga's Dec 22, 2026 short measurable proof of Ju's circle covering
   theorem (`hexagon:2612.05757v1` / `arXiv:2612.13971`), generalized to asymmetric pairs `(A, B)`,
   arbitrary period `T > 0`, arbitrary signs `ε₁, ε₂ ∈ {1, -1}`, and arbitrary integer dilate
   `k : ℤ` with `2 ≤ k.natAbs`.
4. `CircleCovering.Sharpness`: sharpness of the `T / 4` threshold via `openQuarterArc T`,
   plus the matching discrete Kravitz-set lower bound in `ZMod p`.
-/
