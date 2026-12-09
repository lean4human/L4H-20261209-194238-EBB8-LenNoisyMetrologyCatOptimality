import Mathlib

open scoped BigOperators Matrix

/-- The product readout operator in the computational word basis. -/
noncomputable def LenCatOptimality.readout {d N : ℕ} {X : Type*}
    (p : X → Fin d → ℝ) (xs : Fin N → X) :
    Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  ∑ word : Fin N → Fin d, (∏ l, (p (xs l) (word l) : ℂ)) • Matrix.single word word 1

/-- The Fisher-information coefficient for the ordered pair of cat-state coordinates. -/
noncomputable def LenCatOptimality.gamma {d N : ℕ} {X : Type*} [Fintype X]
    (p : X → Fin d → ℝ) (ζ ζp : (Fin N → Fin d) → ℂ) : ℝ :=
  let ξ : (Fin N → Fin d) → ℂ := (Real.sqrt 2 : ℂ)⁻¹ • (ζ + ζp)
  let ξp : (Fin N → Fin d) → ℂ := (Real.sqrt 2 : ℂ)⁻¹ • (ζ - ζp)
  ∑ xs : Fin N → X,
    (1 / 4 * (star ξp ⬝ᵥ (LenCatOptimality.readout p xs *ᵥ ξ) +
        star (star ξp ⬝ᵥ (LenCatOptimality.readout p xs *ᵥ ξ))) ^ 2 /
      (star ξ ⬝ᵥ (LenCatOptimality.readout p xs *ᵥ ξ))).re

/-- The repeated computational basis vector |j⟩^{⊗N}. -/
noncomputable def LenCatOptimality.basisPower {d N : ℕ} (j : Fin d) :
    (Fin N → Fin d) → ℂ :=
  fun word => ∏ l, (Pi.single j 1 : Fin d → ℂ) (word l)

noncomputable def LenCatOptimality.catState {d N : ℕ} (j k : Fin d) (θ : ℝ) :
    (Fin N → Fin d) → ℂ :=
  (Real.cos θ : ℂ) • LenCatOptimality.basisPower j +
    (Real.sin θ : ℂ) • LenCatOptimality.basisPower k

noncomputable def LenCatOptimality.catPerp {d N : ℕ} (j k : Fin d) (θ : ℝ) :
    (Fin N → Fin d) → ℂ :=
  (-Real.sin θ : ℂ) • LenCatOptimality.basisPower j +
    (Real.cos θ : ℂ) • LenCatOptimality.basisPower k

/-- The p. 27 cat-pair conjecture for finite, strictly positive readout channels. -/
def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (X : Type) [Fintype X] (p : X → Fin d → ℝ),
    (∀ x i, 0 < p x i) → (∀ i, ∑ x, p x i = 1) → ∀ N : ℕ, 1 ≤ N →
      ∃ j k : Fin d, j ≠ k ∧ ∃ θ : ℝ, ∀ ζ ζp : (Fin N → Fin d) → ℂ,
        star ζ ⬝ᵥ ζ = 1 → star ζp ⬝ᵥ ζp = 1 → star ζp ⬝ᵥ ζ = 0 →
          LenCatOptimality.gamma p ζ ζp ≤
            LenCatOptimality.gamma p (LenCatOptimality.catState (N := N) j k θ)
              (LenCatOptimality.catPerp j k θ)
