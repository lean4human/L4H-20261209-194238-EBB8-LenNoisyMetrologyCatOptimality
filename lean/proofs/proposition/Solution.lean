-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Quantum.Measurement.NoisyMeasurementCatOptimalityRefutation

open scoped BigOperators Matrix
open D5.S3.ObserverMemory.PrimePowerTensorTower
open D5.S3.Quantum.Measurement

private theorem lenCatReadout_eq {d N : ℕ} {X : Type*}
    (p : X → Fin d → ℝ) (xs : Fin N → X) :
    NoisyMeasurementCatOptimalityRefutation.multiProbeOp p xs =
      LenCatOptimality.readout p xs := by
  simp only [NoisyMeasurementCatOptimalityRefutation.multiProbeOp,
    NoisyMeasurementCatOptimalityRefutation.probeOp, LenCatOptimality.readout]
  rw [MultilinearMap.map_sum (PiTensorProduct.tprod ℂ)
    (fun l i => (p (xs l) i : ℂ) • Matrix.single i i (1 : ℂ)), map_sum]
  refine Finset.sum_congr rfl fun word _ => ?_
  rw [MultilinearMap.map_smul_univ, map_smul, pi_kronecker_linear_equiv_tprod_single]

private theorem lenCatGamma_eq {d N : ℕ} {X : Type*} [Fintype X]
    (p : X → Fin d → ℝ) (ζ ζp : (Fin N → Fin d) → ℂ) :
    NoisyMeasurementCatOptimalityRefutation.gamma p ζ ζp =
      LenCatOptimality.gamma p ζ ζp := by
  simp only [NoisyMeasurementCatOptimalityRefutation.gamma, LenCatOptimality.gamma,
    lenCatReadout_eq]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  simpa only [wishpool_target_prop, NoisyMeasurementCatOptimalityRefutation.claim,
    lenCatGamma_eq, LenCatOptimality.catState, LenCatOptimality.catPerp,
    LenCatOptimality.basisPower, NoisyMeasurementCatOptimalityRefutation.catState,
    NoisyMeasurementCatOptimalityRefutation.catPerp,
    NoisyMeasurementCatOptimalityRefutation.basisPower]
    using NoisyMeasurementCatOptimalityRefutation.result
