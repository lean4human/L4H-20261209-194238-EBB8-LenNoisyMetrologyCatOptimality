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
  intro htarget
  refine NoisyMeasurementCatOptimalityRefutation.result ?_
  unfold NoisyMeasurementCatOptimalityRefutation.claim
  unfold wishpool_target_prop at htarget
  intro d hd X inst p hpos hnorm N hN
  obtain ⟨j, k, hjk, θ, hmax⟩ := @htarget d hd X inst p hpos hnorm N hN
  refine ⟨j, k, hjk, θ, ?_⟩
  intro ζ ζp hζ hζp horth
  calc
    NoisyMeasurementCatOptimalityRefutation.gamma p ζ ζp =
        LenCatOptimality.gamma p ζ ζp := lenCatGamma_eq p ζ ζp
    _ ≤ LenCatOptimality.gamma p (LenCatOptimality.catState (N := N) j k θ)
        (LenCatOptimality.catPerp j k θ) := hmax ζ ζp hζ hζp horth
    _ = NoisyMeasurementCatOptimalityRefutation.gamma p
        (NoisyMeasurementCatOptimalityRefutation.catState (N := N) j k θ)
        (NoisyMeasurementCatOptimalityRefutation.catPerp j k θ) := by
      rw [lenCatGamma_eq] <;> rfl
