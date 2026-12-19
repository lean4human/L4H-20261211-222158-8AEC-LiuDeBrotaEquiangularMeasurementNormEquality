import UnitaryTraceNorm
import SpectralNormCounterexample

open Matrix
open scoped Matrix.Norms.L2Operator

private theorem referenceNormalized (x : ℝ) :
    measurementCounterexampleNorm (diagonal (fun i : Fin 4 =>
      ((![1 - x, -x, -x, -x] i : ℝ) : ℂ))) = referenceShiftNorm x := by
  rw [measurementCounterexampleNorm_diagonal_four, Fin.sum_univ_four]
  simp [referenceShiftNorm]
  ring_nf

private theorem perturbedNormalized (x : ℝ) :
    measurementCounterexampleNorm (diagonal (fun i : Fin 4 =>
      ((![1 - x, 1 / 8 - x, -x, -(1 / 8) - x] i : ℝ) : ℂ))) = perturbedShiftNorm x := by
  rw [measurementCounterexampleNorm_diagonal_four, Fin.sum_univ_four]
  simp [perturbedShiftNorm]

theorem measurementCounterexampleNorm_compare_shifts (γ : ℝ) :
    measurementCounterexampleNorm (diagonal (fun i : Fin 4 => ((![1, 1 / 3, 1 / 3, 1 / 3] i - γ : ℝ) : ℂ))) =
    measurementCounterexampleNorm (diagonal (fun i : Fin 4 => ((![1, 5 / 12, 1 / 3, 1 / 4] i - γ : ℝ) : ℂ))) := by
  let x := (3 * γ - 1) / 2
  have h_ref : diagonal (fun i : Fin 4 => ((![1, 1 / 3, 1 / 3, 1 / 3] i - γ : ℝ) : ℂ)) =
    (2 / 3 : ℂ) • diagonal (fun i => ((![1 - x, -x, -x, -x] i : ℝ) : ℂ)) := by
    rw [← Matrix.diagonal_smul]
    congr 1
    funext i
    fin_cases i <;>
      simp only [Pi.smul_apply, smul_eq_mul] <;>
      push_cast <;> dsimp [x] <;> push_cast <;> ring
  have h_pet : diagonal (fun i : Fin 4 => ((![1, 5 / 12, 1 / 3, 1 / 4] i - γ : ℝ) : ℂ)) =
    (2 / 3 : ℂ) • diagonal (fun i => ((![1 - x, 1 / 8 - x, -x, -(1 / 8) - x] i : ℝ) : ℂ)) := by
    rw [← Matrix.diagonal_smul]
    congr 1
    funext i
    fin_cases i <;>
      simp only [Pi.smul_apply, smul_eq_mul] <;>
      push_cast <;> dsimp [x] <;> push_cast <;> ring
  rw [h_ref, h_pet, measurementCounterexampleNorm_smul, measurementCounterexampleNorm_smul,
    referenceNormalized, perturbedNormalized, referenceShiftNorm_eq_perturbedShiftNorm]
