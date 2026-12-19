import Target
import DiagonalShiftComparison
import DisphenoidPOVM

open Matrix LiuDeBrota
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

private theorem shifted_hadamard_conjugate (D : Gram) (γ : ℝ) :
    hadamard * D * hadamardᴴ - (γ : ℂ) • (1 : Gram) =
      hadamard * (D - (γ : ℂ) • (1 : Gram)) * hadamardᴴ := by
  simp only [mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc,
    hadamard_isUnitary.2]

private theorem shifted_real_diagonal (x : Fin 4 → ℝ) (γ : ℝ) :
    diagonal (fun i => (x i : ℂ)) - (γ : ℂ) • (1 : Gram) =
      diagonal (fun i => ((x i - γ : ℝ) : ℂ)) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [Matrix.sub_apply, Matrix.smul_apply]
  · simp [Matrix.sub_apply, Matrix.smul_apply, hij]

private theorem the_shifted_grams_agree (γ : ℝ) :
    measurementCounterexampleNorm (gram referencePOVM - (γ : ℂ) • (1 : Gram)) =
      measurementCounterexampleNorm (gram perturbedPOVM - (γ : ℂ) • (1 : Gram)) := by
  let U : unitaryGroup (Fin 4) ℂ := ⟨hadamard, mem_unitaryGroup_iff'.mpr hadamard_isUnitary.1⟩
  let V : unitaryGroup (Fin 4) ℂ :=
    ⟨hadamardᴴ, mem_unitaryGroup_iff.mpr (by simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] using hadamard_isUnitary.1)⟩
  rw [gram_reference, gram_perturbed, shifted_hadamard_conjugate, shifted_hadamard_conjugate,
    shifted_real_diagonal, shifted_real_diagonal]
  change measurementCounterexampleNorm ((U : Gram) * _ * (V : Gram)) =
    measurementCounterexampleNorm ((U : Gram) * _ * (V : Gram))
  rw [measurementCounterexampleNorm_mul_both, measurementCounterexampleNorm_mul_both]
  exact measurementCounterexampleNorm_compare_shifts γ

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have f := h 2 4 (by decide) (by decide) (by decide)
  dsimp only at f
  obtain ⟨G, hG, eqgram⟩ :=
    f referencePOVM perturbedPOVM measurementCounterexampleNorm
      ⟨reference_isPOVM, reference_rank_trace, reference_overlap⟩ perturbed_isPOVM
      ⟨measurementCounterexampleNorm_nonneg, measurementCounterexampleNorm_eq_zero_iff,
        measurementCounterexampleNorm_smul, measurementCounterexampleNorm_add_le,
        fun U V A hu hv => measurementCounterexampleNorm_mul_both A
          ⟨U, mem_unitaryGroup_iff'.mpr hu.1⟩ ⟨V, mem_unitaryGroup_iff'.mpr hv.1⟩⟩
      the_shifted_grams_agree
  exact neq_gram_of_equiangular G (fun i => (hG.1.1 i).1)
    hG.2.1 hG.2.2 eqgram
