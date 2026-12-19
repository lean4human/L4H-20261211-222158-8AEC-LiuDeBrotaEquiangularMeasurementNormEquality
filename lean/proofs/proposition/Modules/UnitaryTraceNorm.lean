import Mathlib

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The supremum of the absolute trace over multiplication by a unitary matrix. -/
noncomputable def unitaryTraceSize (A : Matrix ι ι ℂ) : ℝ :=
  ⨆ U : unitaryGroup ι ℂ, ‖(A * (U : Matrix ι ι ℂ)).trace‖

private theorem unitary_trace_bdd (A : Matrix ι ι ℂ) :
    BddAbove (Set.range fun U : unitaryGroup ι ℂ => ‖(A * (U : Matrix ι ι ℂ)).trace‖) := by
  refine ⟨∑ i, ∑ j, ‖A i j‖, ?_⟩
  rintro _ ⟨U, rfl⟩
  change ‖∑ i, ∑ j, A i j * (U : Matrix ι ι ℂ) j i‖ ≤ ∑ i, ∑ j, ‖A i j‖
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (entry_norm_bound_of_unitary U.property j i)

theorem norm_trace_mul_le_unitaryTraceSize (A : Matrix ι ι ℂ) (U : unitaryGroup ι ℂ) :
    ‖(A * (U : Matrix ι ι ℂ)).trace‖ ≤ unitaryTraceSize A :=
  le_ciSup (unitary_trace_bdd A) U

theorem unitaryTraceSize_nonneg (A : Matrix ι ι ℂ) : 0 ≤ unitaryTraceSize A :=
  (norm_nonneg _).trans (norm_trace_mul_le_unitaryTraceSize A 1)

@[simp] theorem unitaryTraceSize_zero : unitaryTraceSize (0 : Matrix ι ι ℂ) = 0 := by
  simp [unitaryTraceSize]

theorem unitaryTraceSize_add_le (A B : Matrix ι ι ℂ) :
    unitaryTraceSize (A + B) ≤ unitaryTraceSize A + unitaryTraceSize B := by
  apply ciSup_le
  intro U
  rw [add_mul, trace_add]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_trace_mul_le_unitaryTraceSize A U) (norm_trace_mul_le_unitaryTraceSize B U))

theorem unitaryTraceSize_smul (z : ℂ) (A : Matrix ι ι ℂ) :
    unitaryTraceSize (z • A) = ‖z‖ * unitaryTraceSize A := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  apply le_antisymm
  · apply ciSup_le
    intro U
    rw [smul_mul_assoc, trace_smul, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_trace_mul_le_unitaryTraceSize A U) hpos.le
  · rw [mul_comm, ← le_div_iff₀ hpos]
    apply ciSup_le
    intro U
    rw [le_div_iff₀ hpos, mul_comm]
    simpa only [smul_mul_assoc, trace_smul, smul_eq_mul, norm_mul] using
      norm_trace_mul_le_unitaryTraceSize (z • A) U

private theorem unitaryTraceSize_mul_both_le
    (A : Matrix ι ι ℂ) (U V : unitaryGroup ι ℂ) :
    unitaryTraceSize ((U : Matrix ι ι ℂ) * A * (V : Matrix ι ι ℂ)) ≤ unitaryTraceSize A := by
  apply ciSup_le
  intro W
  have e :
      (((U : Matrix ι ι ℂ) * A * (V : Matrix ι ι ℂ)) * (W : Matrix ι ι ℂ)).trace =
        (A * ((V * W * U : unitaryGroup ι ℂ) : Matrix ι ι ℂ)).trace := by
    rw [mul_assoc (U : Matrix ι ι ℂ) A (V : Matrix ι ι ℂ), mul_assoc (U : Matrix ι ι ℂ),
      trace_mul_comm]
    change (A * (V : Matrix ι ι ℂ) * (W : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)).trace =
      (A * ((V : Matrix ι ι ℂ) * (W : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ))).trace
    simp only [mul_assoc]
  rw [e]
  exact norm_trace_mul_le_unitaryTraceSize A (V * W * U)

theorem unitaryTraceSize_mul_both
    (A : Matrix ι ι ℂ) (U V : unitaryGroup ι ℂ) :
    unitaryTraceSize ((U : Matrix ι ι ℂ) * A * (V : Matrix ι ι ℂ)) = unitaryTraceSize A := by
  apply le_antisymm (unitaryTraceSize_mul_both_le A U V)
  have h := unitaryTraceSize_mul_both_le ((U : Matrix ι ι ℂ) * A * (V : Matrix ι ι ℂ)) U⁻¹ V⁻¹
  have hu : ((U⁻¹ : unitaryGroup ι ℂ) : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 := by
    exact congrArg (fun W : unitaryGroup ι ℂ => (W : Matrix ι ι ℂ)) (inv_mul_cancel U)
  have hv : (V : Matrix ι ι ℂ) * ((V⁻¹ : unitaryGroup ι ℂ) : Matrix ι ι ℂ) = 1 := by
    exact congrArg (fun W : unitaryGroup ι ℂ => (W : Matrix ι ι ℂ)) (mul_inv_cancel V)
  have he : ((U⁻¹ : unitaryGroup ι ℂ) : Matrix ι ι ℂ) *
      ((U : Matrix ι ι ℂ) * A * (V : Matrix ι ι ℂ)) *
      ((V⁻¹ : unitaryGroup ι ℂ) : Matrix ι ι ℂ) = A := by
    calc
      _ = ((U⁻¹ : unitaryGroup ι ℂ) : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) * A *
          ((V : Matrix ι ι ℂ) * ((V⁻¹ : unitaryGroup ι ℂ) : Matrix ι ι ℂ)) := by noncomm_ring
      _ = A := by rw [hu, hv, one_mul, mul_one]
  rwa [he] at h

/-- The particular unitarily invariant norm used in the four-outcome counterexample. -/
noncomputable def measurementCounterexampleNorm (A : Matrix ι ι ℂ) : ℝ :=
  max ‖A‖ (unitaryTraceSize A / 2)

theorem measurementCounterexampleNorm_nonneg (A : Matrix ι ι ℂ) :
    0 ≤ measurementCounterexampleNorm A := (norm_nonneg A).trans (le_max_left _ _)

theorem measurementCounterexampleNorm_eq_zero_iff (A : Matrix ι ι ℂ) :
    measurementCounterexampleNorm A = 0 ↔ A = 0 := by
  constructor
  · intro h
    apply norm_eq_zero.mp
    exact le_antisymm ((le_max_left _ _).trans_eq h) (norm_nonneg A)
  · rintro rfl
    simp [measurementCounterexampleNorm]

theorem measurementCounterexampleNorm_smul (z : ℂ) (A : Matrix ι ι ℂ) :
    measurementCounterexampleNorm (z • A) = ‖z‖ * measurementCounterexampleNorm A := by
  rw [measurementCounterexampleNorm, norm_smul, unitaryTraceSize_smul,
    mul_div_assoc, measurementCounterexampleNorm, mul_max_of_nonneg _ _ (norm_nonneg z)]

theorem measurementCounterexampleNorm_add_le (A B : Matrix ι ι ℂ) :
    measurementCounterexampleNorm (A + B) ≤ measurementCounterexampleNorm A +
        measurementCounterexampleNorm B := by
  unfold measurementCounterexampleNorm
  apply max_le
  · exact (norm_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · have hA := le_max_right ‖A‖ (unitaryTraceSize A / 2)
    have hB := le_max_right ‖B‖ (unitaryTraceSize B / 2)
    linarith [unitaryTraceSize_add_le A B]

theorem measurementCounterexampleNorm_mul_both
    (A : Matrix ι ι ℂ) (U V : unitaryGroup ι ℂ) :
    measurementCounterexampleNorm ((U : Matrix ι ι ℂ) * A * (V : Matrix ι ι ℂ)) =
      measurementCounterexampleNorm A := by
  rw [measurementCounterexampleNorm, measurementCounterexampleNorm, unitaryTraceSize_mul_both,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]


theorem unitaryTraceSize_diagonal_ofReal (x : ι → ℝ) :
    unitaryTraceSize (diagonal (fun i => (x i : ℂ))) = ∑ i, |x i| := by
  classical
  let D := diagonal (fun i => (x i : ℂ))
  have hformula (U : Matrix ι ι ℂ) :
      (D * U).trace = ∑ i, (x i : ℂ) * U i i := by
    simp [D, Matrix.trace, diagonal_mul]
  apply le_antisymm
  · apply ciSup_le
    intro U
    rw [hformula]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (entry_norm_bound_of_unitary U.property i i)
  · let sign (i : ι) : ℂ := if 0 ≤ x i then 1 else -1
    have hs : (diagonal sign : Matrix ι ι ℂ) ∈ unitaryGroup ι ℂ := by
      rw [mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, diagonal_conjTranspose,
        diagonal_mul_diagonal]
      rw [← diagonal_one]
      congr 1
      funext i
      by_cases hi : 0 ≤ x i <;> simp [sign, hi]
    let U : unitaryGroup ι ℂ := ⟨diagonal sign, hs⟩
    have he (i : ι) : (x i : ℂ) * (U : Matrix ι ι ℂ) i i = ((|x i| : ℝ) : ℂ) := by
      change (x i : ℂ) * (diagonal sign) i i = ((|x i| : ℝ) : ℂ)
      rw [diagonal_apply_eq]
      by_cases hx : 0 ≤ x i
      · simp [sign, hx, abs_of_nonneg hx]
      · simp [sign, hx, abs_of_neg (lt_of_not_ge hx)]
    have h := norm_trace_mul_le_unitaryTraceSize D U
    rw [hformula] at h
    simp_rw [he] at h
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h
    exact h


theorem measurementCounterexampleNorm_diagonal_four (x : Fin 4 → ℝ) :
    measurementCounterexampleNorm (diagonal (fun i => (x i : ℂ))) =
      max (max |x 0| (max |x 1| (max |x 2| |x 3|))) ((∑ i, |x i|) / 2) := by
  let v (i : Fin 4) : ℂ := x i
  let m := max |x 0| (max |x 1| (max |x 2| |x 3|))
  have hpoint (i : Fin 4) : ‖v i‖ = |x i| := by
    change ‖(x i : ℂ)‖ = |x i|
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hnorm : ‖v‖ = m := by
    apply le_antisymm
    · have hm : 0 ≤ m := (abs_nonneg (x 0)).trans (le_max_left _ _)
      apply (pi_norm_le_iff_of_nonneg hm).mpr
      intro i
      rw [hpoint]
      fin_cases i
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      · exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    · dsimp [m]
      apply max_le
      · rw [← hpoint]
        exact norm_le_pi_norm v _
      apply max_le
      · rw [← hpoint]
        exact norm_le_pi_norm v _
      apply max_le
      · rw [← hpoint]
        exact norm_le_pi_norm v _
      rw [← hpoint]
      exact norm_le_pi_norm v _
  unfold measurementCounterexampleNorm
  rw [unitaryTraceSize_diagonal_ofReal, l2_opNorm_diagonal]
  exact congrArg (fun h : ℝ => max h ((∑ i, |x i|) / 2)) hnorm
