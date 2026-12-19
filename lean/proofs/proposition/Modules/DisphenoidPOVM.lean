import Mathlib

open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace LiuDeBrota

abbrev Effect := Matrix (Fin 2) (Fin 2) ℂ
abbrev Gram := Matrix (Fin 4) (Fin 4) ℂ

noncomputable def projection (a b c : ℝ) : Effect :=
  !![(((1+c)/2 : ℝ) : ℂ), ((a/2 : ℝ) : ℂ) - ((b/2 : ℝ) : ℂ) * Complex.I;
    ((a/2 : ℝ) : ℂ) + ((b/2 : ℝ) : ℂ) * Complex.I, (((1-c)/2 : ℝ) : ℂ)]

theorem projection_adj (a b c : ℝ) : (projection a b c)ᴴ = projection a b c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projection, Matrix.conjTranspose_apply, sub_eq_add_neg]

theorem projection_trace (a b c : ℝ) : (projection a b c).trace = 1 := by
  simp [projection, Matrix.trace, Fin.sum_univ_two]
  ring

theorem projection_det (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    (projection a b c).det = 0 := by
  rw [Matrix.det_fin_two]
  apply Complex.ext
  · simp [projection, Complex.mul_re, Complex.mul_im]
    nlinarith [h]
  · simp [projection, Complex.mul_re, Complex.mul_im]
    ring

private theorem two_mul_self_of_det_zero (M : Effect) (h : M.det = 0) :
    M * M = M.trace • M := by
  have hc := M.aeval_self_charpoly
  rw [Matrix.charpoly_fin_two, h, Polynomial.C_0, add_zero, map_sub, map_pow,
    Polynomial.aeval_X, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, pow_two] at hc
  simp only [Polynomial.aeval_X] at hc
  exact sub_eq_zero.mp hc

theorem projection_sq (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    projection a b c * projection a b c = projection a b c := by
  rw [two_mul_self_of_det_zero _ (projection_det _ _ _ h), projection_trace, one_smul]

theorem projection_pos (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    (projection a b c).PosSemidef := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self (projection a b c)
  rwa [projection_adj, projection_sq _ _ _ h] at hp

theorem projection_overlap (a b c a' b' c' : ℝ) :
    (projection a b c * projection a' b' c').trace =
      (((1 + a*a' + b*b' + c*c')/2 : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [projection, Matrix.trace, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im]
    ring
  · simp [projection, Matrix.trace, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im]
    ring

noncomputable def signA (a : ℝ) : Fin 4 → ℝ := ![a, a, -a, -a]
noncomputable def signB (b : ℝ) : Fin 4 → ℝ := ![b, -b, b, -b]
noncomputable def signC (c : ℝ) : Fin 4 → ℝ := ![c, -c, -c, c]

noncomputable def povm (a b c : ℝ) (i : Fin 4) : Effect :=
  (1 / 2 : ℝ) • projection (signA a i) (signB b i) (signC c i)

theorem signed_sq (a b c : ℝ) (i : Fin 4) :
    signA a i ^ 2 + signB b i ^ 2 + signC c i ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  fin_cases i <;> simp [signA, signB, signC]

theorem povm_pos (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) (i : Fin 4) :
    (povm a b c i).PosSemidef := by
  exact (projection_pos _ _ _ ((signed_sq a b c i).trans h)).smul (by norm_num)

theorem povm_trace (a b c : ℝ) (i : Fin 4) : (povm a b c i).trace = 1 / 2 := by
  rw [povm, Matrix.trace_smul, projection_trace]
  simp [Algebra.smul_def]

theorem povm_ne_zero (a b c : ℝ) (i : Fin 4) : povm a b c i ≠ 0 := by
  intro he
  have ht := povm_trace a b c i
  rw [he, Matrix.trace_zero] at ht
  norm_num at ht

theorem povm_sum (a b c : ℝ) : ∑ i, povm a b c i = 1 := by
  ext i j
  simp only [Fin.sum_univ_four, Matrix.add_apply, povm, Matrix.smul_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [projection, signA, signB, signC, Matrix.one_apply, Algebra.smul_def] <;> ring

private theorem rank_pos_of_ne_zero {M : Effect} (h : M ≠ 0) : 0 < M.rank := by
  apply Nat.pos_of_ne_zero
  intro hz
  have hlin : M.mulVecLin = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)
  apply h
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_apply', map_zero]
  exact hlin

theorem projection_rank (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    (projection a b c).rank = 1 := by
  let M := projection a b c
  have hM : M ≠ 0 := by
    intro e
    have ht := projection_trace a b c
    change M.trace = 1 at ht
    rw [e, Matrix.trace_zero] at ht
    norm_num at ht
  have h₁ : (1 : Effect) - M ≠ 0 := by
    intro e
    have ht := projection_trace a b c
    change M.trace = 1 at ht
    rw [← sub_eq_zero.mp e] at ht
    norm_num at ht
  have hz : M * (1 - M) = 0 := by
    rw [mul_sub, mul_one, projection_sq a b c h, sub_self]
  have hsum := Matrix.rank_add_rank_le_card_of_mul_eq_zero hz
  have hr := rank_pos_of_ne_zero hM
  have hr' := rank_pos_of_ne_zero h₁
  rw [Fintype.card_fin] at hsum
  exact (show M.rank = 1 by omega)

theorem povm_rank (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) (i : Fin 4) :
    (povm a b c i).rank = 1 := by
  rw [povm, RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.rank_smul_of_mem_nonZeroDivisors
    _ (mem_nonZeroDivisors_of_ne_zero (by norm_num))]
  exact projection_rank _ _ _ ((signed_sq a b c i).trans h)

theorem povm_overlap (a b c : ℝ) (i j : Fin 4) :
    (povm a b c i * povm a b c j).trace =
      (((1 + signA a i * signA a j + signB b i * signB b j +
        signC c i * signC c j) / 8 : ℝ) : ℂ) := by
  rw [povm, povm, smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.trace_smul, projection_overlap]
  simp [Algebra.smul_def]
  ring

theorem sqrt_effect_of_rank_trace {M : Effect} (hM : M.PosSemidef)
    (hr : M.rank = 1) (ht : M.trace = 1 / 2) :
    CFC.sqrt M = Real.sqrt 2 • M := by
  have hd : M.det = 0 := by
    by_contra hn
    have ht' := Matrix.rank_of_det_ne_zero hn
    rw [hr, Fintype.card_fin] at ht'
    omega
  apply CFC.sqrt_unique _ (Matrix.PosSemidef.nonneg (hM.smul (Real.sqrt_nonneg _)))
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, Real.mul_self_sqrt (by norm_num),
    two_mul_self_of_det_zero _ hd, ht]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  norm_num

noncomputable def gram (E : Fin 4 → Effect) : Gram := fun i j =>
  Matrix.trace (CFC.sqrt (E i) * CFC.sqrt (E j))

theorem gram_apply_of_rank_trace (E : Fin 4 → Effect)
    (hE : ∀ i, (E i).PosSemidef ∧ (E i).rank = 1 ∧ (E i).trace = 1 / 2) (i j : Fin 4) :
    gram E i j = (2 : ℂ) * Matrix.trace (E i * E j) := by
  rw [gram, sqrt_effect_of_rank_trace (hE i).1 (hE i).2.1 (hE i).2.2,
    sqrt_effect_of_rank_trace (hE j).1 (hE j).2.1 (hE j).2.2,
    smul_mul_assoc, mul_smul_comm, smul_smul, Real.mul_self_sqrt (by norm_num),
    Matrix.trace_smul]
  simp [Algebra.smul_def]

theorem gram_povm_apply (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) (i j : Fin 4) :
    gram (povm a b c) i j =
      (((1 + signA a i * signA a j + signB b i * signB b j +
        signC c i * signC c j) / 4 : ℝ) : ℂ) := by
  rw [gram_apply_of_rank_trace _ (fun k => ⟨povm_pos a b c h k, povm_rank a b c h k,
    povm_trace a b c k⟩), povm_overlap]
  push_cast
  ring

noncomputable def hadamard : Gram :=
  !![1/2, 1/2, 1/2, 1/2;
     1/2, 1/2, -1/2, -1/2;
     1/2, -1/2, 1/2, -1/2;
     1/2, -1/2, -1/2, 1/2]

theorem hadamard_isUnitary : hadamardᴴ * hadamard = 1 ∧ hadamard * hadamardᴴ = 1 := by
  have hconj : (starRingEnd ℂ) (2 : ℂ) = 2 := by
    exact map_ofNat (starRingEnd ℂ) 2
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [hadamard, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.one_apply, hconj]

theorem gram_povm_diagonal (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    gram (povm a b c) =
      hadamard * Matrix.diagonal (![1, (a : ℂ)^2, (b : ℂ)^2, (c : ℂ)^2] : Fin 4 → ℂ) *
        hadamardᴴ := by
  ext i j
  rw [gram_povm_apply _ _ _ h]
  have h' : (a : ℂ)^2 + (b : ℂ)^2 + (c : ℂ)^2 = 1 := by exact_mod_cast h
  simp only [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    norm_num [signA, signB, signC, hadamard, Matrix.conjTranspose_apply] <;>
    ring

noncomputable def refA : ℝ := Real.sqrt (1 / 3)
noncomputable def perA : ℝ := Real.sqrt (5 / 12)

noncomputable def referencePOVM : Fin 4 → Effect := povm refA refA refA
noncomputable def perturbedPOVM : Fin 4 → Effect := povm perA refA (1 / 2)
noncomputable def referenceSpectrum : Fin 4 → ℝ := ![1, 1/3, 1/3, 1/3]
noncomputable def perturbedSpectrum : Fin 4 → ℝ := ![1, 5/12, 1/3, 1/4]

private theorem ref_sq : refA ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
private theorem per_sq : perA ^ 2 = 5 / 12 := Real.sq_sqrt (by norm_num)
private theorem ref_unit : refA ^ 2 + refA ^ 2 + refA ^ 2 = 1 := by rw [ref_sq]; norm_num
private theorem per_unit : perA ^ 2 + refA ^ 2 + (1 / 2 : ℝ)^2 = 1 := by
  rw [ref_sq, per_sq]
  norm_num

theorem gram_reference :
    gram referencePOVM =
      hadamard * Matrix.diagonal (fun i => (referenceSpectrum i : ℂ)) * hadamardᴴ := by
  rw [referencePOVM, gram_povm_diagonal _ _ _ ref_unit]
  have hs : (refA : ℂ)^2 = 1 / 3 := by
    rw [← Complex.ofReal_pow, ref_sq]
    norm_num
  simp only [hs]
  congr 2
  apply congrArg Matrix.diagonal
  funext i
  fin_cases i <;> norm_num [referenceSpectrum]

theorem gram_perturbed :
    gram perturbedPOVM =
      hadamard * Matrix.diagonal (fun i => (perturbedSpectrum i : ℂ)) * hadamardᴴ := by
  rw [perturbedPOVM, gram_povm_diagonal _ _ _ per_unit]
  have hs : (refA : ℂ)^2 = 1 / 3 := by
    rw [← Complex.ofReal_pow, ref_sq]
    norm_num
  have hp : (perA : ℂ)^2 = 5 / 12 := by
    rw [← Complex.ofReal_pow, per_sq]
    norm_num
  simp only [hs, hp]
  congr 2
  apply congrArg Matrix.diagonal
  funext i
  fin_cases i <;> norm_num [perturbedSpectrum]

theorem reference_isPOVM :
    (∀ i, (referencePOVM i).PosSemidef ∧ referencePOVM i ≠ 0) ∧
      (∑ i, referencePOVM i) = 1 :=
  ⟨fun i => ⟨povm_pos _ _ _ ref_unit i, povm_ne_zero _ _ _ i⟩, povm_sum _ _ _⟩

theorem perturbed_isPOVM :
    (∀ i, (perturbedPOVM i).PosSemidef ∧ perturbedPOVM i ≠ 0) ∧
      (∑ i, perturbedPOVM i) = 1 :=
  ⟨fun i => ⟨povm_pos _ _ _ per_unit i, povm_ne_zero _ _ _ i⟩, povm_sum _ _ _⟩

theorem reference_rank_trace (i : Fin 4) :
    (referencePOVM i).rank = 1 ∧ (referencePOVM i).trace = (2 : ℂ) / 4 := by
  refine ⟨povm_rank _ _ _ ref_unit i, ?_⟩
  change (povm refA refA refA i).trace = _
  rw [povm_trace]
  norm_num

theorem reference_overlap (i j : Fin 4) (hij : i ≠ j) :
    Matrix.trace (referencePOVM i * referencePOVM j) =
      (2 : ℂ) * (4 - 2) / (4 ^ 2 * (4 - 1)) := by
  have hs : refA * refA = 1 / 3 := by simpa [pow_two] using ref_sq
  rw [referencePOVM, povm_overlap]
  fin_cases i <;> fin_cases j <;>
    simp [signA, signB, signC, hs] at hij ⊢ <;>
    norm_num [hs]

theorem gram_perturbed_01 : gram perturbedPOVM 0 1 = 5 / 24 := by
  have hs : refA * refA = 1 / 3 := by simpa [pow_two] using ref_sq
  have hp : perA * perA = 5 / 12 := by simpa [pow_two] using per_sq
  rw [perturbedPOVM, gram_povm_apply _ _ _ per_unit]
  norm_num [signA, signB, signC, hs, hp]

theorem neq_gram_of_equiangular (G : Fin 4 → Effect)
    (hpos : ∀ i, (G i).PosSemidef) (htrace : ∀ i, (G i).rank = 1 ∧ (G i).trace = (2 : ℂ)/4)
    (hoverlap : ∀ i j, i ≠ j →
      Matrix.trace (G i * G j) = (2 : ℂ) * (4 - 2) / (4 ^ 2 * (4 - 1))) :
    gram perturbedPOVM ≠ gram G := by
  intro heq
  have hij : (0 : Fin 4) ≠ 1 := by decide
  have h := congrArg (fun M : Gram => M 0 1) heq
  rw [gram_perturbed_01, gram_apply_of_rank_trace _ (fun i =>
    ⟨hpos i, (htrace i).1, by simpa [show (2 : ℂ) / 4 = 1 / 2 by norm_num] using
      (htrace i).2⟩), hoverlap 0 1 hij] at h
  norm_num at h

end LiuDeBrota
