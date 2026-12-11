import Mathlib

open scoped BigOperators ComplexOrder MatrixOrder

def wishpool_target_prop : Prop :=
  ∀ d n : ℕ, 0 < d → d ≤ n → n ≤ d ^ 2 →
    let Effect := Matrix (Fin d) (Fin d) ℂ
    let Gram := Matrix (Fin n) (Fin n) ℂ
    let isPOVM : (Fin n → Effect) → Prop := fun E =>
      (∀ i, (E i).PosSemidef ∧ E i ≠ 0) ∧ ∑ i, E i = 1
    let isEA : (Fin n → Effect) → Prop := fun E =>
      isPOVM E ∧
      (∀ i, Matrix.rank (E i) = 1 ∧ Matrix.trace (E i) = (d : ℂ) / n) ∧
      (∀ i j, i ≠ j →
        Matrix.trace (E i * E j) =
          (d : ℂ) * ((n : ℂ) - d) / ((n : ℂ) ^ 2 * ((n : ℂ) - 1)))
    let gram : (Fin n → Effect) → Gram := fun E i j =>
      Matrix.trace (CFC.sqrt (E i) * CFC.sqrt (E j))
    let isUnitary : Gram → Prop := fun U =>
      Matrix.conjTranspose U * U = 1 ∧ U * Matrix.conjTranspose U = 1
    let isUnitarilyInvariantNorm : (Gram → ℝ) → Prop := fun N =>
      (∀ A, 0 ≤ N A) ∧
      (∀ A, N A = 0 ↔ A = 0) ∧
      (∀ (z : ℂ) (A : Gram), N (z • A) = ‖z‖ * N A) ∧
      (∀ A B, N (A + B) ≤ N A + N B) ∧
      (∀ U V A, isUnitary U → isUnitary V → N (U * A * V) = N A)
    ∀ (F E : Fin n → Effect) (N : Gram → ℝ),
      isEA F → isPOVM E → isUnitarilyInvariantNorm N →
      (∀ γ : ℝ, N (gram F - (γ : ℂ) • (1 : Gram)) =
        N (gram E - (γ : ℂ) • (1 : Gram))) →
      ∃ G : Fin n → Effect, isEA G ∧ gram E = gram G
