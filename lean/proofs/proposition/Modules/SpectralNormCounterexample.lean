import Mathlib

noncomputable def referenceShiftNorm (x : ℝ) : ℝ :=
  max (max |1 - x| |x|) ((|1 - x| + 3 * |x|) / 2)

noncomputable def perturbedShiftNorm (x : ℝ) : ℝ :=
  max (max |1 - x| (max |1 / 8 - x| (max |x| |-(1 / 8) - x|)))
    ((|1 - x| + |1 / 8 - x| + |x| + |-(1 / 8) - x|) / 2)

theorem referenceShiftNorm_eq_perturbedShiftNorm (x : ℝ) :
    referenceShiftNorm x = perturbedShiftNorm x := by
  unfold referenceShiftNorm perturbedShiftNorm
  by_cases hlo : x ≤ -(1 / 8 : ℝ)
  · rw [abs_of_nonneg (show 0 ≤ 1 - x by linarith),
      abs_of_nonneg (show 0 ≤ 1 / 8 - x by linarith), abs_of_nonpos (show x ≤ 0 by linarith),
      abs_of_nonneg (show 0 ≤ -(1 / 8) - x by linarith)]
    have hmax : max (1 / 8 - x) (max (-x) (-(1 / 8) - x)) ≤ 1 - x := by
      exact max_le (by linarith) (max_le (by linarith) (by linarith))
    rw [max_eq_left (show -x ≤ 1 - x by linarith), max_eq_left hmax]
    congr 1
    ring
  by_cases hhi : (1 / 8 : ℝ) ≤ x
  · rw [abs_of_nonpos (show 1 / 8 - x ≤ 0 by linarith), abs_of_nonneg (show 0 ≤ x by linarith),
      abs_of_nonpos (show -(1 / 8) - x ≤ 0 by linarith)]
    have hlow : x + 1 / 8 ≤ (|1 - x| + 3 * x) / 2 := by
      have h := le_abs_self (1 - x)
      linarith
    have hsum : (|1 - x| + -(1 / 8 - x) + x + -(-(1 / 8) - x)) / 2 =
        (|1 - x| + 3 * x) / 2 := by ring
    rw [hsum]
    have hleft : x ≤ (|1 - x| + 3 * x) / 2 := by linarith
    have hright : max (-(1 / 8 - x)) (max x (-(-(1 / 8) - x))) ≤
        (|1 - x| + 3 * x) / 2 := by
      exact max_le (by linarith) (max_le hleft (by linarith))
    rw [max_assoc, max_eq_right hleft, max_assoc, max_eq_right hright]
  · have h0 : |x| ≤ 1 / 8 := abs_le.mpr ⟨(lt_of_not_ge hlo).le, (lt_of_not_ge hhi).le⟩
    rw [abs_of_nonneg (show 0 ≤ 1 - x by linarith [le_abs_self x]),
      abs_of_nonneg (show 0 ≤ 1 / 8 - x by linarith [le_abs_self x]),
      abs_of_nonpos (show -(1 / 8) - x ≤ 0 by linarith [neg_abs_le x])]
    have hmax : max (1 / 8 - x) (max |x| (-(-(1 / 8) - x))) ≤ 1 - x := by
      exact max_le (by linarith) (max_le (by linarith [le_abs_self x]) (by linarith [le_abs_self x]))
    rw [max_eq_left (show |x| ≤ 1 - x by linarith [le_abs_self x]), max_eq_left hmax]
    rw [max_eq_left (show (1 - x + 3 * |x|) / 2 ≤ 1 - x by linarith [le_abs_self x])]
    rw [max_eq_left (show (1 - x + (1 / 8 - x) + |x| + -(-(1 / 8) - x)) / 2 ≤ 1 - x by
      linarith [le_abs_self x])]
