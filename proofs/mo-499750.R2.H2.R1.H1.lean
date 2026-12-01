import OMAReductions.R_mo_499750_R2_H2_R1

/-- The derivative is positive on the half-line starting at 32. -/
theorem OMA.solution : OMA.R_mo_499750_R2_H2_R1.H1 := by
  intro a b ha hab
  let f (x : ℝ) := x / (Real.log x - 11 / 10)
  have h32 : 21 / 10 < Real.log (32 : ℝ) := by
    rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]
    linarith [Real.log_two_gt_d9]
  have hlog {x : ℝ} (hx : x ∈ Set.Ici (32 : ℝ)) :
      21 / 10 < Real.log x := h32.trans_le (Real.log_le_log (by norm_num) hx)
  have hDeriv {x : ℝ} (hx : x ∈ Set.Ici (32 : ℝ)) :
      HasDerivAt f ((Real.log x - 21 / 10) / (Real.log x - 11 / 10) ^ 2) x := by
    have hx' : x ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    have hden : Real.log x - 11 / 10 ≠ 0 := by linarith [hlog hx]
    have hq := (hasDerivAt_id' x).div ((Real.hasDerivAt_log hx').sub_const (11 / 10)) hden
    have hs : (1 * (Real.log x - 11 / 10) - x * x⁻¹) / (Real.log x - 11 / 10) ^ 2
        = (Real.log x - 21 / 10) / (Real.log x - 11 / 10) ^ 2 := by
      rw [mul_inv_cancel₀ hx']
      ring
    rw [← hs]
    exact hq
  have hmono : MonotoneOn f (Set.Ici (32 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici _) (fun _ hx => (hDeriv hx).continuousAt.continuousWithinAt)
      (fun _ hx => (hDeriv (interior_subset hx)).differentiableAt.differentiableWithinAt) (by
        intro x hx
        rw [(hDeriv (interior_subset hx)).deriv]
        exact div_nonneg (sub_nonneg.mpr (hlog (interior_subset hx)).le) (sq_nonneg _))
  exact hmono ha (ha.trans hab) hab
