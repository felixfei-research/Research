import SemidiskBessel
noncomputable section
open Set Filter MeasureTheory SemidiskModel VirasoroDistance
open scoped Topology ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2000000

theorem j0_hasDeriv (r:ℝ) : HasDerivAt j0 (-j1 r) r := by
  let F:ℝ×ℝ→ℝ:=fun p=>Real.cos (p.1*Real.cos p.2)
  have hF:ContDiff ℝ ∞ F:=by dsimp [F];fun_prop
  have E : firstPartial F = fun p=> -Real.sin (p.1*Real.cos p.2)*Real.cos p.2 := by
    funext p
    apply (firstPartial_hasDerivAt hF p.1 p.2).unique
    convert (((hasDerivAt_id p.1).mul_const (Real.cos p.2)).cos) using 1
    simp [F,id_eq]
  have H:=(integral_firstPartial_hasDerivAt hF r).div_const turn
  rw [E] at H
  unfold j0 j1
  simp_rw [neg_mul,intervalIntegral.integral_neg,neg_div] at H
  exact H

theorem j0_zero : j0 0=1 := by
  unfold j0 turn
  simp [intervalIntegral.integral_const,smul_eq_mul,Real.pi_ne_zero]

theorem j0_small_lower {t:ℝ} (ht:|t|≤1) : 1/2≤j0 t := by
  have hT:0<turn:=by unfold turn;positivity
  have h (θ:ℝ):1/2≤Real.cos (t*Real.cos θ) := by
    have H:|t*Real.cos θ|≤1 := by rw [abs_mul];exact (mul_le_mul ht (Real.abs_cos_le_one θ) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have hsq:(t*Real.cos θ)^2≤1 := by rw [←sq_abs];simpa using pow_le_pow_left₀ (abs_nonneg _) H 2
    linarith [Real.one_sub_sq_div_two_le_cos (x:=t*Real.cos θ)]
  unfold j0
  apply (le_div_iff₀ hT).mpr
  have hc:Continuous (fun θ=>Real.cos (t*Real.cos θ)):=by fun_prop
  have H:=intervalIntegral.integral_mono_on (μ:=volume) (a:=0) (b:=turn) (f:=fun _ : ℝ=>(1:ℝ)/2) hT.le intervalIntegrable_const (hc.intervalIntegrable _ _) (fun θ _=>h θ)
  simpa [intervalIntegral.integral_const,smul_eq_mul,mul_comm] using H

def scaledJ0 (k r:ℝ):ℝ := j0 (k*r)
def scaledJ0D (k r:ℝ):ℝ := -k*j1 (k*r)

theorem scaledJ0_zero (k:ℝ) : scaledJ0 k 0=1 := by simp [scaledJ0,j0_zero]
theorem scaledJ0_deriv (k r:ℝ) : HasDerivAt (scaledJ0 k) (scaledJ0D k r) r := by
  unfold scaledJ0 scaledJ0D
  convert (j0_hasDeriv (k*r)).comp r ((hasDerivAt_id r).const_mul k) using 1 <;> ring

theorem scaledJ0_flux_deriv (k r:ℝ) :
    HasDerivAt (fun t=>t*scaledJ0D k t) (-k^2*r*scaledJ0 k r) r := by
  have H:=((hasDerivAt_id r).mul (((j1_hasDeriv (k*r)).comp r ((hasDerivAt_id r).const_mul k)).const_mul (-k)))
  convert H using 1
  unfold scaledJ0
  simp only [id_eq,Function.comp_apply]
  linear_combination k*(j1j0_relation (k*r))

#print axioms j0_hasDeriv
#print axioms j0_small_lower
#print axioms scaledJ0_flux_deriv
end SemidiskPhysical
