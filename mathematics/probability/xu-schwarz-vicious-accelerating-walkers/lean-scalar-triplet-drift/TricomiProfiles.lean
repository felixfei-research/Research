import TricomiSlopes
open Real Set Filter
open scoped ContDiff Topology
noncomputable section
namespace XuSchwarz

theorem inv_trArg {r : ℝ} (hr : r ≠ 0) : (trArg r)⁻¹ = qarg r := by
  unfold trArg qarg
  field_simp
  <;> ring

theorem trArg_pos {r : ℝ} (hr : 0<r) : 0<trArg r := by unfold trArg; positivity
theorem qarg_pos {r : ℝ} (hr : 0<r) : 0<qarg r := by unfold qarg; positivity

theorem trArg_rpow {r : ℝ} (hr : 0<r) (b : ℝ) :
    (trArg r)^b = (2/9:ℝ)^b * r^(3*b) := by
  unfold trArg
  rw [mul_rpow (by norm_num : 0≤(2/9:ℝ)) (pow_nonneg hr.le _)]
  congr 1
  rw [← rpow_natCast r (3:ℕ),← rpow_mul hr.le]
  norm_num

def cp : ℝ := (2/9:ℝ)^(-(1/6:ℝ))
def cn : ℝ := (2/9:ℝ)^(-(7/6:ℝ))

theorem posH_profile {r : ℝ} (hr : 0<r) :
    posH r = cp * r^(1/2:ℝ) * posA (qarg r) := by
  unfold posH posA cp
  rw [tricomi_rescale _ _ (trArg_pos hr),inv_trArg hr.ne',← scaledSmoothU_matches _ _ (qarg_pos hr).le,
    trArg_rpow hr]
  have H : r * r^(3*(-(1/6:ℝ))) = r^(1/2:ℝ) := by
    calc
      r*r^(3*(-(1/6:ℝ))) = r^(1:ℝ)*r^(3*(-(1/6:ℝ))) := by rw [rpow_one]
      _ = _ := by rw [← rpow_add hr]; norm_num
  calc
    _ = (2/9:ℝ)^(-(1/6:ℝ)) * (r*r^(3*(-(1/6:ℝ)))) * scaledSmoothU (1/6) (1/6) (qarg r) := by ring
    _ = _ := by rw [H]

theorem negH_profile {r : ℝ} (hr : 0<r) :
    negHRadius r = cn * (r^(-5/2:ℝ) * exp (-trArg r)) * negA (qarg r) := by
  unfold negHRadius negA cn
  rw [tricomi_rescale _ _ (trArg_pos hr),inv_trArg hr.ne',← scaledSmoothU_matches _ _ (qarg_pos hr).le,
    trArg_rpow hr]
  have H : r * r^(3*(-(7/6:ℝ))) = r^(-5/2:ℝ) := by
    calc
      r*r^(3*(-(7/6:ℝ))) = r^(1:ℝ)*r^(3*(-(7/6:ℝ))) := by rw [rpow_one]
      _ = _ := by rw [← rpow_add hr]; norm_num
  calc
    _ = (2/9:ℝ)^(-(7/6:ℝ)) * ((r*r^(3*(-(7/6:ℝ)))) * exp (-trArg r)) *
        scaledSmoothU (7/6) (-5/6) (qarg r) := by ring
    _ = _ := by rw [H]

theorem hasDerivAt_posH {r : ℝ} (hr : 0<r) :
    HasDerivAt posH
      (cp * r^(-1/2:ℝ) * (posA (qarg r)/2-3*qarg r*deriv posA (qarg r))) r := by
  have hpow := (hasDerivAt_id r).rpow_const (p := (1/2:ℝ)) (Or.inl hr.ne')
  have hA := ((posA_smooth.differentiable (by simp) (qarg r)).hasDerivAt).comp r (qarg_deriv hr.ne')
  have H := (hpow.const_mul cp).mul hA
  have hf : (fun x => cp * x^(1/2:ℝ) * posA (qarg x)) =ᶠ[𝓝 r] posH := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using (posH_profile hx).symm
  have hp : r^(1/2:ℝ) = r^(-1/2:ℝ)*r := by
    calc
      _ = r^(-1/2+1:ℝ) := by congr 1 <;> norm_num
      _ = _ := by rw [rpow_add hr,rpow_one]
  convert H.congr_of_eventuallyEq hf.symm using 1
  simp only [id_eq,Function.comp_apply,one_mul,mul_one]
  norm_num
  rw [hp]
  field_simp
  <;> ring

theorem hasDerivAt_negHRadius {r : ℝ} (hr : 0<r) :
    HasDerivAt negHRadius
      (-(cn * (r^(-5/2:ℝ)*exp (-trArg r)) / (r*qarg r) *
        ((3+5/2*qarg r)*negA (qarg r)+3*(qarg r)^2*deriv negA (qarg r)))) r := by
  have hpow := (hasDerivAt_id r).rpow_const (p := (-5/2:ℝ)) (Or.inl hr.ne')
  have he := (((hasDerivAt_id r).pow 3).const_mul (2/9:ℝ)).neg.exp
  have hA := ((negA_smooth.differentiable (by simp) (qarg r)).hasDerivAt).comp r (qarg_deriv hr.ne')
  have H := ((hpow.mul he).const_mul cn).mul hA
  have hf : (fun x => cn * (x^(-5/2:ℝ)*exp (-trArg x)) * negA (qarg x)) =ᶠ[𝓝 r] negHRadius := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using (negH_profile hx).symm
  have hp : r^(-5/2-1:ℝ)*r = r^(-5/2:ℝ) := by
    calc
      _ = r^(-5/2-1:ℝ)*r^(1:ℝ) := by rw [rpow_one]
      _ = _ := by rw [← rpow_add hr]; congr 1 <;> ring
  have hp' : r^(-5/2-1:ℝ) = r^(-5/2:ℝ)/r := (eq_div_iff hr.ne').mpr hp
  convert H.congr_of_eventuallyEq hf.symm using 1
  simp only [id_eq,Function.comp_apply,one_mul,mul_one,Pi.pow_apply,Pi.mul_apply,Pi.neg_apply,trArg]
  rw [hp']
  unfold qarg
  field_simp
  <;> ring

#print axioms hasDerivAt_posH
#print axioms hasDerivAt_negHRadius
end XuSchwarz
