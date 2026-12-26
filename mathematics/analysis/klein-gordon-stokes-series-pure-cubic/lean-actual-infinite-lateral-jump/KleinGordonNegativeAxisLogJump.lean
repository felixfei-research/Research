import KleinGordonRegularPolePrimitive

open scoped ENNReal NNReal
open Set Filter
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

theorem complexLog_neg_upper (u : ℂ) (hu : 0<u.im) :
    Complex.log (-u)=Complex.log u-(Real.pi:ℂ)*Complex.I := by
  apply Complex.ext
  · simp [Complex.log_re,Complex.sub_re,Complex.mul_re,norm_neg]
  · simp [Complex.log_im,Complex.sub_im,Complex.mul_im,Complex.arg_neg_eq_arg_sub_pi_of_im_pos hu]

theorem complexLog_neg_lower (u : ℂ) (hu : u.im<0) :
    Complex.log (-u)=Complex.log u+(Real.pi:ℂ)*Complex.I := by
  apply Complex.ext
  · simp [Complex.log_re,Complex.add_re,Complex.mul_re,norm_neg]
  · simp [Complex.log_im,Complex.add_im,Complex.mul_im,Complex.arg_neg_eq_arg_add_pi_of_im_neg hu]

/-- Exact principal-log bank discontinuity, upper minus lower in the
physical resonance variable (negative-axis variable reverses banks). -/
theorem negative_axis_log_jump (x : ℝ) (hx : 0<x) :
    Tendsto (fun ρ:ℝ=>Complex.log (-(x:ℂ)-Complex.I*(ρ:ℂ))-
      Complex.log (-(x:ℂ)+Complex.I*(ρ:ℂ))) (nhdsWithin 0 (Ioi (0:ℝ)))
      (nhds ((-(2*Real.pi:ℝ):ℂ)*Complex.I)) := by
  let l := nhdsWithin (0:ℝ) (Ioi (0:ℝ))
  let up : ℝ→ℂ := fun ρ=>(x:ℂ)+Complex.I*(ρ:ℂ)
  let lo : ℝ→ℂ := fun ρ=>(x:ℂ)-Complex.I*(ρ:ℂ)
  have hUp : Continuous up := by unfold up;fun_prop
  have hLo : Continuous lo := by unfold lo;fun_prop
  have hxslit := Complex.ofReal_mem_slitPlane.mpr hx
  have hLog : ContinuousAt Complex.log (x:ℂ) := (Complex.hasDerivAt_log hxslit).continuousAt
  have h0 : Tendsto (fun ρ:ℝ=>ρ) l (nhds 0) := nhdsWithin_le_nhds
  have hu : Tendsto (fun ρ=>Complex.log (up ρ)) l (nhds (Complex.log (x:ℂ))) := by
    have h : Tendsto up l (nhds (x:ℂ)) := by simpa [up] using hUp.continuousAt (x:=0) |>.tendsto.comp h0
    exact hLog.tendsto.comp h
  have hl : Tendsto (fun ρ=>Complex.log (lo ρ)) l (nhds (Complex.log (x:ℂ))) := by
    have h : Tendsto lo l (nhds (x:ℂ)) := by simpa [lo] using hLo.continuousAt (x:=0) |>.tendsto.comp h0
    exact hLog.tendsto.comp h
  have hlim := (hu.sub_const ((Real.pi:ℂ)*Complex.I)).sub (hl.add_const ((Real.pi:ℂ)*Complex.I))
  have hv : Complex.log (x:ℂ)-(Real.pi:ℂ)*Complex.I-(Complex.log (x:ℂ)+(Real.pi:ℂ)*Complex.I)=((-(2*Real.pi:ℝ):ℂ)*Complex.I) := by
    push_cast;ring
  rw [hv] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with ρ hρ
  have hρ0 : 0<ρ := hρ
  have hiu : 0<(up ρ).im := by simp [up,Complex.add_im,Complex.mul_im,hρ0]
  have hil : (lo ρ).im<0 := by simp [lo,Complex.sub_im,Complex.mul_im,hρ0]
  rw [←complexLog_neg_upper _ hiu,←complexLog_neg_lower _ hil]
  simp only [up,lo,neg_add,neg_sub,sub_eq_add_neg,neg_neg]

end KGActual
#print axioms KGActual.negative_axis_log_jump
