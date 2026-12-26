import KleinGordonLogSlitGeometry

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

/-- The log straight segment's physical image has a uniformly short length:
the divergent real logarithm is integrated against the exponentially
shrinking radius, and the angular part stays below π. -/
theorem resonance_log_path_length_bound (R : ℝ) (hR : 0<R) (w : ℂ) (hw : w∈resonanceLogStrip R) :
    (∫ t : ℝ in 0..1,‖w-(Real.log (R/2):ℂ)‖*
        ‖Complex.exp (complexSegment (Real.log (R/2):ℂ) w (t:ℂ))‖)≤(1+Real.pi)*R := by
  let x0 := Real.log (R/2)
  let D := w.re-x0
  let g : ℝ→ℝ := fun t=>Real.exp (x0+t*D)
  have he (t : ℝ) : ‖Complex.exp (complexSegment (x0:ℂ) w (t:ℂ))‖=g t := by
    rw [Complex.norm_exp]
    simp [complexSegment,g,D,Complex.add_re,Complex.sub_re,Complex.mul_re]
  have hg : Continuous g := by unfold g;fun_prop
  have hgc : IntervalIntegrable g volume 0 1 := hg.intervalIntegrable _ _
  have hg0 : 0≤∫ t in 0..1,g t := intervalIntegral.integral_nonneg zero_le_one (fun _ _=>Real.exp_nonneg _)
  have hgR : ∀ t∈Icc 0 1,g t≤R := by
    intro t ht
    have hw0 := resonanceLogStrip_real_base R hR
    have h := resonanceLogStrip_exp_bound R hR _ (resonanceLogStrip_segment R (x0:ℂ) w hw0 hw t ht)
    rw [he] at h
    exact h.le
  have hI : (∫ t in 0..1,g t)≤R := by
    have h := intervalIntegral.integral_mono_on zero_le_one hgc (_root_.intervalIntegrable_const (c:=R)) hgR
    simpa using h
  have hd : ∀ t,HasDerivAt g (D*g t) t := by
    intro t
    have h := (Real.hasDerivAt_exp (x0+t*D)).comp t ((hasDerivAt_const t x0).add ((hasDerivAt_id t).mul_const D))
    exact h.congr_deriv (by dsimp [g];ring)
  have hdInt : (∫ t in 0..1,D*g t)=g 1-g 0 := by
    have h' : (fun t=>D*g t)=deriv g := funext (fun t=>(hd t).deriv.symm)
    rw [h']
    exact intervalIntegral.integral_deriv_eq_sub (fun t _=>(hd t).differentiableAt) (h' ▸ (continuous_const.mul hg).intervalIntegrable _ _)
  have hDabs : |D| *(∫ t in 0..1,g t)≤R := by
    rw [intervalIntegral.integral_const_mul] at hdInt
    have hG0 : g 0=R/2 := by dsimp [g,x0];rw [zero_mul,add_zero,Real.exp_log (by positivity)]
    have hG1 : 0≤g 1 := Real.exp_nonneg _
    have hG1R := hgR 1 ⟨zero_le_one,le_rfl⟩
    have h := congrArg abs hdInt
    rw [abs_mul,abs_of_nonneg hg0,hG0] at h
    rw [h]
    apply abs_le.mpr
    constructor <;> linarith
  have hn : ‖w-(x0:ℂ)‖≤|D|+Real.pi := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,D]
    exact add_le_add_left hw.2.le _
  have hEq : (∫ t : ℝ in 0..1,‖w-(x0:ℂ)‖*‖Complex.exp (complexSegment (x0:ℂ) w (t:ℂ))‖)=
    ‖w-(x0:ℂ)‖*∫ t in 0..1,g t := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _;change ‖w-(x0:ℂ)‖ * ‖Complex.exp (complexSegment (x0:ℂ) w (t:ℂ))‖=‖w-(x0:ℂ)‖*g t;rw [he]
  rw [hEq]
  calc
    _ ≤ (|D|+Real.pi)*(∫ t in 0..1,g t) := mul_le_mul_of_nonneg_right hn hg0
    _ = |D| *(∫ t in 0..1,g t)+Real.pi*(∫ t in 0..1,g t) := by ring
    _ ≤ R+Real.pi*R := add_le_add hDabs (mul_le_mul_of_nonneg_left hI Real.pi_pos.le)
    _ = _ := by ring

/-- On every prefix of the log straight segment, the physical source
kernel argument is at most three times the instantaneous pole distance. -/
theorem resonance_log_path_ratio_bound (R : ℝ) (hR : 0<R) (w : ℂ) (hw : w∈resonanceLogStrip R)
    (t : ℝ) (ht : t∈Icc 0 1) :
    ‖resonancePoint w-resonancePoint (complexSegment (Real.log (R/2):ℂ) w (t:ℂ))‖≤
      3*‖Complex.exp (complexSegment (Real.log (R/2):ℂ) w (t:ℂ))‖ := by
  let x0 := Real.log (R/2)
  let v := complexSegment (x0:ℂ) w (t:ℂ)
  have hv : v.re=x0+t*(w.re-x0) := by simp [v,complexSegment,Complex.add_re,Complex.sub_re,Complex.mul_re]
  have he : ‖Complex.exp w‖≤2*‖Complex.exp v‖ := by
    by_cases h : w.re≤x0
    · have hvw : w.re≤v.re := by rw [hv];nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h)]
      rw [Complex.norm_exp,Complex.norm_exp]
      have he := Real.exp_le_exp.mpr hvw
      linarith [Real.exp_nonneg v.re]
    · have hv0 : x0≤v.re := by rw [hv];exact le_add_of_nonneg_right (mul_nonneg ht.1 (sub_nonneg.mpr (le_of_not_ge h)))
      have hhome : R/2≤‖Complex.exp v‖ := by
        rw [Complex.norm_exp,←Real.exp_log (by positivity : 0<R/2)]
        exact Real.exp_le_exp.mpr hv0
      have hwR := resonanceLogStrip_exp_bound R hR w hw
      linarith
  change ‖resonancePoint w-resonancePoint v‖≤_
  rw [show resonancePoint w-resonancePoint v=Complex.exp v-Complex.exp w by unfold resonancePoint;ring]
  exact (norm_sub_le _ _).trans (by linarith)

end KGActual
#print axioms KGActual.resonance_log_path_length_bound
#print axioms KGActual.resonance_log_path_ratio_bound
