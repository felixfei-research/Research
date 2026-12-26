import KleinGordonActualLaplaceLaurentSeed
import KleinGordonActualLaplaceEquation

open scoped ENNReal NNReal
open Set Filter MeasureTheory
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1800000

theorem general_laplace_moments_differentiable (U : ℂ→Wiener)
    (p z : ℂ) (hp : ‖p‖=1) (B ν : ℝ) (hB : 0≤B) (hz : ν<(z*p).re)
    (hcU : ContinuousOn (fun t:ℝ=>U ((t:ℂ)*p)) (Ioi 0))
    (hgrowth : ∀ t : ℝ,0<t→‖U ((t:ℂ)*p)‖≤B*Real.exp (ν*t)) (k : ℕ) :
    IntegrableOn (laplaceMomentIntegrand U p z k) (Ioi 0) ∧
      HasDerivAt (fun z=>laplaceMoment U p z k) (laplaceMoment U p z (k+1)) z := by
  let a := (z*p).re-ν
  have ha : 0<a := sub_pos.mpr hz
  have hcont (w : ℂ) (j : ℕ) : ContinuousOn (laplaceMomentIntegrand U p w j) (Ioi 0) := by
    unfold laplaceMomentIntegrand rayLaplaceIntegrand
    apply ContinuousOn.smul
    · fun_prop
    · apply ContinuousOn.smul
      · fun_prop
      · exact continuousOn_const.smul hcU
  have hi : IntegrableOn (laplaceMomentIntegrand U p z k) (Ioi 0) := by
    have hI := (exp_integrable_polynomial a ha k).const_mul B
    apply hI.mono' ((hcont z k).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    have h := laplaceMomentIntegrand_exp_bound U p z k t hp ht.le B ν (hgrowth t ht)
    simpa [a,mul_assoc] using h
  refine ⟨hi,?_⟩
  let b : ℝ→ℝ := fun t=>B*t^(k+1)*Real.exp (-(a/2)*t)
  have hb : IntegrableOn b (Ioi 0) := by
    simpa [b,mul_assoc] using (exp_integrable_polynomial (a/2) (by positivity) (k+1)).const_mul B
  have hd : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),∀ w∈Metric.ball z (a/2),
      ‖laplaceMomentIntegrand U p w (k+1) t‖≤b t := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht w hw
    have hNorm : ‖(w-z)*p‖<a/2 := by rw [norm_mul,hp,mul_one,←dist_eq_norm];exact hw
    have hRe := Complex.abs_re_le_norm ((w-z)*p)
    rw [sub_mul] at hNorm hRe
    rw [Complex.sub_re] at hRe
    have hw' : a/2≤(w*p).re-ν := by unfold a at *; linarith [abs_le.mp hRe |>.1,abs_le.mp hRe |>.2]
    have h := laplaceMomentIntegrand_exp_bound U p w (k+1) t hp ht.le B ν (hgrowth t ht)
    apply h.trans
    unfold b
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hB (pow_nonneg ht.le _))
    exact mul_le_mul_of_nonneg_right (by linarith) ht.le
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume.restrict (Ioi (0:ℝ)))
    (x₀:=z) (ε:=a/2) (bound:=b) (F:=fun w=>laplaceMomentIntegrand U p w k)
    (F':=fun w=>laplaceMomentIntegrand U p w (k+1))
    (by positivity) (Eventually.of_forall (fun w=>(hcont w k).aestronglyMeasurable measurableSet_Ioi))
    hi ((hcont z (k+1)).aestronglyMeasurable measurableSet_Ioi) hd hb
    (Eventually.of_forall (fun t w _=>laplaceMomentIntegrand_derivative U p w k t))
  exact h.2

theorem exp_integral_polynomial_bound (a : ℝ) (ha : 0<a) (k : ℕ) :
    (∫ t : ℝ in Ioi (0:ℝ),t^k*Real.exp (-a*t))≤
      (k.factorial:ℝ)/(a/2)^(k+1) := by
  let B : ℝ := (k.factorial:ℝ)/(a/2)^k
  have hI := exp_integrable_polynomial a ha k
  have hi := (integrableOn_exp_mul_Ioi (a:= -(a/2)) (by linarith) 0).const_mul B
  calc
    _ ≤ ∫ t : ℝ in Ioi (0:ℝ),B*Real.exp (-(a/2)*t) := by
      apply integral_mono_ae hI hi
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
      have ht0 : 0≤t := ht.le
      have hh := Real.pow_div_factorial_le_exp (a/2*t) (show 0≤a/2*t by positivity) k
      rw [mul_pow] at hh
      have h1 : 0<(k.factorial:ℝ) := by positivity
      have he : t^k≤B*Real.exp (a/2*t) := by
        unfold B
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ (pow_pos (show 0<a/2 by positivity) k)).2
        simpa only [mul_comm (Real.exp (a/2*t)) (k.factorial:ℝ),mul_comm ((a/2)^k) (t^k)] using (div_le_iff₀ h1).1 hh
      refine (mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)).trans_eq ?_
      rw [mul_assoc,←Real.exp_add]
      congr 2
      ring
    _ = _ := by
      rw [integral_const_mul,integral_exp_mul_Ioi (by linarith : -(a/2)<0)]
      simp only [mul_zero,Real.exp_zero,div_neg,neg_neg]
      unfold B
      rw [pow_succ]
      ring

theorem constant_laplace_ray_exact (v : Wiener) (p z : ℂ) (hz : 0<(z*p).re) :
    actualBorelLaplaceRay (fun _=>v) p z=z⁻¹ • v := by
  have hzp : z*p≠0 := by intro h;rw [h,Complex.zero_re] at hz;linarith
  have hp : p≠0 := fun h=>hzp (by simp [h])
  have hz0 : z≠0 := fun h=>hzp (by simp [h])
  unfold actualBorelLaplaceRay rayLaplaceIntegrand
  simp only
  have he : (fun t : ℝ=>Complex.exp (-z*((t:ℂ)*p)) • (p • v)) =
      (fun t : ℝ=>Complex.exp (-(z*p)*(t:ℂ)) • (p • v)) := by funext t;rw [show -z*((t:ℂ)*p)= -(z*p)*(t:ℂ) by ring]
  rw [he,integral_smul_const,integral_exp_mul_complex_Ioi (c:=0) (by simpa using neg_lt_zero.mpr hz)]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,div_neg,neg_neg,one_div,smul_smul]
  congr 1
  field_simp [hp,hz0]

theorem constant_laplace_moment_one_exact (v : Wiener) (p z : ℂ) (hp : ‖p‖=1) (hz : 0<(z*p).re) :
    laplaceMoment (fun _=>v) p z 1=-(z^2)⁻¹ • v := by
  have h := general_laplace_moments_differentiable (fun _=>v) p z hp ‖v‖ 0 (norm_nonneg _) hz
    continuousOn_const (fun t ht=>by simp) 0
  have he : (fun w=>laplaceMoment (fun _=>v) p w 0)=ᶠ[nhds z] (fun w:ℂ=> w⁻¹ • v) := by
    have hnear : ∀ᶠ w : ℂ in nhds z,0<(w*p).re :=
      (Complex.continuous_re.comp (continuous_id.mul continuous_const)).continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hz)
    filter_upwards [hnear] with w hw
    rw [laplaceMoment_zero,constant_laplace_ray_exact _ _ _ hw]
  have hd := h.2.congr_of_eventuallyEq he.symm
  have hz0 : z≠0 := by intro h;rw [h,zero_mul,Complex.zero_re] at hz;linarith
  have h1 := (hasDerivAt_inv hz0).smul_const v
  exact hd.unique h1

/-- Actual leading Laurent expansion and its first derivative in the
natural inward ray half-plane, in the Wiener norm. Uniformity in closed
nonreal angular subsectors is retained. -/
theorem actual_laplace_laurent_bounds (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (η : ℝ) (hη : 0<η) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    ∃ L N : ℝ,0≤L ∧ 0<N ∧ ∀ p z : ℂ,‖p‖=1→η≤|p.im|→N<(z*p).re→
      ‖actualBorelLaplaceRay U p z-z⁻¹ • leadWiener‖≤ L/((z*p).re)^3 ∧
      ‖deriv (fun w=>actualBorelLaplaceRay U p w) z-(-(z^2)⁻¹ • leadWiener)‖≤ L/((z*p).re)^4 := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  obtain ⟨L,ν,hL,hν,hRem⟩ := actual_borel_ray_remainder_exponential c C q hc3 hC hq hc η hη
  obtain ⟨B,ν',hB,hν',hmom⟩ := actual_laplace_moments_differentiable c C q hc3 hC hq hc η hη
  let N := max ν' (2*ν)
  let D := L*6*4^4
  have hD : 0≤D := by unfold D;positivity
  refine ⟨D,N,hD,hν'.trans_le (le_max_left _ _),?_⟩
  intro p z hp hpi hz
  have hzν : 2*ν<(z*p).re := (le_max_right ν' _).trans_lt hz
  have hzν' := (le_max_left ν' _).trans_lt hz
  have hz0 : 0<(z*p).re := by linarith
  have ha : 0<(z*p).re-ν := by linarith
  let a := (z*p).re-ν
  have hbound (k : ℕ) : ‖laplaceMoment U p z k-laplaceMoment (fun _=>leadWiener) p z k‖≤
      L*((k+2).factorial:ℝ)/(a/2)^(k+3) := by
    have hU := (hmom p z hp hpi hzν' k).1
    have hcst := (general_laplace_moments_differentiable (fun _=>leadWiener) p z hp ‖leadWiener‖ 0 (norm_nonneg _) hz0
      continuousOn_const (fun t ht=>by simp) k).1
    unfold laplaceMoment
    rw [←integral_sub hU hcst]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hI := (exp_integrable_polynomial a ha (k+2)).const_mul L
    have hle : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),‖laplaceMomentIntegrand U p z k t-
        laplaceMomentIntegrand (fun _=>leadWiener) p z k t‖≤L*(t^(k+2)*Real.exp (-a*t)) := by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
      have h : laplaceMomentIntegrand U p z k t-laplaceMomentIntegrand (fun _=>leadWiener) p z k t=
          (-(t:ℂ)*p)^k • (Complex.exp (-z*((t:ℂ)*p)) • (p • (U ((t:ℂ)*p)-leadWiener))) := by
        unfold laplaceMomentIntegrand rayLaplaceIntegrand
        simp only [smul_sub]
      rw [h,norm_smul,norm_smul,norm_smul,norm_pow,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg ht.le,hp,mul_one,one_mul,Complex.norm_exp]
      have hre : (-z*((t:ℂ)*p)).re=-(z*p).re*t := by
        rw [show -z*((t:ℂ)*p)= -(z*p)*(t:ℂ) by ring,Complex.mul_re,Complex.neg_re,Complex.neg_im,
          Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      rw [hre]
      have h := hRem p hp hpi t ht
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)) (pow_nonneg ht.le _)).trans_eq ?_
      rw [pow_add,show t^k*(Real.exp (-(z*p).re*t)*(L*t^2*Real.exp (ν*t)))=
          L*(t^k*t^2*(Real.exp (-(z*p).re*t)*Real.exp (ν*t))) by ring,←Real.exp_add]
      congr 3
      unfold a
      ring
    calc
      _ ≤ ∫ t in Ioi (0:ℝ),L*(t^(k+2)*Real.exp (-a*t)) := integral_mono_ae (hU.sub hcst).norm hI hle
      _ ≤ _ := by
        rw [integral_const_mul,show L*((k+2).factorial:ℝ)/(a/2)^(k+3)=L*(((k+2).factorial:ℝ)/(a/2)^((k+2)+1)) by ring]
        exact mul_le_mul_of_nonneg_left (exp_integral_polynomial_bound a ha (k+2)) hL
  have hRadius : (z*p).re/4≤a/2 := by unfold a;linarith
  have hRadius0 : 0<(z*p).re/4 := div_pos hz0 (by norm_num)
  constructor
  · have h := hbound 0
    rw [laplaceMoment_zero,laplaceMoment_zero,constant_laplace_ray_exact _ _ _ hz0] at h
    refine h.trans ?_
    norm_num at h ⊢
    unfold D
    have hpow : ((z*p).re/4)^3≤(a/2)^3 := pow_le_pow_left₀ hRadius0.le hRadius _
    calc
      _ ≤ L*2/((z*p).re/4)^3 := div_le_div_of_nonneg_left (by positivity) (pow_pos hRadius0 _) hpow
      _ ≤ _ := by
        apply (div_le_div_iff₀ (pow_pos hRadius0 _) (pow_pos hz0 _)).2
        field_simp
        nlinarith
  · have h := hbound 1
    rw [constant_laplace_moment_one_exact _ _ _ hp hz0] at h
    have hD1 : HasDerivAt (fun w=>actualBorelLaplaceRay U p w) (laplaceMoment U p z 1) z := by
      simpa only [laplaceMoment_zero,zero_add] using (hmom p z hp hpi hzν' 0).2
    rw [hD1.deriv]
    refine h.trans ?_
    norm_num at h ⊢
    unfold D
    have hpow : ((z*p).re/4)^4≤(a/2)^4 := pow_le_pow_left₀ hRadius0.le hRadius _
    calc
      _ ≤ L*6/((z*p).re/4)^4 := div_le_div_of_nonneg_left (by positivity) (pow_pos hRadius0 _) hpow
      _ = _ := by change L*6/((z*p).re/4)^4=L*6*4^4/(z*p).re^4; rw [div_pow,div_div_eq_mul_div]

end KGActual
#print axioms KGActual.actual_laplace_laurent_bounds
