import KleinGordonStokesCoefficientNormalization

open scoped ENNReal NNReal
open Set Filter MeasureTheory
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1800000

noncomputable def laplaceMomentIntegrand (U : ℂ→Wiener) (p z : ℂ) (k : ℕ) (t : ℝ) : Wiener :=
  (-(t:ℂ)*p)^k • rayLaplaceIntegrand U p z t

noncomputable def laplaceMoment (U : ℂ→Wiener) (p z : ℂ) (k : ℕ) : Wiener :=
  ∫ t in Ioi (0:ℝ),laplaceMomentIntegrand U p z k t

theorem laplaceMoment_zero (U : ℂ→Wiener) (p z : ℂ) : laplaceMoment U p z 0=actualBorelLaplaceRay U p z := by
  unfold laplaceMoment actualBorelLaplaceRay laplaceMomentIntegrand
  simp

theorem exp_integrable_polynomial (a : ℝ) (ha : 0<a) (k : ℕ) :
    IntegrableOn (fun t : ℝ=>t^k*Real.exp (-a*t)) (Ioi 0) := by
  let B : ℝ := (k.factorial:ℝ)/(a/2)^k
  have hB : 0≤B := by unfold B;positivity
  have hi := (integrableOn_exp_mul_Ioi (a:= -(a/2)) (by linarith) 0).const_mul B
  apply hi.mono' ((continuous_id.pow k).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  have ht0 : 0≤t := ht.le
  change ‖t^k*Real.exp (-a*t)‖≤B*Real.exp (-(a/2)*t)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg ht0 _) (Real.exp_nonneg _))]
  have hh := Real.pow_div_factorial_le_exp (a/2*t) (show 0≤a/2*t by positivity) k
  have h1 : 0<(k.factorial:ℝ) := by positivity
  rw [mul_pow] at hh
  have he : t^k≤B*Real.exp (a/2*t) := by
    unfold B
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (pow_pos (show 0<a/2 by positivity) k)).2
    simpa only [mul_comm (Real.exp (a/2*t)) (k.factorial:ℝ),mul_comm ((a/2)^k) (t^k)] using (div_le_iff₀ h1).1 hh
  calc
    _ ≤ (B*Real.exp (a/2*t))*Real.exp (-a*t) := mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)
    _ = _ := by rw [mul_assoc,←Real.exp_add];congr 2;ring

theorem laplaceMomentIntegrand_derivative (U : ℂ→Wiener) (p z : ℂ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun z=>laplaceMomentIntegrand U p z k t) (laplaceMomentIntegrand U p z (k+1) t) z := by
  let v : ℂ := (t:ℂ)*p
  have he : HasDerivAt (fun z=>Complex.exp (-z*v)) (Complex.exp (-z*v)*(-v)) z := by
    apply (Complex.hasDerivAt_exp _).comp z _
    simpa only [id_eq,Pi.neg_apply,neg_one_mul] using ((hasDerivAt_id z).neg.mul_const v)
  have hh := (he.smul_const (p • U v)).const_smul ((-v)^k)
  convert hh using 1
  · funext w
    simp [laplaceMomentIntegrand,rayLaplaceIntegrand,v,neg_mul]
  · simp only [laplaceMomentIntegrand,rayLaplaceIntegrand,←neg_mul,pow_succ,smul_smul]
    congr 1
    ring

theorem laplaceMomentIntegrand_exp_bound (U : ℂ→Wiener) (p z : ℂ) (k : ℕ) (t : ℝ) 
    (hp : ‖p‖=1) (ht : 0≤t) (B ν : ℝ) (h : ‖U ((t:ℂ)*p)‖≤B*Real.exp (ν*t)) :
    ‖laplaceMomentIntegrand U p z k t‖≤ B*t^k*Real.exp (-((z*p).re-ν)*t) := by
  unfold laplaceMomentIntegrand rayLaplaceIntegrand
  rw [norm_smul,norm_smul,norm_smul,norm_pow,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ht,hp,mul_one,one_mul,Complex.norm_exp]
  have hre : (-z*((t:ℂ)*p)).re=-(z*p).re*t := by
    rw [show -z*((t:ℂ)*p)= -(z*p)*(t:ℂ) by ring,Complex.mul_re,Complex.neg_re,Complex.neg_im,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [hre]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity : 0≤Real.exp _)) (by positivity : 0≤t^k)).trans_eq ?_
  rw [show t^k*(Real.exp (-(z*p).re*t)*(B*Real.exp (ν*t)))=
      B*t^k*(Real.exp (-(z*p).re*t)*Real.exp (ν*t)) by ring,←Real.exp_add]
  congr 2
  ring

theorem actual_laplace_moments_differentiable (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (η : ℝ) (hη : 0<η) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    ∃ B ν : ℝ,0<B ∧ 0<ν ∧ ∀ p z : ℂ,‖p‖=1→η≤|p.im|→ν<(z*p).re→
      ∀ k : ℕ,IntegrableOn (laplaceMomentIntegrand U p z k) (Ioi 0) ∧
        HasDerivAt (fun z=>laplaceMoment U p z k) (laplaceMoment U p z (k+1)) z := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  obtain ⟨B,ν,hB,hν,hgrowth⟩ := actual_sector_exponential_growth c C q hc3 hC hq hc η hη
  refine ⟨B,ν,hB,hν,?_⟩
  intro p z hp hpi hz k
  have hpim : p.im≠0 := by intro he;rw [he,abs_zero] at hpi;linarith
  let a := (z*p).re-ν
  have ha : 0<a := sub_pos.mpr hz
  have hcU : ContinuousOn (fun t:ℝ=>U ((t:ℂ)*p)) (Ioi 0) := by
    intro t ht
    have him : (((t:ℂ)*p):ℂ).im≠0 := by
      rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      exact mul_ne_zero ht.ne' hpim
    have hA := (diskExtendedBorel_analyticAt_domain c C q hc3 hC hq hc _ (Or.inl him)).continuousAt
    have hcomp : Continuous (fun t:ℝ=>(t:ℂ)*p) := Complex.continuous_ofReal.mul continuous_const
    exact (ContinuousAt.comp (f:=fun t:ℝ=>(t:ℂ)*p) (g:=U) (x:=t) hA hcomp.continuousAt).continuousWithinAt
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
    have h := laplaceMomentIntegrand_exp_bound U p z k t hp ht.le B ν (hgrowth p hp hpi t ht).1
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
    have h := laplaceMomentIntegrand_exp_bound U p w (k+1) t hp ht.le B ν (hgrowth p hp hpi t ht).1
    apply h.trans
    unfold b
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hB.le (pow_nonneg ht.le _))
    exact mul_le_mul_of_nonneg_right (by linarith) ht.le
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume.restrict (Ioi (0:ℝ)))
    (x₀:=z) (ε:=a/2) (bound:=b) (F:=fun w=>laplaceMomentIntegrand U p w k)
    (F':=fun w=>laplaceMomentIntegrand U p w (k+1))
    (by positivity) (Eventually.of_forall (fun w=>(hcont w k).aestronglyMeasurable measurableSet_Ioi))
    hi ((hcont z (k+1)).aestronglyMeasurable measurableSet_Ioi) hd hb
    (Eventually.of_forall (fun t w _=>laplaceMomentIntegrand_derivative U p w k t))
  exact h.2

end KGActual
#print axioms KGActual.actual_laplace_moments_differentiable
