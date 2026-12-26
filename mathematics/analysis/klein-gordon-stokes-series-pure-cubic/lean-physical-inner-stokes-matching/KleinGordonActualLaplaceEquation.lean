import KleinGordonActualCausalLaplace

open scoped ENNReal NNReal
open Set Filter MeasureTheory
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 7000000

theorem causal_exp_weight_integrable_Ioi (f : ℝ→Wiener) (hfc : Causal f) (hcont : ContinuousOn f (Ioi 0))
    (B ν : ℝ) (hB : 0≤B) (hG : ∀ t>0,‖f t‖≤B*Real.exp (ν*t))
    (s : ℂ) (hs : ν<s.re) :
    BoundedIntegrable (exponentialRayWeight s f) ∧
      (∫ t,‖exponentialRayWeight s f t‖)≤B/(s.re-ν) := by
  let a := s.re-ν
  have ha : 0<a := sub_pos.mpr hs
  let g := exponentialRayWeight s f
  have hgc := exponentialRayWeight_causal s f hfc
  let D : ℝ→ℝ := fun t=>B*Real.exp (-a*t)
  have hpos : ∀ t>0,‖g t‖≤D t := by
    intro t ht
    unfold g exponentialRayWeight
    rw [norm_smul,Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero]
    refine (mul_le_mul_of_nonneg_left (hG t ht) (Real.exp_nonneg _)).trans_eq ?_
    unfold D a
    rw [←mul_assoc,mul_comm (Real.exp _) B,mul_assoc,←Real.exp_add]
    congr 2
    ring
  have hcontg : ContinuousOn g (Ioi 0) := by
    apply ContinuousOn.smul
    · fun_prop
    · exact hcont
  have hDint : IntegrableOn D (Ioi 0) := (integrableOn_exp_mul_Ioi (a:= -a) (by linarith) 0).const_mul B
  have hi : IntegrableOn g (Ioi 0) := by
    apply hDint.mono' (hcontg.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    exact hpos t ht
  refine ⟨⟨causal_integrable_of_Ioi g hgc hi,B+‖f 0‖,by positivity,?_⟩,?_⟩
  · intro t
    rcases lt_trichotomy t 0 with hn|he|hp
    · rw [hgc t hn,norm_zero];positivity
    · subst t
      simp [g,exponentialRayWeight]
      positivity
    · have he : Real.exp (-a*t)≤1 := by
        rw [←Real.exp_zero]
        apply Real.exp_le_exp.mpr
        nlinarith
      have ht := hpos t hp
      unfold D at ht
      linarith [mul_le_mul_of_nonneg_left he hB,norm_nonneg (f 0)]
  · rw [causal_norm_integral_eq_Ioi g hgc]
    calc
      _ ≤ ∫ t in Ioi (0:ℝ),D t := integral_mono_ae hi.norm hDint (by
        filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
        exact hpos t ht)
      _ = _ := by
        unfold D
        rw [integral_const_mul,integral_exp_mul_Ioi (by linarith : -a<0)]
        change B*(-Real.exp (-a*0)/(-a))=B/a
        simp [div_eq_mul_inv]


theorem laplaceMomentIntegrand_zero_function (U : ℂ→Wiener) (p z : ℂ) :
    laplaceMomentIntegrand U p z 0=rayLaplaceIntegrand U p z := by
  funext t
  simp [laplaceMomentIntegrand]

/-- The actual Borel-Laplace Wiener field satisfies the full transformed
inner differential equation, at every mode, throughout a sufficiently
inward parameter half-plane for each fixed closed nonreal ray sector. -/
theorem actual_laplace_inner_equation (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (η : ℝ) (hη : 0<η) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    ∃ N : ℝ,0<N ∧ ∀ p z : ℂ,‖p‖=1→η≤|p.im|→N<(z*p).re→
      let V := fun z=>actualBorelLaplaceRay U p z
      DifferentiableAt ℂ V z ∧ DifferentiableAt ℂ (deriv V) z ∧
      ∀ n : ℤ,deriv (deriv V) z n-((n:ℂ)^2-1)*V z n=innerNonlinear (shiftedOddCoefficient c) (V z) n := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let G := nonlinearAnalyticSource c U
  let d := shiftedOddCoefficient c
  obtain ⟨B,ν,hB,hν,hgrowth⟩ := actual_sector_exponential_growth c C q hc3 hC hq hc η hη
  obtain ⟨B',ν',hB',hν',hmom⟩ := actual_laplace_moments_differentiable c C q hc3 hC hq hc η hη
  obtain ⟨A,hA,hcoef⟩ := shiftedOddCoefficient_growth c C q hq hc
  let N := max ν' (ν+A*B+1)
  have hN : 0<N := hν'.trans_le (le_max_left _ _)
  refine ⟨N,hN,?_⟩
  intro p z hp hpi hz
  have hpim : p.im≠0 := by intro h;rw [h,abs_zero] at hpi;linarith
  let V := fun z=>actualBorelLaplaceRay U p z
  let f := canonicalGermRay c C q hc3 hC hq hc p
  let H := rayNonlinear d f
  let s := z*p
  have hsν : ν<s.re := by have := le_max_right ν' (ν+A*B+1);dsimp [s,N] at *;nlinarith
  have hsν' := (le_max_left ν' (ν+A*B+1)).trans_lt hz
  obtain ⟨hfc,hfo,hft,_,hfs,hmode⟩ := canonicalGermRay_spec c C q hc3 hC hq hc p hpim
  have hfg : ∀ t>0,‖f t‖≤B*Real.exp (ν*t) := by
    intro t ht
    unfold f
    rw [canonical_ray_field_actual c C q hc3 hC hq hc p hpim t ht.le,norm_smul,hp,one_mul]
    exact (hgrowth p hp hpi t ht).1
  have hHg : ∀ t>0,‖H t‖≤B*Real.exp (ν*t) := by
    intro t ht
    unfold H d f
    rw [canonical_ray_source_actual c C q hc3 hC hq hc p hpim t ht,norm_smul,hp,one_mul]
    exact (hgrowth p hp hpi t ht).2
  have hHc : ContinuousOn H (Ioi 0) := by
    intro t ht
    have him : (((t:ℂ)*p):ℂ).im≠0 := by
      rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      exact mul_ne_zero ht.ne' hpim
    have hG0 := (actual_source_analytic_on_domain c C q hc3 hC hq hc _ (Or.inl him)).continuousAt
    have hcomp : Continuous (fun t:ℝ=>(t:ℂ)*p) := Complex.continuous_ofReal.mul continuous_const
    have hc0 : ContinuousAt (fun t:ℝ=>p • G ((t:ℂ)*p)) t :=
      continuousAt_const.smul (ContinuousAt.comp (f:=fun t:ℝ=>(t:ℂ)*p) (g:=G) (x:=t) hG0 hcomp.continuousAt)
    exact hc0.continuousWithinAt.congr (fun u hu=>(canonical_ray_source_actual c C q hc3 hC hq hc p hpim u hu)) (canonical_ray_source_actual c C q hc3 hC hq hc p hpim t ht)
  have hHcausal : Causal H := rayNonlinear_causal d f hfc
  obtain ⟨hfw,hfnorm⟩ := causal_exp_weight_integrable f hfc hft B ν hB.le hfg s hsν
  obtain ⟨hHw,_⟩ := causal_exp_weight_integrable_Ioi H hHcausal hHc B ν hB.le hHg s hsν
  have hsmall : A*(∫ t,‖exponentialRayWeight s f t‖)<1 := by
    refine (mul_le_mul_of_nonneg_left hfnorm (by linarith)).trans_lt ?_
    rw [←mul_div_assoc,div_lt_one (sub_pos.mpr hsν)]
    have hh := (le_max_right ν' (ν+A*B+1)).trans_lt hz
    dsimp [s,N] at *
    linarith
  have hsum : ∀ t : ℝ,Summable (fun n=>d n • rayFold f (n+3) t) := by
    intro t
    by_cases ht : 0≤t
    · exact (hfs t ht).of_norm
    · have h : ∀ n,d n • rayFold f (n+3) t=0 := fun n=>by rw [rayFold_causal f hfc _ t (lt_of_not_ge ht),smul_zero]
      simp only [h]
      exact summable_zero
  have hNL := full_nonlinear_laplace_transform d A (by linarith) hcoef s f hfw hsum hsmall
  have hF := canonical_laplace_equals_actual c C q hc3 hC hq hc p z hpim
  change (∫ t,exponentialRayWeight s f t)=V z at hF
  rw [hF,causal_integral_eq_Ioi _ (exponentialRayWeight_causal s H hHcausal)] at hNL
  have hm0 := hmom p z hp hpi hsν' 0
  have hm1 := hmom p z hp hpi hsν' 1
  have hm2 := hmom p z hp hpi hsν' 2
  have hVD : HasDerivAt V (laplaceMoment U p z 1) z := by simpa only [laplaceMoment_zero] using hm0.2
  have he : (fun w=>laplaceMoment U p w 1)=ᶠ[nhds z] deriv V := by
    have hnear : ∀ᶠ w : ℂ in nhds z,ν'<(w*p).re := (Complex.continuous_re.comp (continuous_id.mul continuous_const)).continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hsν')
    filter_upwards [hnear] with w hw
    have h := (hmom p w hp hpi hw 0).2.deriv
    simpa only [laplaceMoment_zero] using h.symm
  have hVDD : HasDerivAt (deriv V) (laplaceMoment U p z 2) z := hm1.2.congr_of_eventuallyEq he.symm
  refine ⟨hVD.differentiableAt,hVDD.differentiableAt,?_⟩
  intro n
  rw [hVDD.deriv]
  let a := ((n:ℂ)^2-1)
  let W := fun t:ℝ=>rayLaplaceIntegrand U p z t
  let X := fun t:ℝ=>laplaceMomentIntegrand U p z 2 t
  let K := fun t:ℝ=>exponentialRayWeight s H t
  have hiW : IntegrableOn W (Ioi 0) := by
    have hu := hm0.1
    rw [laplaceMomentIntegrand_zero_function] at hu
    exact hu
  have hiX : IntegrableOn X (Ioi 0) := hm2.1
  have hiK : IntegrableOn K (Ioi 0) := hHw.1.integrableOn
  have hiWn := (wienerCoordinate n).integrable_comp hiW
  have hiXn := (wienerCoordinate n).integrable_comp hiX
  have hiKn := (wienerCoordinate n).integrable_comp hiK
  have hmodeI : (∫ t in Ioi (0:ℝ), X t n-a*W t n)=∫ t in Ioi (0:ℝ),K t n := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have h := hmode t ht.le n
    have hft := canonical_ray_field_actual c C q hc3 hC hq hc p hpim t ht.le
    have heW : W t=exponentialRayWeight s f t := by
      unfold W rayLaplaceIntegrand exponentialRayWeight
      change _=Complex.exp (-s*(t:ℂ)) • canonicalGermRay c C q hc3 hC hq hc p t
      rw [hft]
      congr 2
      unfold s
      ring
    have heX : X t=(-(t:ℂ)*p)^2 • W t := rfl
    change X t n-a*W t n=K t n
    rw [heX,heW]
    simp only [K,exponentialRayWeight,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
    change (-(t:ℂ)*p)^2*(Complex.exp (-s*(t:ℂ))*f t n)-a*(Complex.exp (-s*(t:ℂ))*f t n)=Complex.exp (-s*(t:ℂ))*H t n
    rw [show H t n=((p*(t:ℂ))^2-a)*f t n from h.symm]
    ring
  have he := integral_sub hiXn (hiWn.const_mul a)
  change (∫ t in Ioi (0:ℝ), X t n-a*W t n) =
    (∫ t in Ioi (0:ℝ), X t n) - (∫ t in Ioi (0:ℝ),a*W t n) at he
  rw [he,integral_const_mul] at hmodeI
  have h1 := (wienerCoordinate n).integral_comp_comm hiX
  have h2 := (wienerCoordinate n).integral_comp_comm hiW
  have h3 := (wienerCoordinate n).integral_comp_comm hiK
  change (∫ t in Ioi (0:ℝ),X t n)=(laplaceMoment U p z 2) n at h1
  change (∫ t in Ioi (0:ℝ),W t n)=V z n at h2
  change (∫ t in Ioi (0:ℝ),K t n)=(∫ t in Ioi (0:ℝ),K t) n at h3
  rw [h1,h2,h3,hNL] at hmodeI
  exact hmodeI

end KGActual
#print axioms KGActual.actual_laplace_inner_equation
