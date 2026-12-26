import KleinGordonLaplaceNonlinearTransform

open scoped ENNReal NNReal
open Set Filter MeasureTheory
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1500000

theorem causal_integral_eq_Ioi (f : ℝ→Wiener) (hf : Causal f) :
    (∫ t,f t)=∫ t in Ioi (0:ℝ),f t := by
  symm
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  have h : ∀ᵐ t : ℝ ∂volume,t≠0 := by
    simpa using ((Set.countable_singleton (0:ℝ)).ae_notMem volume)
  filter_upwards [h] with t ht hn
  exact hf t (lt_of_le_of_ne (le_of_not_gt hn) ht)

theorem causal_integrable_of_Ioi (f : ℝ→Wiener) (hf : Causal f) (hi : IntegrableOn f (Ioi 0)) :
    Integrable f := by
  refine ((integrable_indicator_iff measurableSet_Ioi).2 hi).congr ?_
  have h : ∀ᵐ t : ℝ ∂volume,t≠0 := by
    simpa using ((Set.countable_singleton (0:ℝ)).ae_notMem volume)
  filter_upwards [h] with t ht
  by_cases hp : 0<t
  · rw [indicator_of_mem (show t∈Ioi (0:ℝ) from hp)]
  · rw [indicator_of_notMem (show t∉Ioi (0:ℝ) from hp),hf t (lt_of_le_of_ne (le_of_not_gt hp) ht)]

theorem causal_norm_integral_eq_Ioi (f : ℝ→Wiener) (hf : Causal f) :
    (∫ t,‖f t‖)=∫ t in Ioi (0:ℝ),‖f t‖ := by
  symm
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  have h : ∀ᵐ t : ℝ ∂volume,t≠0 := by
    simpa using ((Set.countable_singleton (0:ℝ)).ae_notMem volume)
  filter_upwards [h] with t ht hn
  rw [hf t (lt_of_le_of_ne (le_of_not_gt hn) ht),norm_zero]

theorem causal_exp_weight_integrable (f : ℝ→Wiener) (hfc : Causal f) (hcont : ContinuousOn f (Ici 0))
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
    · exact hcont.mono (fun x ht=>show x∈Ici (0:ℝ) from (show 0<x from ht).le)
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


theorem canonical_ray_field_actual (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (p : ℂ) (hp : p.im≠0) (t : ℝ) (ht : 0≤t) :
    canonicalGermRay c C q hc3 hC hq hc p t=p • diskExtendedBorel c C q hc3 hC hq hc ((t:ℂ)*p) := by
  have h := complexBorelContinuation_matches_ray c C q hc3 hC hq hc p hp t ht
  by_cases h0 : t=0
  · subst t
    simpa [diskExtendedBorel,complexBorelContinuation,diskRayGood] using h
  · have him : (((t:ℂ)*p):ℂ).im≠0 := by
      rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      exact mul_ne_zero h0 hp
    rw [←diskExtendedBorel_nonreal c C q hc3 hC hq hc _ him] at h
    exact h

theorem canonical_ray_source_actual (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (p : ℂ) (hp : p.im≠0) (t : ℝ) (ht : 0<t) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    rayNonlinear (shiftedOddCoefficient c) (canonicalGermRay c C q hc3 hC hq hc p) t=
      p • nonlinearAnalyticSource c U ((t:ℂ)*p) := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let f := canonicalGermRay c C q hc3 hC hq hc p
  have hfc := (canonicalGermRay_spec c C q hc3 hC hq hc p hp).1
  have htIm : (((t:ℂ)*p):ℂ).im≠0 := by
    rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact mul_ne_zero ht.ne' hp
  have hG := actual_extended_nonreal_integral_equation c C q hc3 hC hq hc ((t:ℂ)*p) htIm
  exact actual_ray_source_matches_complex c U p f t hfc
    (fun s hs=>canonical_ray_field_actual c C q hc3 hC hq hc p hp s hs.1) t ⟨ht.le,le_rfl⟩ hG.2.1

theorem canonical_laplace_equals_actual (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (p z : ℂ) (hp : p.im≠0) :
    (∫ t,exponentialRayWeight (z*p) (canonicalGermRay c C q hc3 hC hq hc p) t)=
      actualBorelLaplaceRay (diskExtendedBorel c C q hc3 hC hq hc) p z := by
  let f := canonicalGermRay c C q hc3 hC hq hc p
  rw [causal_integral_eq_Ioi _ (exponentialRayWeight_causal _ f (canonicalGermRay_spec c C q hc3 hC hq hc p hp).1)]
  unfold actualBorelLaplaceRay
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change exponentialRayWeight (z*p) f t=rayLaplaceIntegrand _ p z t
  unfold exponentialRayWeight rayLaplaceIntegrand
  unfold f
  rw [canonical_ray_field_actual c C q hc3 hC hq hc p hp t ht.le]
  congr 2
  ring

end KGActual
#print axioms KGActual.causal_exp_weight_integrable
#print axioms KGActual.canonical_ray_source_actual
#print axioms KGActual.canonical_laplace_equals_actual
