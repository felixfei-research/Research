import KleinGordonPrimitiveArcIdentity

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1800000

/-- Exact real change of variables identifies the genuine holomorphic
truncated primitive with the finite portion of its directional Laplace
integral. -/
theorem actual_truncated_ray_scaling (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (p z : ℂ) (hp : p.im≠0) (T : ℝ) (hT : 0<T) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    truncatedBorelLaplace U z ((T:ℂ)*p)=∫ t in 0..T,rayLaplaceIntegrand U p z t := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let g := rayLaplaceIntegrand U p z
  have hgc : ContinuousOn g (Icc 0 T) := by
    intro t ht
    have hdom : ((t:ℂ)*p)∈FirstOpenDomain := by
      by_cases h0 : t=0
      · subst t;right;simp;linarith [firstOddResonance_range.1]
      · left
        rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
        exact mul_ne_zero h0 hp
    have hU : ContinuousAt U ((t:ℂ)*p) :=
      (diskExtendedBorel_analyticAt_domain c C q hc3 hC hq hc _ hdom).continuousAt
    have hpC : Continuous (fun t:ℝ=>(t:ℂ)*p) := Complex.continuous_ofReal.mul continuous_const
    have hUc : ContinuousAt (fun t:ℝ=>U ((t:ℂ)*p)) t :=
      ContinuousAt.comp (f:=fun t:ℝ=>(t:ℂ)*p) (g:=U) (x:=t) hU hpC.continuousAt
    have hE : Continuous (fun t:ℝ=>Complex.exp (-z*((t:ℂ)*p))) := Complex.continuous_exp.comp (continuous_const.mul hpC)
    exact (hE.continuousAt.smul (continuousAt_const.smul hUc)).continuousWithinAt
  let h : ℝ→ℝ := fun t=>T*t
  have hh (t : ℝ) (ht : t∈uIcc (0:ℝ) 1) : HasDerivAt h T t := by
    simpa [h] using (hasDerivAt_id t).const_mul T
  have hm : h '' uIcc 0 1⊆Icc 0 T := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := hx
    rw [uIcc_of_le zero_le_one] at ht
    exact ⟨mul_nonneg hT.le ht.1,by dsimp [h];nlinarith [mul_le_mul_of_nonneg_left ht.2 hT.le]⟩
  have he := intervalIntegral.integral_comp_smul_deriv' (g:=g) hh continuousOn_const (hgc.mono hm)
  have he' : (∫ t in 0..1,T • g (T*t))=∫ t in 0..T,g t := by simpa [h] using he
  change truncatedBorelLaplace U z ((T:ℂ)*p)=_
  rw [←he']
  unfold truncatedBorelLaplace
  apply intervalIntegral.integral_congr
  intro t _
  change ((T:ℂ)*p) • (Complex.exp (-z*((t:ℂ)*((T:ℂ)*p))) • U ((t:ℂ)*((T:ℂ)*p))) = T • (Complex.exp (-z*(((T*t:ℝ):ℂ)*p)) • (p • U (((T*t:ℝ):ℂ)*p)))
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
  push_cast
  rw [show (t:ℂ)*((T:ℂ)*p)=((T:ℂ)*(t:ℂ))*p by ring]
  simp only [smul_smul]
  congr 1
  ac_rfl

theorem actual_laplace_truncation_plus_tail (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (p z : ℂ) (hp : p.im≠0) (T : ℝ) (hT : 0<T)
    (hi : IntegrableOn (rayLaplaceIntegrand (diskExtendedBorel c C q hc3 hC hq hc) p z) (Ioi (0:ℝ))) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    actualBorelLaplaceRay U p z=truncatedBorelLaplace U z ((T:ℂ)*p)+∫ t in Ioi T,rayLaplaceIntegrand U p z t := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let f := rayLaplaceIntegrand U p z
  have he : Ioi (0:ℝ)=Ioc 0 T ∪ Ioi T := by
    ext t;constructor
    · intro ht
      by_cases h : t≤T
      · exact Or.inl ⟨ht,h⟩
      · exact Or.inr (lt_of_not_ge h)
    · intro ht
      rcases ht with h|h
      · exact h.1
      · exact hT.trans h
  have hdis : Disjoint (Ioc (0:ℝ) T) (Ioi T) := by
    rw [Set.disjoint_left]
    intro t ht ht'
    exact (not_lt_of_ge ht.2) ht'
  have h1 : IntegrableOn f (Ioc 0 T) := hi.mono_set (fun t ht=>ht.1)
  have h2 : IntegrableOn f (Ioi T) := hi.mono_set (fun t ht=>hT.trans ht)
  change (∫ t in Ioi (0:ℝ),f t)=_
  rw [he,setIntegral_union hdis measurableSet_Ioi h1 h2]
  rw [←intervalIntegral.integral_of_le hT.le,←actual_truncated_ray_scaling c C q hc3 hC hq hc p z hp T hT]

end KGActual
#print axioms KGActual.actual_truncated_ray_scaling
#print axioms KGActual.actual_laplace_truncation_plus_tail
