import KleinGordonSlitInverseBound

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 2500000

theorem analyticAt_wienerConvolution {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f g : X→Wiener} {x : X} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun z=>wienerConvolution (f z) (g z)) x := by
  have hb : AnalyticAt ℂ (fun z : Wiener × Wiener=>wienerConvolution z.1 z.2) (f x,g x) :=
    ContinuousLinearMap.analyticAt_bilinear (𝕜:=ℂ) (E:=Wiener) (F:=Wiener) (G:=Wiener) wienerConvolutionCLM (f x,g x)
  exact AnalyticAt.comp (g:=fun z : Wiener × Wiener=>wienerConvolution z.1 z.2) (f:=fun z=>(f z,g z)) (x:=x) hb (hf.prod hg)

theorem actual_kernel_analyticAt_inside (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (z : ℂ) (hz : ‖z‖<firstOddResonance) :
    AnalyticAt ℂ (analyticPhysicalDerivativeKernel c (diskExtendedBorel c C q hc3 hC hq hc)) z := by
  by_cases h0 : z=0
  · subst z;exact actual_physical_kernel_analyticAt_zero c C q hc3 hC hq hc
  · exact actual_physical_kernel_analyticAt_nonzero c C q hc3 hC hq hc z (Or.inr hz) h0

noncomputable def resonanceBase (R : ℝ) : ℂ := ((firstOddResonance-R/2:ℝ):ℂ)

noncomputable def slitKnownForcing (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (R : ℝ) (p : ℂ) : Wiener :=
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let K := analyticPhysicalDerivativeKernel c U
  let x0 := resonanceBase R
  let y := (3/4:ℂ)*p
  physicalCutoffForcing c C q hc3 hC hq hc (3/4) p+
    ∫ t : ℝ in 0..1,(x0-y) • wienerConvolution (U (complexSegment y x0 (t:ℂ)))
      (K (p-complexSegment y x0 (t:ℂ)))

theorem segment_norm_convex_bound (x y : ℂ) (t : ℝ) (ht : t∈Icc 0 1) (B : ℝ) (hx : ‖x‖≤B) (hy : ‖y‖≤B) :
    ‖complexSegment x y (t:ℂ)‖≤B := by
  rw [show complexSegment x y (t:ℂ)=((1-t:ℝ):ℂ)*x+(t:ℂ)*y by unfold complexSegment;push_cast;ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hy ht.1)).trans_eq (by ring)

theorem segment_norm_strict_bound (x y : ℂ) (t : ℝ) (ht : t∈Icc 0 1) (B : ℝ) (hx : ‖x‖<B) (hy : ‖y‖<B) :
    ‖complexSegment x y (t:ℂ)‖<B :=
  (segment_norm_convex_bound x y t ht (max ‖x‖ ‖y‖) (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt hx hy)

/-- For a small full disk about the first resonance, the two moving
interior segment inputs stay strictly before the first singular radius. -/
theorem slitKnownForcing_geometry (R : ℝ) (hR : 0<R) (hR1 : R<1/2)
    (p : ℂ) (hp : ‖p-(firstOddResonance:ℂ)‖<R) (t : ℝ) (ht : t∈Icc 0 1) :
    3/4*‖p‖<firstOddResonance ∧
      ‖complexSegment ((3/4:ℂ)*p) (resonanceBase R) (t:ℂ)‖<firstOddResonance ∧
      ‖p-complexSegment ((3/4:ℂ)*p) (resonanceBase R) (t:ℂ)‖<firstOddResonance := by
  have hμ := firstOddResonance_range
  have hμ0 : 0≤firstOddResonance := by linarith [hμ.1]
  have hpBound := norm_sub_norm_le p (firstOddResonance:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hμ0] at hpBound
  have hpUpper : ‖p‖<firstOddResonance+R := by linarith
  have ha : 3/4*‖p‖<firstOddResonance := by linarith
  have hx0 : ‖(resonanceBase R)‖<firstOddResonance := by
    rw [resonanceBase,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [hμ.1] : 0<firstOddResonance-R/2)]
    linarith
  have hy : ‖(3/4:ℂ)*p‖<firstOddResonance := by
    rw [norm_mul,show ‖(3/4:ℂ)‖=3/4 by norm_num [norm_div]]
    exact ha
  refine ⟨ha,segment_norm_strict_bound _ _ _ ht _ hy hx0,?_⟩
  rw [show p-complexSegment ((3/4:ℂ)*p) (resonanceBase R) (t:ℂ)=
      complexSegment (p-(3/4:ℂ)*p) (p-resonanceBase R) (t:ℂ) by unfold complexSegment;ring]
  apply segment_norm_strict_bound _ _ _ ht _
  · rw [show p-(3/4:ℂ)*p=(1/4:ℂ)*p by ring,norm_mul,show ‖(1/4:ℂ)‖=1/4 by norm_num [norm_div]]
    linarith [hμ.1]
  · have h := norm_add_le (p-(firstOddResonance:ℂ)) ((R/2:ℝ):ℂ)
    rw [show p-resonanceBase R=p-(firstOddResonance:ℂ)+((R/2:ℝ):ℂ) by unfold resonanceBase;push_cast;ring]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0<R/2)] at h
    linarith [hμ.1]

/-- The forcing including the segment from the fractional cut to the fixed
interior base is holomorphic through the genuine resonance. -/
theorem actual_slitKnownForcing_analytic (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (R : ℝ) (hR : 0<R) (hR1 : R<1/2) :
    AnalyticOnNhd ℂ (slitKnownForcing c C q hc3 hC hq hc R) (Metric.ball (firstOddResonance:ℂ) R) := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let K := analyticPhysicalDerivativeKernel c U
  let D := Metric.ball (firstOddResonance:ℂ) R
  let x0 := resonanceBase R
  let F : ℂ × ℂ → Wiener := fun z=>(x0-(3/4:ℂ)*z.1) •
    wienerConvolution (U (complexSegment ((3/4:ℂ)*z.1) x0 z.2)) (K (z.1-complexSegment ((3/4:ℂ)*z.1) x0 z.2))
  have hF : ∀ p∈D,∀ t∈Icc (0:ℝ) 1,AnalyticAt ℂ F (p,(t:ℂ)) := by
    intro p hp t ht
    have hp' : ‖p-(firstOddResonance:ℂ)‖<R := by simpa [D,Metric.mem_ball,dist_eq_norm] using hp
    obtain ⟨ha,hs,hk⟩ := slitKnownForcing_geometry R hR hR1 p hp' t ht
    have hfst : AnalyticAt ℂ (fun z : ℂ × ℂ=>z.1) (p,(t:ℂ)) := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
    have hsnd : AnalyticAt ℂ (fun z : ℂ × ℂ=>z.2) (p,(t:ℂ)) := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _
    have hyA : AnalyticAt ℂ (fun z : ℂ × ℂ=>(3/4:ℂ)*z.1) (p,(t:ℂ)) := analyticAt_const.mul hfst
    have hS : AnalyticAt ℂ (fun z : ℂ × ℂ=>complexSegment ((3/4:ℂ)*z.1) x0 z.2) (p,(t:ℂ)) := by
      unfold complexSegment
      exact hyA.add (hsnd.mul (analyticAt_const.sub hyA))
    have hA : AnalyticAt ℂ (fun z : ℂ × ℂ=>z.1-complexSegment ((3/4:ℂ)*z.1) x0 z.2) (p,(t:ℂ)) := hfst.sub hS
    have hU0 : AnalyticAt ℂ U (complexSegment ((3/4:ℂ)*p) x0 (t:ℂ)) :=
      actual_diskExtendedBorel_analyticAt_inside c C q hc3 hC hq hc _ hs
    have hK0 : AnalyticAt ℂ K (p-complexSegment ((3/4:ℂ)*p) x0 (t:ℂ)) :=
      actual_kernel_analyticAt_inside c C q hc3 hC hq hc _ hk
    have hU : AnalyticAt ℂ (fun z : ℂ × ℂ=>U (complexSegment ((3/4:ℂ)*z.1) x0 z.2)) (p,(t:ℂ)) :=
      AnalyticAt.comp (g:=U) (f:=fun z : ℂ × ℂ=>complexSegment ((3/4:ℂ)*z.1) x0 z.2) (x:=(p,(t:ℂ))) hU0 hS
    have hK : AnalyticAt ℂ (fun z : ℂ × ℂ=>K (z.1-complexSegment ((3/4:ℂ)*z.1) x0 z.2)) (p,(t:ℂ)) :=
      AnalyticAt.comp (g:=K) (f:=fun z : ℂ × ℂ=>z.1-complexSegment ((3/4:ℂ)*z.1) x0 z.2) (x:=(p,(t:ℂ))) hK0 hA
    have hscalar : AnalyticAt ℂ (fun z : ℂ × ℂ=>x0-(3/4:ℂ)*z.1) (p,(t:ℂ)) := analyticAt_const.sub hyA
    exact hscalar.smul (analyticAt_wienerConvolution hU hK)
  have hI := jointAnalytic_segment_integral_analytic D Metric.isOpen_ball F hF
  intro p hp
  have hp' : ‖p-(firstOddResonance:ℂ)‖<R := by simpa [D,Metric.mem_ball,dist_eq_norm] using hp
  have hgeom := slitKnownForcing_geometry R hR hR1 p hp' 0 ⟨le_rfl,zero_le_one⟩
  have hp0 : p≠0 := by
    intro hpz
    rw [hpz,zero_sub,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [firstOddResonance_range.1] : 0<firstOddResonance)] at hp'
    linarith [firstOddResonance_range.1]
  exact (actual_physicalCutoffForcing_analyticAt c C q hc3 hC hq hc (3/4) (by norm_num) p hp0 hgeom.1).add (hI p hp)

end KGActual
#print axioms KGActual.actual_slitKnownForcing_analytic
