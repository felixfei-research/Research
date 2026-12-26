import KleinGordonActualGermRay

open scoped ENNReal NNReal Convolution
open MeasureTheory Set Filter
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

/-- Every actual global causal fold uses an integrable Bochner integrand
at every finite nonnegative ray parameter. The global function itself is
not required to be integrable over the entire ray. -/
theorem global_rayFold_integrand_integrable (f : ℝ→Wiener) (hfc : Causal f)
    (hcont : ContinuousOn f (Ici 0)) (t : ℝ) (j : ℕ) :
    Integrable (fun s=>wienerConvolution (f s) (rayFold f j (t-s))) := by
  let g : ℝ→Wiener := (Icc 0 t).indicator f
  have hcont' : ContinuousOn f (Icc 0 t) := hcont.mono Icc_subset_Ici_self
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont'
  have hg : BoundedIntegrable g := by
    refine ⟨(integrable_indicator_iff measurableSet_Icc).2 hcont'.integrableOn_Icc,max B 0,le_max_right _ _,?_⟩
    intro s
    by_cases hs : s∈Icc 0 t
    · change ‖(Icc 0 t).indicator f s‖≤_
      rw [indicator_of_mem hs]
      exact (hB s hs).trans (le_max_left _ _)
    · change ‖(Icc 0 t).indicator f s‖≤_
      rw [indicator_of_notMem hs,norm_zero]
      exact le_max_right _ _
  have hgc : Causal g := by
    intro s hs
    exact indicator_of_notMem (show s∉Icc 0 t from fun z=>not_le_of_gt hs z.1) f
  have he : AgreeThrough f g t := by
    intro s hs
    by_cases h : s<0
    · rw [hfc s h,hgc s h]
    · exact (indicator_of_mem (show s∈Icc 0 t from ⟨le_of_not_gt h,hs⟩) f).symm
  have hfold := rayFold_agreeThrough f g t hfc hgc he j
  have hi : Integrable (fun s=>wienerConvolution (g s) (rayFold g j (t-s))) :=
    boundedIntegrable_convolution_exists wienerConvolutionCLM hg (rayFold_boundedIntegrable g hg j) t
  apply hi.congr
  apply Eventually.of_forall
  intro s
  dsimp only
  by_cases hs : s<0
  · rw [hfc s hs,hgc s hs,wienerConvolution_zero_left,wienerConvolution_zero_left]
  · by_cases hts : t-s<0
    · rw [rayFold_causal f hfc j _ hts,rayFold_causal g hgc j _ hts,
      wienerConvolution_zero_right,wienerConvolution_zero_right]
    · rw [he s (by linarith),hfold (t-s) (by linarith)]

/-- The actual normalized holomorphic germ extends along each fixed nonreal
direction as a global continuous, odd-mode, causal solution, with all fold
integrals well-defined and the complete nonlinear source absolutely summable.
No transverse complex analyticity or resonance endpoint is asserted. -/
theorem actual_germ_global_integrable_real_ray (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (p : ℂ) (hp : p.im≠0) :
    ∃ a : ℝ, 0<a ∧ ∃ f : ℝ→Wiener, Causal f ∧ RayOdd f ∧ ContinuousOn f (Ici 0) ∧
      (∀ t∈Icc 0 a, f t=p • (actualWienerSeries c).sum ((t:ℂ)*p)) ∧
      (∀ t : ℝ,0≤t→∀ j : ℕ,Integrable (fun s=>wienerConvolution (f s) (rayFold f j (t-s)))) ∧
      (∀ t : ℝ,0≤t→Summable (fun n=>‖shiftedOddCoefficient c n • rayFold f (n+3) t‖)) ∧
      ∀ t : ℝ,0≤t→∀ n : ℤ, ((p*(t:ℂ))^2-((n:ℂ)^2-1))*f t n=rayNonlinear (shiftedOddCoefficient c) f t n := by
  obtain ⟨a,ha,f,hfc,hfo,hcont,he,hs,hmode⟩ := actual_holomorphic_germ_global_real_ray c C q hc3 hC hq hc p hp
  exact ⟨a,ha,f,hfc,hfo,hcont,he,fun t _ j=>global_rayFold_integrand_integrable f hfc hcont t j,hs,hmode⟩

end KGActual
#print axioms KGActual.global_rayFold_integrand_integrable
#print axioms KGActual.actual_germ_global_integrable_real_ray
