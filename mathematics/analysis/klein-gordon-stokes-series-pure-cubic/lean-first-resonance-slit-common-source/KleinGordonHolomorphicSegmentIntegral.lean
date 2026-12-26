import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import KleinGordonActualPhysicalVolterraSplit

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1500000

/-- Holomorphic dependence of an actual fixed-parameter Bochner segment
integral, obtained by differentiation under the dominated integral. The
joint complex derivative is continuous on compact parameter products. -/
theorem jointAnalytic_segment_integral_analytic (D : Set ℂ) (hD : IsOpen D)
    (F : ℂ × ℂ → Wiener)
    (hF : ∀ p∈D,∀ t∈Icc (0:ℝ) 1,AnalyticAt ℂ F (p,(t:ℂ))) :
    AnalyticOnNhd ℂ (fun p=>∫ t : ℝ in 0..1,F (p,(t:ℂ))) D := by
  apply DifferentiableOn.analyticOnNhd _ hD
  intro p hp
  obtain ⟨R,hR,hRD⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds hp)
  let ε := R/2
  have hε : 0<ε := by dsimp [ε];positivity
  have hclosed : Metric.closedBall p ε⊆D := (Metric.closedBall_subset_ball (by dsimp [ε];linarith)).trans hRD
  let ν := volume.restrict (Ioc (0:ℝ) 1)
  let G : ℂ→ℝ→Wiener := fun z t=>F (z,(t:ℂ))
  let G' : ℂ→ℝ→Wiener := fun z t=>fderiv ℂ F (z,(t:ℂ)) (1,0)
  let S : Set (ℂ × ℝ) := Metric.closedBall p ε ×ˢ Icc 0 1
  have hC : ContinuousOn (fun x:ℂ × ℝ=>G x.1 x.2) S := by
    intro x hx
    have h := (hF x.1 (hclosed hx.1) x.2 hx.2).continuousAt
    have hm : ContinuousAt (fun x:ℂ × ℝ=>(x.1,(x.2:ℂ))) x := by fun_prop
    exact (ContinuousAt.comp (f:=fun x : ℂ × ℝ=>(x.1,(x.2:ℂ))) (g:=F) (x:=x) h hm).continuousWithinAt
  have hC' : ContinuousOn (fun x:ℂ × ℝ=>G' x.1 x.2) S := by
    intro x hx
    have h := (hF x.1 (hclosed hx.1) x.2 hx.2).fderiv.continuousAt
    have hm : ContinuousAt (fun x:ℂ × ℝ=>(x.1,(x.2:ℂ))) x := by fun_prop
    have hc : ContinuousAt (fun x:ℂ × ℝ=>fderiv ℂ F (x.1,(x.2:ℂ))) x := ContinuousAt.comp (f:=fun x : ℂ × ℝ=>(x.1,(x.2:ℂ))) (g:=fderiv ℂ F) (x:=x) h hm
    exact (hc.clm_apply continuousAt_const).continuousWithinAt
  have hcompact : IsCompact S := (isCompact_closedBall p ε).prod isCompact_Icc
  obtain ⟨M,hM⟩ := hcompact.exists_bound_of_continuousOn hC'
  have hGcont : ∀ z∈Metric.closedBall p ε,ContinuousOn (G z) (Icc 0 1) := by
    intro z hz
    exact hC.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht=>⟨hz,ht⟩)
  have hG'cont : ∀ z∈Metric.closedBall p ε,ContinuousOn (G' z) (Icc 0 1) := by
    intro z hz
    exact hC'.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht=>⟨hz,ht⟩)
  have hpball : p∈Metric.closedBall p ε := Metric.mem_closedBall_self hε.le
  have hmeas : ∀ᶠ z in nhds p,AEStronglyMeasurable (G z) ν := by
    have hev : ∀ᶠ z in nhds p,z∈Metric.closedBall p ε := Metric.closedBall_mem_nhds p hε
    exact hev.mono (fun z hz=>((hGcont z hz).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
  have hInt : Integrable (G p) ν := ((hGcont p hpball).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hmeas' : AEStronglyMeasurable (G' p) ν := ((hG'cont p hpball).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hbound : ∀ᵐ t ∂ν,∀ z∈Metric.ball p ε,‖G' z t‖≤M := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with t ht z hz
    exact hM (z,t) ⟨Metric.ball_subset_closedBall hz,Ioc_subset_Icc_self ht⟩
  have hMInt : Integrable (fun _ : ℝ=>M) ν := by
    letI : IsFiniteMeasure ν := ⟨by dsimp [ν];rw [Measure.restrict_apply_univ];exact measure_Ioc_lt_top⟩
    exact integrable_const M
  have hdiff : ∀ᵐ t ∂ν,∀ z∈Metric.ball p ε,HasDerivAt (fun w=>G w t) (G' z t) z := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with t ht z hz
    have h := (hF z (hclosed (Metric.ball_subset_closedBall hz)) t (Ioc_subset_Icc_self ht)).differentiableAt.hasFDerivAt
    exact h.comp_hasDerivAt z ((hasDerivAt_id z).prodMk (hasDerivAt_const z (t:ℂ)))
  obtain ⟨_,hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=ν) (F:=G) (F':=G') (bound:=fun _=>M)
    hε hmeas hInt hmeas' hbound hMInt hdiff
  have h : (fun z=>∫ t : ℝ in 0..1,F (z,(t:ℂ)))=(fun z=>∫ t,G z t ∂ν) := by
    funext z
    rw [intervalIntegral.integral_of_le zero_le_one]
  rw [h]
  exact hderiv.differentiableAt.differentiableWithinAt

end KGActual
#print axioms KGActual.jointAnalytic_segment_integral_analytic
