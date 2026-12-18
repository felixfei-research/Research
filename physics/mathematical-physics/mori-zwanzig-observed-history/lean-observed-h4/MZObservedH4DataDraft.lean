import MZObservedH4ConverseDraft
open MeasureTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "L2" => MeasureTheory.Lp E 2 (volume : Measure ℝ)

omit [DecidableEq I] in
theorem feedback_continuous_window_Lp (f : ℝ → E) (hf : Continuous f) (T : ℝ) :
    ∃ p : L2, Causal p ∧ (p : ℝ → E)=ᵐ[volume.restrict (Ioc 0 T)] f := by
  let F := (Ioc (0:ℝ) T).indicator f
  have hM : MemLp F 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm
      (hf.stronglyMeasurable.indicator measurableSet_Ioc).aestronglyMeasurable).mpr
    have he : (fun s=>‖F s‖^2)=(Ioc (0:ℝ) T).indicator (fun s=>‖f s‖^2) := by
      funext s
      by_cases hs : s∈Ioc (0:ℝ) T <;> simp [F,hs]
    rw [he,integrable_indicator_iff measurableSet_Ioc]
    exact (((hf.norm.pow 2).locallyIntegrable (μ:=volume)).integrableOn_isCompact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  let p := hM.toLp F
  refine ⟨p,?_,?_⟩
  · filter_upwards [hM.coeFn_toLp] with s hs hneg
    rw [hs,show F s=0 from indicator_of_notMem
      (show s∉Ioc (0:ℝ) T from fun hm=> (not_lt_of_ge hneg.le) hm.1) f]
  · filter_upwards [hM.coeFn_toLp.filter_mono (ae_mono Measure.restrict_le_self),
       ae_restrict_mem measurableSet_Ioc] with s hs hmem
    exact hs.trans (indicator_of_mem hmem f)

theorem feedback_primitive_H4_input
    (p₀ : E) (ρ T : ℝ) (u : ℝ → E) (hu : Continuous u) (d F : L2)
    (hd : ∀ t∈Icc 0 T, u t=primitive (d : ℝ → E) t)
    (hF : (F : ℝ → E)=ᵐ[volume.restrict (Ioc 0 T)]
      (fun s=>p₀+(ρ:ℂ) • u s-d s)) :
    ∀ t∈Icc 0 T, primitive (F : ℝ → E) t=t • p₀+(ρ:ℂ) • primitive u t-u t := by
  intro t ht
  rw [feedback_primitive_congr_window hF ht]
  change primitive (((fun _=>p₀)+(ρ:ℂ) • u)-(d : ℝ → E)) t=_
  have hu' : Continuous ((fun _ : ℝ=>p₀)+(ρ:ℂ) • u) := by
    change Continuous (fun s=>p₀+(ρ:ℂ) • u s)
    exact continuous_const.add (hu.const_smul (ρ:ℂ))
  rw [feedback_primitive_sub_loc _ _ hu'.locallyIntegrable (feedback_lp_locally_integrable d),
    feedback_primitive_add_loc _ _ continuous_const.locallyIntegrable (hu.locallyIntegrable.smul _),
    feedback_primitive_const_smul,←hd t ht]
  simp [primitive,intervalIntegral.integral_const]

omit [DecidableEq I] in
theorem observed_ambient_window_data
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (ρ T : ℝ) (a : H) :
    let p := J.toContinuousLinearMap.adjoint
    let u := fun t=>p (primitive (feedbackOrbit U a) t)
    ∃ d F : L2, Continuous u ∧ (∀ t, HasDerivAt u (p (feedbackOrbit U a t)) t) ∧
      (∀ t∈Icc 0 T, u t=primitive (d : ℝ → E) t) ∧
      ((F : ℝ → E)=ᵐ[volume.restrict (Ioc 0 T)] (fun s=>p a+(ρ:ℂ) • u s-d s)) := by
  let p := J.toContinuousLinearMap.adjoint
  let x := feedbackOrbit U a
  let u := fun t=>p (primitive x t)
  let w := fun t=>p (x t)
  have hx := feedbackOrbit_continuous U hU a
  have huc : Continuous u := p.continuous.comp (locallyIntegrable_continuous_primitive _ hx.locallyIntegrable)
  have hwc : Continuous w := p.continuous.comp hx
  have hfc : Continuous (fun t=>p a+(ρ:ℂ) • u t-w t) :=
    (continuous_const.add (huc.const_smul _)).sub hwc
  obtain ⟨d,_,hd⟩ := feedback_continuous_window_Lp w hwc T
  obtain ⟨F,_,hF⟩ := feedback_continuous_window_Lp _ hfc T
  refine ⟨d,F,huc,?_,?_,?_⟩
  · intro t
    exact (p.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (continuous_primitive_deriv x hx t)
  · intro t ht
    change p (primitive x t)=primitive (d : ℝ → E) t
    rw [←feedback_primitive_CLM p x hx.locallyIntegrable]
    exact feedback_primitive_congr_window hd.symm ht
  · filter_upwards [hF,hd] with t h₁ h₂
    simpa only [h₂] using h₁

#print axioms feedback_primitive_H4_input
#print axioms observed_ambient_window_data
end MZResidue
