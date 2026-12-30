import ASEPGenericTorusCharacterAlgebra
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory
namespace ASEPTwoPin
noncomputable section
local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩
set_option maxHeartbeats 5000000
theorem asepGenericTorusContinuousIntegrable {I:Type*} [Fintype I] (μ:Measure (I→Circle)) [IsFiniteMeasure μ] (f:C(I→Circle,ℂ)):Integrable f μ:=by
  apply Integrable.of_bound f.continuous.measurable.aestronglyMeasurable ‖f‖
  exact Eventually.of_forall fun x=>ContinuousMap.norm_coe_le_norm f x
theorem asepGenericTorusWeak {I α:Type*} [Fintype I] (l:Filter α) (μ:α→Measure (I→Circle)) (ν:Measure (I→Circle))
    [∀n,IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (h:∀k:I→ℤ,Tendsto (fun n=>∫x,asepTorusCharacter k x ∂μ n) l (𝓝 (∫x,asepTorusCharacter k x ∂ν)))
    (f:C(I→Circle,ℂ)):Tendsto (fun n=>∫x,f x ∂μ n) l (𝓝 (∫x,f x ∂ν)):=by
  have H(g:C(I→Circle,ℂ))(hg:g∈asepTorusCharacterSpan I):Tendsto (fun n=>∫x,g x ∂μ n) l (𝓝 (∫x,g x ∂ν)):=by
    induction hg using Submodule.span_induction with
    | mem g hg=>obtain ⟨k,rfl⟩:=hg;exact h k
    | zero=>simpa using (tendsto_const_nhds (x:=(0:ℂ)) : Tendsto (fun _ : α=>(0:ℂ)) l (𝓝 0))
    | add g j hg hj ihg ihj=>
      simp only [ContinuousMap.add_apply,integral_add (asepGenericTorusContinuousIntegrable _ g) (asepGenericTorusContinuousIntegrable _ j)]
      exact ihg.add ihj
    | smul c g hg ih=>
      simp only [ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul]
      exact ih.const_mul c
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨g,hg,hclose⟩:=asepTorusCharacterApprox I f (ε/3) (by positivity)
  have bound(ξ:Measure (I→Circle))[IsProbabilityMeasure ξ]:
      ‖(∫x,f x ∂ξ)-(∫x,g x ∂ξ)‖≤‖f-g‖:=by
    rw [←integral_sub (asepGenericTorusContinuousIntegrable _ f) (asepGenericTorusContinuousIntegrable _ g)]
    have HH:=norm_integral_le_of_norm_le_const (μ:=ξ) (f:=fun x=>f x-g x) (Eventually.of_forall fun x=>ContinuousMap.norm_coe_le_norm (f-g) x)
    simpa using HH
  filter_upwards [(Metric.tendsto_nhds.mp (H g hg)) (ε/3) (by positivity)] with n hn
  rw [dist_eq_norm] at hn ⊢
  calc
    _≤‖(∫x,f x ∂μ n)-(∫x,g x ∂μ n)‖+‖(∫x,g x ∂μ n)-(∫x,g x ∂ν)‖+‖(∫x,g x ∂ν)-(∫x,f x ∂ν)‖:=by
      have he:(∫x,f x ∂μ n)-(∫x,f x ∂ν)=((∫x,f x ∂μ n)-(∫x,g x ∂μ n))+((∫x,g x ∂μ n)-(∫x,g x ∂ν))+((∫x,g x ∂ν)-(∫x,f x ∂ν)):=by ring
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _<ε:=by
      have h1:=bound (μ n)
      have h2:=bound ν
      rw [norm_sub_rev] at h2
      linarith
#print axioms asepGenericTorusContinuousIntegrable
#print axioms asepGenericTorusWeak
end
end ASEPTwoPin
