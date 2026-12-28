import ASEPActualPalmInvariantSupMeanAllTime
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmBoundedNormSquare (F:ActualPalmBoundedObservable):ActualPalmBoundedObservable:=
  actualPalmBoundedOf (fun η=>(‖F η‖^2:ℝ)) (‖F‖^2) (fun η=>by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm (by simp) F η) 2)

theorem actualPalmBoundedNormSquareDiff (F G:ActualPalmBoundedObservable):
    ‖actualPalmBoundedNormSquare F-actualPalmBoundedNormSquare G‖≤(‖F‖+‖G‖)*‖F-G‖:=by
  apply lp.norm_le_of_forall_le (by positivity)
  intro η
  change ‖((‖F η‖^2:ℝ):ℂ)-((‖G η‖^2:ℝ):ℂ)‖≤_
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have he:‖F η‖^2-‖G η‖^2=(‖F η‖-‖G η‖)*(‖F η‖+‖G η‖):=by ring
  rw [he,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have ha:|‖F η‖-‖G η‖|≤‖F-G‖:=
    (abs_norm_sub_norm_le _ _).trans (lp.norm_apply_le_norm (by simp) (F-G) η)
  have hb:‖F η‖+‖G η‖≤‖F‖+‖G‖:=add_le_add (lp.norm_apply_le_norm (by simp) F η) (lp.norm_apply_le_norm (by simp) G η)
  exact (mul_le_mul ha hb (by positivity) (norm_nonneg _)).trans_eq (mul_comm _ _)

theorem actualPalmBoundedNormSquareContinuous:Continuous actualPalmBoundedNormSquare:=by
  apply continuous_iff_continuousAt.mpr
  intro F
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  refine ⟨min 1 (ε/(2*‖F‖+1)),lt_min (by norm_num) (by positivity),?_⟩
  intro G hG
  rw [dist_eq_norm] at hG ⊢
  have h1:‖G-F‖<1:=hG.trans_le (min_le_left _ _)
  have h2:‖G-F‖<ε/(2*‖F‖+1):=hG.trans_le (min_le_right _ _)
  have h3:‖G‖≤‖G-F‖+‖F‖:=by simpa only [sub_add_cancel] using norm_add_le (G-F) F
  exact (actualPalmBoundedNormSquareDiff G F).trans_lt
    ((mul_le_mul_of_nonneg_right (by linarith :‖G‖+‖F‖≤2*‖F‖+1) (norm_nonneg (G-F))).trans_lt
      (by rw [mul_comm];exact (lt_div_iff₀ (by positivity)).mp h2))

theorem actualPalmBoundedNormSquareCylinder (F:ActualPalmBoundedObservable) (hF:F∈actualPalmCylinderSubmodule):
    actualPalmBoundedNormSquare F∈actualPalmCylinderSubmodule:=by
  obtain ⟨V,hV⟩:=hF
  refine ⟨V,?_⟩
  intro η ξ h
  change ((‖F η‖^2:ℝ):ℂ)=((‖F ξ‖^2:ℝ):ℂ)
  rw [hV η ξ h]

def actualPalmSupNormSquare (F:actualPalmCylinderSupClosure):actualPalmCylinderSupClosure:=
  ⟨actualPalmBoundedNormSquare F,by
    have hFc:(F:ActualPalmBoundedObservable)∈closure (↑actualPalmCylinderSubmodule:Set ActualPalmBoundedObservable):=by
      simpa only [actualPalmCylinderSupClosure,Submodule.topologicalClosure_coe] using F.property
    exact closure_minimal (fun G hG=>show actualPalmBoundedNormSquare G∈actualPalmCylinderSupClosure from actualPalmCylinderSubmodule.le_topologicalClosure (actualPalmBoundedNormSquareCylinder G hG))
      (actualPalmCylinderSubmodule.isClosed_topologicalClosure.preimage actualPalmBoundedNormSquareContinuous) hFc⟩

theorem actualPalmSupNormSquareContinuous:Continuous actualPalmSupNormSquare:=
  (actualPalmBoundedNormSquareContinuous.comp continuous_subtype_val).subtype_mk _

#print axioms actualPalmBoundedNormSquareDiff
#print axioms actualPalmSupNormSquareContinuous
end
end ASEPTwoPin
