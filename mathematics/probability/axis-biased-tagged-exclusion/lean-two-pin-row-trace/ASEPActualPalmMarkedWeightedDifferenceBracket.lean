import ASEPActualPalmMarkedEnvMartingaleLimitSub
import ASEPActualPalmWeightedRawTagArrowSub
import ASEPActualPalmMarkedWeightedCompletedBracketScalingL1
import ASEPActualPalmMarkedCrossBracketPolarization
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualPalmMarkedWeightedDifferenceBracket (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k l:Fin 2)
    (V W:ℕ→Finset Site) (g h:ℕ→Finset Site→ℂ)
    (hg:∀n B,¬B⊆V n→g n B=0) (hh:∀n B,¬B⊆W n→h n B=0)
    (hRg:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (hRh:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (W n) (h n) η).im=0)
    (u v:ActualPalmArrowL2)
    (hu:Tendsto (fun n=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p (V n) (g n) (hg n))) atTop (𝓝 u))
    (hv:Tendsto (fun n=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p (W n) (h n) (hh n))) atTop (𝓝 v))
    (M N:NNReal→ActualPalmMarkedRealTimePath→ℝ)
    (hM:∀t,∃hM:MemLp (M t) 2 (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp),
      Tendsto (fun n=>actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos (V n) (g n) t) atTop (𝓝 (hM.toLp _)))
    (hN:∀t,∃hN:MemLp (N t) 2 (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp),
      Tendsto (fun n=>actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos (W n) (h n) t) atTop (𝓝 (hN.toLp _)))
    (hMad:∀t,@StronglyMeasurable _ _ _ (actualPalmMarkedNaturalPast t) (M t))
    (hNad:∀t,@StronglyMeasurable _ _ _ (actualPalmMarkedNaturalPast t) (N t)):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    let X:=fun t a=>actualPalmMarkedAxisRawMartingale p k t a+M t a
    let Y:=fun t a=>actualPalmMarkedAxisRawMartingale p l t a+N t a
    let c:=‖(actualPalmRawTagArrowField ρ p k+u)-(actualPalmRawTagArrowField ρ p l+v)‖^2
    ∃B:NNReal→ActualPalmMarkedRealTimePath→ℝ,
      (∀t,@StronglyMeasurable _ _ _ (actualPalmMarkedNaturalPast t) (B t))∧
      actualPalmMarkedNaturalMartingaleProperty μ (fun t a=>(X t a-Y t a)^2-B t a)∧
      (∀ᵐa∂μ,B 0 a=0∧Continuous (fun t=>B t a)∧Monotone (fun t=>B t a))∧
      ∀S:NNReal,∀ε:ℝ,0<ε→Tendsto (fun T:ℝ=>μ {a|∃s:NNReal,s≤S∧ε < |T⁻¹*B (T*(s:ℝ)).toNNReal a-c*(s:ℝ)| }) atTop (𝓝 0):=by
  intro μ X Y c
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let A:=fun n=>V n∪W n
  let f:=fun n B=>g n B-h n B
  let hf:=fun n=>actualPalmCylinderUnionSubSupport (V n) (W n) (g n) (h n) (hg n) (hh n)
  have hRf:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (A n) (f n) η).im=0:=by
    intro n η
    change (actualCylinderEval ρ _ (V n∪W n) (fun B=>g n B-h n B) η).im=0
    rw [congrFun (actualPalmCylinderUnionSubEval ρ _ (V n) (W n) (g n) (h n) (hg n) (hh n)) η,
      Pi.sub_apply,Complex.sub_im,hRg,hRh,sub_self]
  let G:=actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos
  have hEq (n:ℕ):actualPalmMarkedCylinderGraphVector ρ p (A n) (f n) (hf n)=
      actualPalmMarkedCylinderGraphVector ρ p (V n) (g n) (hg n)-actualPalmMarkedCylinderGraphVector ρ p (W n) (h n) (hh n):=by
    apply Subtype.ext
    change (actualPalmCylinderLp (A n) (f n) (hf n),actualPalmCylinderGeneratorLp ρ p (A n) (f n) (hf n))=_
    rw [actualPalmCylinderUnionSubLp (V n) (W n) (g n) (h n) (hg n) (hh n),
      actualPalmCylinderUnionSubGeneratorLp ρ hρ hρ1 p (V n) (W n) (g n) (h n) (hg n) (hh n)]
    rfl
  have hU:Tendsto (fun n=>G (actualPalmMarkedCylinderGraphVector ρ p (A n) (f n) (hf n))) atTop (𝓝 (u-v)):=by
    simp_rw [hEq,map_sub]
    exact hu.sub hv
  let w:=actualPalmMarkedAxisJumpWeight k-actualPalmMarkedAxisJumpWeight l
  obtain ⟨r,rB,hr,hrB,hD,hMart,hBmart,hBpath,hL,hMpath,hBL⟩:=
    actualPalmMarkedWeightedCompletedCorrectedBracketMartingale ρ hρ hρ1 p hp hpos w A f hf hRf (u-v) hU
  let D:=actualPalmMarkedCompletedEnvMartingale ρ p A f r
  let B:=actualPalmMarkedWeightedCompletedCorrectedBracket ρ p w A f rB
  have hE (t:NNReal):D t=ᵐ[μ]fun a=>M t a-N t a:=
    actualPalmMarkedEnvMartingaleLimitSub ρ hρ hρ1 p hp hpos V W g h hg hh M N D t
      (hM t).choose (hN t).choose (hL t).choose (hM t).choose_spec (hN t).choose_spec (hL t).choose_spec
  have hCorr (t:NNReal):(fun a=>(actualPalmMarkedWeightedRawMartingale p w t a+D t a)^2-B t a)=ᵐ[μ]
      fun a=>(X t a-Y t a)^2-B t a:=by
    filter_upwards [hE t] with a ha
    unfold w X Y
    rw [actualPalmMarkedWeightedRawSub,actualPalmMarkedWeightedRawAxis,actualPalmMarkedWeightedRawAxis,ha]
    ring
  have hBad:=actualPalmMarkedWeightedCompletedCorrectedBracketAdapted ρ p w A f rB
  have hXa (t:NNReal):@StronglyMeasurable _ ℝ _ (actualPalmMarkedNaturalPast t) (X t):=by
    let F:=fun i:Fin 4=>fun a=>(actualPalmMarkedAxisJumpWeight k i)*actualPalmMarkedCompensatedCount p i t a
    have H (S:Finset (Fin 4)):@StronglyMeasurable _ ℝ _ (actualPalmMarkedNaturalPast t) (fun a=>∑i∈S,F i a):=by
      induction S using Finset.induction_on with
      | empty=>simpa only [Finset.sum_empty] using (stronglyMeasurable_const:@StronglyMeasurable _ ℝ _ (actualPalmMarkedNaturalPast t) (fun _:ActualPalmMarkedRealTimePath=>(0:ℝ)))
      | insert i S hi IH=>simp_rw [Finset.sum_insert hi];exact (stronglyMeasurable_const.mul (actualPalmMarkedCompensatedCountAdapted p i t)).add IH
    exact (H Finset.univ).add (hMad t)
  have hYa (t:NNReal):@StronglyMeasurable _ ℝ _ (actualPalmMarkedNaturalPast t) (Y t):=by
    let F:=fun i:Fin 4=>fun a=>(actualPalmMarkedAxisJumpWeight l i)*actualPalmMarkedCompensatedCount p i t a
    have H (S:Finset (Fin 4)):@StronglyMeasurable _ ℝ _ (actualPalmMarkedNaturalPast t) (fun a=>∑i∈S,F i a):=by
      induction S using Finset.induction_on with
      | empty=>simpa only [Finset.sum_empty] using (stronglyMeasurable_const:@StronglyMeasurable _ ℝ _ (actualPalmMarkedNaturalPast t) (fun _:ActualPalmMarkedRealTimePath=>(0:ℝ)))
      | insert i S hi IH=>simp_rw [Finset.sum_insert hi];exact (stronglyMeasurable_const.mul (actualPalmMarkedCompensatedCountAdapted p i t)).add IH
    exact (H Finset.univ).add (hNad t)
  have hSquare:=actualPalmMarkedNaturalMartingaleCongrAE μ _ _ hBmart
    (fun t=>(((hXa t).sub (hYa t)).pow 2).sub (hBad t)) hCorr
  refine ⟨B,hBad,hSquare,hBpath,?_⟩
  have hScale:=actualPalmMarkedWeightedCompletedBracketScalingL1 ρ hρ hρ1 p hp hpos w A f hf hRf (u-v) hU B hBL
  have he:actualPalmWeightedRawTagArrowField ρ p w+(u-v)=
      (actualPalmRawTagArrowField ρ p k+u)-(actualPalmRawTagArrowField ρ p l+v):=by
    unfold w
    rw [actualPalmWeightedRawTagArrowSub,actualPalmWeightedRawTagArrowAxis,actualPalmWeightedRawTagArrowAxis]
    abel
  rw [he] at hScale
  exact actualPalmBracketUniformScalingInProbability μ B c (sq_nonneg _) (hBpath.mono fun a ha=>⟨ha.1,ha.2.2⟩)
    (fun t=>memLp_one_iff_integrable.mp (hBL t).choose) hScale

#print axioms actualPalmMarkedWeightedDifferenceBracket
end
end ASEPTwoPin
