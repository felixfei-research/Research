import ASEPActualPalmMarkedHistoryCountDynkin
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedRealTimeClampMeasurable:Measurable (fun v:ℝ=>v.toNNReal):=by
  exact Measurable.subtype_mk (show Measurable (fun v:ℝ=>max v 0) from measurable_id.max measurable_const)

theorem actualPalmMarkedJointSupTimeEvalMeasurable (s:NNReal) (G:actualPalmMarkedSupClosure):
    Measurable (fun z:ActualPalmMarkedRealTimePath×ℝ=>(G.1 (actualPalmMarkedJointRegularization z.1 (s+z.2.toNNReal))).re):=by
  have hT:Measurable (fun z:ActualPalmMarkedRealTimePath×ℝ=>s+z.2.toNNReal):=measurable_const.add (actualPalmMarkedRealTimeClampMeasurable.comp measurable_snd)
  have hP:Measurable (fun z:ActualPalmMarkedRealTimePath×ℝ=>(z.1,s+z.2.toNNReal)):=measurable_fst.prodMk hT
  exact Complex.continuous_re.measurable.comp ((actualPalmMarkedSupObservableMeasurable G).comp (actualPalmMarkedJointRegularizationJointMeasurable.comp hP))

theorem actualPalmMarkedHistoryTruncCompensation (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (n:ℕ) (τ:Fin (n+1)→NNReal) (hτ:StrictMono τ) (d:NNReal)
    (A:Set (Fin (n+1)→ActualPalmMarkedState)) (hA:MeasurableSet A) (i:Fin 4) (m:ℕ):
    let s:=τ (Fin.last n)
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    let B:=(fun a:ActualPalmMarkedRealTimePath=>fun j=>actualPalmMarkedJointRegularization a (τ j)) ⁻¹' A
    (∫a in B,(∫v in 0..(d:ℝ),((actualPalmMarkedCountRateSup p i m).1 (actualPalmMarkedJointRegularization a (s+v.toNNReal))).re) ∂μ)=
    (∫a in B,((actualPalmMarkedCountTruncSup i m).1 (actualPalmMarkedJointRegularization a (s+d))).re ∂μ)-
    (∫a in B,((actualPalmMarkedCountTruncSup i m).1 (actualPalmMarkedJointRegularization a s)).re ∂μ):=by
  dsimp only
  let s:=τ (Fin.last n)
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let ν:=actualPalmMarkedFiniteGridLaw ρ hρ hρ1 p hp n τ hτ.monotone
  let B:=(fun a:ActualPalmMarkedRealTimePath=>fun j=>actualPalmMarkedJointRegularization a (τ j)) ⁻¹' A
  let κ:=Measure.map (fun h:Fin (n+1)→ActualPalmMarkedState=>h (Fin.last n)) (ν.restrict A)
  let F:=actualPalmMarkedCountTruncSup i m
  let G:=actualPalmMarkedCountRateSup p i m
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure ν:=actualPalmMarkedFiniteGridProbability ρ hρ hρ1 p hp n τ hτ.monotone
  haveI:IsFiniteMeasure κ:=by unfold κ;infer_instance
  have H:∀e:NNReal,∀Q:actualPalmMarkedSupClosure,(∀u,0≤(Q.1 u).re)→
      (∫a in B,(Q.1 (actualPalmMarkedJointRegularization a (s+e))).re ∂μ)=∫u,((actualPalmMarkedSupTime p hp (e:ℝ) Q).1 u).re ∂κ:=by
    intro e Q hQ
    change _=∫u,((actualPalmMarkedSupTime p hp (e:ℝ) Q).1 u).re ∂κ
    rw [actualPalmMarkedHistoryRegularizedSupExpectation ρ hρ hρ1 p hp hpos n τ hτ (s+e) (by dsimp [s]; exact le_add_of_nonneg_right (zero_le _)) A hA Q hQ]
    have he:((s+e:NNReal):ℝ)-(τ (Fin.last n):ℝ)=(e:ℝ):=by rw [NNReal.coe_add];dsimp [s];ring
    rw [he]
    unfold κ
    rw [integral_map (measurable_pi_apply _).aemeasurable (Complex.continuous_re.measurable.comp (actualPalmMarkedSupObservableMeasurable _)).stronglyMeasurable.aestronglyMeasurable]
  change (∫a in B,(∫v in 0..(d:ℝ),(G.1 (actualPalmMarkedJointRegularization a (s+v.toNNReal))).re) ∂μ)=
    (∫a in B,(F.1 (actualPalmMarkedJointRegularization a (s+d))).re ∂μ)-(∫a in B,(F.1 (actualPalmMarkedJointRegularization a s)).re ∂μ)
  rw [H d F (actualPalmMarkedCountTruncSupNonneg i m)]
  have h0:=H 0 F (actualPalmMarkedCountTruncSupNonneg i m)
  simp only [add_zero,NNReal.coe_zero] at h0
  rw [h0,actualPalmMarkedSupTimeNonneg p hp 0 le_rfl,actualPalmMarkedInfiniteSupZero,ContinuousLinearMap.one_apply]
  rw [←actualPalmMarkedCountTruncDynkinExpectation κ p hp i m (d:ℝ) d.2]
  let f:=fun a:ActualPalmMarkedRealTimePath=>fun v:ℝ=>(G.1 (actualPalmMarkedJointRegularization a (s+v.toNNReal))).re
  have hf:Measurable (Function.uncurry f):=actualPalmMarkedJointSupTimeEvalMeasurable s G
  have hd:0≤(d:ℝ):=d.2
  simp only [intervalIntegral.integral_of_le hd]
  haveI:IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) (d:ℝ))):=by infer_instance
  have hJ:Integrable (Function.uncurry f) ((μ.restrict B).prod (volume.restrict (Ioc (0:ℝ) (d:ℝ)))):=Integrable.of_bound
    hf.stronglyMeasurable.aestronglyMeasurable ‖G‖ (Eventually.of_forall fun z=>(Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) G.1 _))
  change (∫a in B,(∫v in Ioc (0:ℝ) (d:ℝ),f a v ∂volume) ∂μ)=_
  rw [integral_integral_swap hJ]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro v hv
  change (∫a in B,(G.1 (actualPalmMarkedJointRegularization a (s+v.toNNReal))).re ∂μ)=_
  rw [H v.toNNReal G (actualPalmMarkedCountRateSupNonneg p hp i m)]
  rw [Real.toNNReal_of_nonneg hv.1.le]
  rfl

#print axioms actualPalmMarkedRealTimeClampMeasurable
#print axioms actualPalmMarkedJointSupTimeEvalMeasurable
#print axioms actualPalmMarkedHistoryTruncCompensation
end
end ASEPTwoPin
