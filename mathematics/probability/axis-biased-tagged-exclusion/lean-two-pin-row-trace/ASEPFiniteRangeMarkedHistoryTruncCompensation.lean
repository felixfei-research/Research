import ASEPFiniteRangeMarkedHistoryCountDynkin
import ASEPActualPalmMarkedHistoryTruncCompensation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedJointSupTimeEvalMeasurable (D:Finset Site) (s:NNReal) (G:asepFiniteRangeMarkedSupClosure D):
    Measurable (fun z:(ASEPFiniteRangeMarkedRealTimePath D)×ℝ=>(G.1 (asepFiniteRangeMarkedJointRegularization D z.1 (s+z.2.toNNReal))).re):=by
  have hT:Measurable (fun z:(ASEPFiniteRangeMarkedRealTimePath D)×ℝ=>s+z.2.toNNReal):=measurable_const.add (actualPalmMarkedRealTimeClampMeasurable.comp measurable_snd)
  have hP:Measurable (fun z:(ASEPFiniteRangeMarkedRealTimePath D)×ℝ=>(z.1,s+z.2.toNNReal)):=measurable_fst.prodMk hT
  exact Complex.continuous_re.measurable.comp ((asepFiniteRangeMarkedSupObservableMeasurable D G).comp ((asepFiniteRangeMarkedJointRegularizationJointMeasurable D).comp hP))

theorem asepFiniteRangeMarkedHistoryTruncCompensation (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
(n:ℕ) (τ:Fin (n+1)→NNReal) (hτ:StrictMono τ) (d:NNReal)
    (A:Set (Fin (n+1)→(ASEPFiniteRangeMarkedState D))) (hA:MeasurableSet A) (i:{z:Site // z∈D}) (m:ℕ):
    let s:=τ (Fin.last n)
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let B:=(fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun j=>asepFiniteRangeMarkedJointRegularization D a (τ j)) ⁻¹' A
    (∫a in B,(∫v in 0..(d:ℝ),((asepFiniteRangeMarkedCountRateSup D p i m).1 (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal))).re) ∂μ)=
    (∫a in B,((asepFiniteRangeMarkedCountTruncSup D i m).1 (asepFiniteRangeMarkedJointRegularization D a (s+d))).re ∂μ)-
    (∫a in B,((asepFiniteRangeMarkedCountTruncSup D i m).1 (asepFiniteRangeMarkedJointRegularization D a s)).re ∂μ):=by
  dsimp only
  let s:=τ (Fin.last n)
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let ν:=asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp n τ hτ.monotone
  let B:=(fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun j=>asepFiniteRangeMarkedJointRegularization D a (τ j)) ⁻¹' A
  let κ:=Measure.map (fun h:Fin (n+1)→(ASEPFiniteRangeMarkedState D)=>h (Fin.last n)) (ν.restrict A)
  let F:=asepFiniteRangeMarkedCountTruncSup D i m
  let G:=asepFiniteRangeMarkedCountRateSup D p i m
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure ν:=asepFiniteRangeMarkedFiniteGridProbability D ρ hρ hρ1 p hp n τ hτ.monotone
  haveI:IsFiniteMeasure κ:=by unfold κ;infer_instance
  have H:∀e:NNReal,∀Q:asepFiniteRangeMarkedSupClosure D,(∀u,0≤(Q.1 u).re)→
      (∫a in B,(Q.1 (asepFiniteRangeMarkedJointRegularization D a (s+e))).re ∂μ)=∫u,((asepFiniteRangeMarkedSupTime D p hp (e:ℝ) Q).1 u).re ∂κ:=by
    intro e Q hQ
    change _=∫u,((asepFiniteRangeMarkedSupTime D p hp (e:ℝ) Q).1 u).re ∂κ
    rw [asepFiniteRangeMarkedHistoryRegularizedSupExpectation D ρ hρ hρ1 p hp n τ hτ (s+e) (by dsimp [s]; exact le_add_of_nonneg_right (zero_le _)) A hA Q hQ]
    have he:((s+e:NNReal):ℝ)-(τ (Fin.last n):ℝ)=(e:ℝ):=by rw [NNReal.coe_add];dsimp [s];ring
    rw [he]
    unfold κ
    rw [integral_map (measurable_pi_apply (Fin.last n)).aemeasurable (Complex.continuous_re.measurable.comp (asepFiniteRangeMarkedSupObservableMeasurable D _)).stronglyMeasurable.aestronglyMeasurable]
  change (∫a in B,(∫v in 0..(d:ℝ),(G.1 (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal))).re) ∂μ)=
    (∫a in B,(F.1 (asepFiniteRangeMarkedJointRegularization D a (s+d))).re ∂μ)-(∫a in B,(F.1 (asepFiniteRangeMarkedJointRegularization D a s)).re ∂μ)
  rw [H d F (asepFiniteRangeMarkedCountTruncSupNonneg D i m)]
  have h0:=H 0 F (asepFiniteRangeMarkedCountTruncSupNonneg D i m)
  simp only [add_zero,NNReal.coe_zero] at h0
  rw [h0,asepFiniteRangeMarkedSupTimeNonneg D p hp 0 le_rfl,asepFiniteRangeMarkedInfiniteSupZero D,ContinuousLinearMap.one_apply]
  rw [←asepFiniteRangeMarkedCountTruncDynkinExpectation D κ p hp i m (d:ℝ) d.2]
  let f:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun v:ℝ=>(G.1 (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal))).re
  have hf:Measurable (Function.uncurry f):=asepFiniteRangeMarkedJointSupTimeEvalMeasurable D s G
  have hd:0≤(d:ℝ):=d.2
  simp only [intervalIntegral.integral_of_le hd]
  haveI:IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) (d:ℝ))):=by infer_instance
  have hJ:Integrable (Function.uncurry f) ((μ.restrict B).prod (volume.restrict (Ioc (0:ℝ) (d:ℝ)))):=Integrable.of_bound
    hf.stronglyMeasurable.aestronglyMeasurable ‖G‖ (Eventually.of_forall fun z=>(Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) G.1 _))
  change (∫a in B,(∫v in Ioc (0:ℝ) (d:ℝ),f a v ∂volume) ∂μ)=_
  rw [integral_integral_swap hJ]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro v hv
  change (∫a in B,(G.1 (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal))).re ∂μ)=_
  rw [H v.toNNReal G (asepFiniteRangeMarkedCountRateSupNonneg D p hp i m)]
  rw [Real.toNNReal_of_nonneg hv.1.le]
  rfl

#print axioms asepFiniteRangeMarkedJointSupTimeEvalMeasurable
#print axioms asepFiniteRangeMarkedHistoryTruncCompensation
end
end ASEPTwoPin
