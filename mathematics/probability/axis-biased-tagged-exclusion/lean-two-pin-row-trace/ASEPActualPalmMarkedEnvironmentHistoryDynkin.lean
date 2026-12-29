import ASEPActualPalmMarkedHistorySignedExpectation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedEnvCylinderDynkinExpectation (μ:Measure ActualPalmMarkedState) [IsFiniteMeasure μ]
    (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (t:ℝ) (ht:0≤t):
    let F:=actualPalmMarkedEnvCylinder ρ V g
    let G:=actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)
    (∫v in 0..t,∫u,((actualPalmMarkedSupTime p hp v G).1 u).re ∂μ)=
      (∫u,((actualPalmMarkedSupTime p hp t F).1 u).re ∂μ)-∫u,(F.1 u).re ∂μ:=by
  dsimp only
  letI : CompleteSpace ↥actualPalmMarkedSupClosure := by
    letI : IsClosed (↑actualPalmMarkedSupClosure : Set ActualPalmMarkedBoundedObservable) := Submodule.isClosed_topologicalClosure actualPalmMarkedSubmodule
    exact IsClosed.completeSpace_coe (s := (↑actualPalmMarkedSupClosure : Set ActualPalmMarkedBoundedObservable))
  let E:actualPalmMarkedSupClosure→L[ℝ]ℝ:=Complex.reCLM.comp ((actualPalmMarkedSupExpectationFunctional μ).restrictScalars ℝ)
  have hG':=actualPalmMarkedEnvCylinderContinuousOn ρ hρ hρ1 p hp hpos _ _ (actualPalmCylinderGeneratorSupport ρ p V g hG)
  have hI:IntervalIntegrable (fun v=>actualPalmMarkedSupTime p hp v (actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g))) volume 0 t:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact hG'.mono (fun x hx=>hx.1)
  have hE:∀F:actualPalmMarkedSupClosure,E F=∫u,(F.1 u).re ∂μ:=actualPalmMarkedSupExpectationFunctionalReal μ
  simp_rw [←hE]
  rw [E.intervalIntegral_comp_comm hI,actualPalmMarkedEnvCylinderDynkinIntegral ρ hρ hρ1 p hp hpos V g hG 0 t le_rfl ht,map_sub]
  rw [actualPalmMarkedSupTimeNonneg p hp 0 le_rfl,actualPalmMarkedInfiniteSupZero,ContinuousLinearMap.one_apply]

theorem actualPalmMarkedHistoryEnvCylinderDynkin (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (n:ℕ) (τ:Fin (n+1)→NNReal) (hτ:StrictMono τ) (d:NNReal)
    (A:Set (Fin (n+1)→ActualPalmMarkedState)) (hA:MeasurableSet A)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    let s:=τ (Fin.last n)
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    let B:=(fun a:ActualPalmMarkedRealTimePath=>fun j=>actualPalmMarkedJointRegularization a (τ j)) ⁻¹' A
    let F:=actualPalmMarkedEnvCylinder ρ V g
    let G:=actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)
    (∫a in B,(∫v in 0..(d:ℝ),(G.1 (actualPalmMarkedJointRegularization a (s+v.toNNReal))).re) ∂μ)=
    (∫a in B,(F.1 (actualPalmMarkedJointRegularization a (s+d))).re ∂μ)-
    (∫a in B,(F.1 (actualPalmMarkedJointRegularization a s)).re ∂μ):=by
  dsimp only
  let s:=τ (Fin.last n)
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let ν:=actualPalmMarkedFiniteGridLaw ρ hρ hρ1 p hp n τ hτ.monotone
  let B:=(fun a:ActualPalmMarkedRealTimePath=>fun j=>actualPalmMarkedJointRegularization a (τ j)) ⁻¹' A
  let κ:=Measure.map (fun h:Fin (n+1)→ActualPalmMarkedState=>h (Fin.last n)) (ν.restrict A)
  let F:=actualPalmMarkedEnvCylinder ρ V g
  let G:=actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure ν:=actualPalmMarkedFiniteGridProbability ρ hρ hρ1 p hp n τ hτ.monotone
  haveI:IsFiniteMeasure κ:=by unfold κ;infer_instance
  have H:∀e:NNReal,∀Q:actualPalmMarkedSupClosure,
      (∫a in B,(Q.1 (actualPalmMarkedJointRegularization a (s+e))).re ∂μ)=∫u,((actualPalmMarkedSupTime p hp (e:ℝ) Q).1 u).re ∂κ:=by
    intro e Q
    change _=∫u,((actualPalmMarkedSupTime p hp (e:ℝ) Q).1 u).re ∂κ
    rw [actualPalmMarkedHistoryRegularizedSignedExpectation ρ hρ hρ1 p hp hpos n τ hτ (s+e) (by dsimp [s]; exact le_add_of_nonneg_right (zero_le _)) A hA Q]
    have he:((s+e:NNReal):ℝ)-(τ (Fin.last n):ℝ)=(e:ℝ):=by rw [NNReal.coe_add];dsimp [s];ring
    rw [he]
    unfold κ
    rw [integral_map (measurable_pi_apply _).aemeasurable (Complex.continuous_re.measurable.comp (actualPalmMarkedSupObservableMeasurable _)).stronglyMeasurable.aestronglyMeasurable]
  change (∫a in B,(∫v in 0..(d:ℝ),(G.1 (actualPalmMarkedJointRegularization a (s+v.toNNReal))).re) ∂μ)=
    (∫a in B,(F.1 (actualPalmMarkedJointRegularization a (s+d))).re ∂μ)-(∫a in B,(F.1 (actualPalmMarkedJointRegularization a s)).re ∂μ)
  rw [H d F]
  have h0:=H 0 F
  simp only [add_zero,NNReal.coe_zero] at h0
  rw [h0,actualPalmMarkedSupTimeNonneg p hp 0 le_rfl,actualPalmMarkedInfiniteSupZero,ContinuousLinearMap.one_apply]
  rw [←actualPalmMarkedEnvCylinderDynkinExpectation κ ρ hρ hρ1 p hp hpos V g hG (d:ℝ) d.2]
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
  rw [H v.toNNReal G]
  rw [Real.toNNReal_of_nonneg hv.1.le]
  rfl

#print axioms actualPalmMarkedEnvCylinderDynkinExpectation
#print axioms actualPalmMarkedHistoryEnvCylinderDynkin
end
end ASEPTwoPin
