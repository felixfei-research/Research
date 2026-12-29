import ASEPFiniteRangeMarkedHistorySignedExpectation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedEnvCylinderDynkinExpectation (D:Finset Site) (μ:Measure (ASEPFiniteRangeMarkedState D)) [IsFiniteMeasure μ]
    (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (t:ℝ) (ht:0≤t):
    let F:=asepFiniteRangeMarkedEnvCylinder D ρ V g
    let G:=asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)
    (∫v in 0..t,∫u,((asepFiniteRangeMarkedSupTime D p hp v G).1 u).re ∂μ)=
      (∫u,((asepFiniteRangeMarkedSupTime D p hp t F).1 u).re ∂μ)-∫u,(F.1 u).re ∂μ:=by
  dsimp only
  letI : CompleteSpace ↥(asepFiniteRangeMarkedSupClosure D) := by
    letI : IsClosed (↑(asepFiniteRangeMarkedSupClosure D) : Set (ASEPFiniteRangeMarkedBoundedObservable D)) := Submodule.isClosed_topologicalClosure (asepFiniteRangeMarkedSubmodule D)
    exact IsClosed.completeSpace_coe (s := (↑(asepFiniteRangeMarkedSupClosure D) : Set (ASEPFiniteRangeMarkedBoundedObservable D)))
  let E:(asepFiniteRangeMarkedSupClosure D)→L[ℝ]ℝ:=Complex.reCLM.comp ((asepFiniteRangeMarkedSupExpectationFunctional D μ).restrictScalars ℝ)
  have hG':=asepFiniteRangeMarkedEnvCylinderContinuousOn D ρ hρ hρ1 p hp hpos _ _ (asepFiniteRangeCylinderGeneratorSupport ρ D p V g hG)
  have hI:IntervalIntegrable (fun v=>asepFiniteRangeMarkedSupTime D p hp v (asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g))) volume 0 t:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact hG'.mono (fun x hx=>hx.1)
  have hE:∀F:(asepFiniteRangeMarkedSupClosure D),E F=∫u,(F.1 u).re ∂μ:=asepFiniteRangeMarkedSupExpectationFunctionalReal D μ
  simp_rw [←hE]
  rw [E.intervalIntegral_comp_comm hI,asepFiniteRangeMarkedEnvCylinderDynkinIntegral D ρ hρ hρ1 p hp hpos V g hG 0 t le_rfl ht,map_sub]
  rw [asepFiniteRangeMarkedSupTimeNonneg D p hp 0 le_rfl,asepFiniteRangeMarkedInfiniteSupZero,ContinuousLinearMap.one_apply]

theorem asepFiniteRangeMarkedHistoryEnvCylinderDynkin (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (n:ℕ) (τ:Fin (n+1)→NNReal) (hτ:StrictMono τ) (d:NNReal)
    (A:Set (Fin (n+1)→(ASEPFiniteRangeMarkedState D))) (hA:MeasurableSet A)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    let s:=τ (Fin.last n)
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let B:=(fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun j=>asepFiniteRangeMarkedJointRegularization D a (τ j)) ⁻¹' A
    let F:=asepFiniteRangeMarkedEnvCylinder D ρ V g
    let G:=asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)
    (∫a in B,(∫v in 0..(d:ℝ),(G.1 (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal))).re) ∂μ)=
    (∫a in B,(F.1 (asepFiniteRangeMarkedJointRegularization D a (s+d))).re ∂μ)-
    (∫a in B,(F.1 (asepFiniteRangeMarkedJointRegularization D a s)).re ∂μ):=by
  dsimp only
  let s:=τ (Fin.last n)
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let ν:=asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp n τ hτ.monotone
  let B:=(fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun j=>asepFiniteRangeMarkedJointRegularization D a (τ j)) ⁻¹' A
  let κ:=Measure.map (fun h:Fin (n+1)→(ASEPFiniteRangeMarkedState D)=>h (Fin.last n)) (ν.restrict A)
  let F:=asepFiniteRangeMarkedEnvCylinder D ρ V g
  let G:=asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure ν:=asepFiniteRangeMarkedFiniteGridProbability D ρ hρ hρ1 p hp n τ hτ.monotone
  haveI:IsFiniteMeasure κ:=by unfold κ;infer_instance
  have H:∀e:NNReal,∀Q:(asepFiniteRangeMarkedSupClosure D),
      (∫a in B,(Q.1 (asepFiniteRangeMarkedJointRegularization D a (s+e))).re ∂μ)=∫u,((asepFiniteRangeMarkedSupTime D p hp (e:ℝ) Q).1 u).re ∂κ:=by
    intro e Q
    change _=∫u,((asepFiniteRangeMarkedSupTime D p hp (e:ℝ) Q).1 u).re ∂κ
    rw [asepFiniteRangeMarkedHistoryRegularizedSignedExpectation D ρ hρ hρ1 p hp n τ hτ (s+e) (by dsimp [s]; exact le_add_of_nonneg_right (zero_le _)) A hA Q]
    have he:((s+e:NNReal):ℝ)-(τ (Fin.last n):ℝ)=(e:ℝ):=by rw [NNReal.coe_add];dsimp [s];ring
    rw [he]
    unfold κ
    have hm:Measurable (fun u:ASEPFiniteRangeMarkedState D=>((asepFiniteRangeMarkedSupTime D p hp (e:ℝ) Q).1 u).re):=Complex.continuous_re.measurable.comp (asepFiniteRangeMarkedSupObservableMeasurable D _)
    rw [integral_map (measurable_pi_apply (Fin.last n)).aemeasurable hm.stronglyMeasurable.aestronglyMeasurable]
  change (∫a in B,(∫v in 0..(d:ℝ),(G.1 (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal))).re) ∂μ)=
    (∫a in B,(F.1 (asepFiniteRangeMarkedJointRegularization D a (s+d))).re ∂μ)-(∫a in B,(F.1 (asepFiniteRangeMarkedJointRegularization D a s)).re ∂μ)
  rw [H d F]
  have h0:=H 0 F
  simp only [add_zero,NNReal.coe_zero] at h0
  rw [h0,asepFiniteRangeMarkedSupTimeNonneg D p hp 0 le_rfl,asepFiniteRangeMarkedInfiniteSupZero,ContinuousLinearMap.one_apply]
  rw [←asepFiniteRangeMarkedEnvCylinderDynkinExpectation D κ ρ hρ hρ1 p hp hpos V g hG (d:ℝ) d.2]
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
  rw [H v.toNNReal G]
  rw [Real.toNNReal_of_nonneg hv.1.le]
  rfl

#print axioms asepFiniteRangeMarkedEnvCylinderDynkinExpectation
#print axioms asepFiniteRangeMarkedHistoryEnvCylinderDynkin
end
end ASEPTwoPin
