import ASEPFiniteRangeMarkedEnvironmentNaturalDynkin
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedPastMeshSupMeasurable (D:Finset Site) (G:(asepFiniteRangeMarkedSupClosure D)) (t:NNReal) (n:ℕ):
    @Measurable ((ASEPFiniteRangeMarkedRealTimePath D)×ℝ) ℝ
      ((asepFiniteRangeMarkedNaturalPast D t).prod (inferInstance:MeasurableSpace ℝ)) _
      (fun z=>(G.1 (asepFiniteRangeMarkedJointRegularization D z.1 (asepFiniteRangeMarkedPastMeshTime D t n z.2))).re):=by
  letI : MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath D):=asepFiniteRangeMarkedNaturalPast D t
  let k:=fun v:ℝ=>⌈max 0 v*((n:ℝ)+1)⌉₊
  have hk:Measurable k:=(Nat.ceil_mono (R:=ℝ)).measurable.comp ((measurable_const.max measurable_id).mul measurable_const)
  let F:=fun j:ℕ=>fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(G.1 (asepFiniteRangeMarkedJointRegularization D a (min t (actualPalmMarkedMeshTime (n+1) j)))).re
  have hF:∀j,Measurable (F j):=fun j=>Complex.continuous_re.measurable.comp ((asepFiniteRangeMarkedSupObservableMeasurable D G).comp (asepFiniteRangeMarkedNaturalPastEvaluation D t _ (min_le_left _ _)))
  change Measurable (fun z:(ASEPFiniteRangeMarkedRealTimePath D)×ℝ=>F (k z.2) z.1)
  intro A hA
  have he:(fun z:(ASEPFiniteRangeMarkedRealTimePath D)×ℝ=>F (k z.2) z.1) ⁻¹' A=
     ⋃j:ℕ,((fun z:(ASEPFiniteRangeMarkedRealTimePath D)×ℝ=>k z.2) ⁻¹' {j})∩((fun z:(ASEPFiniteRangeMarkedRealTimePath D)×ℝ=>F j z.1) ⁻¹' A):=by
    ext z
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_singleton_iff]
    constructor
    · exact fun h=>⟨k z.2,rfl,h⟩
    · rintro ⟨j,hj,h⟩
      simpa [hj] using h
  rw [he]
  exact MeasurableSet.iUnion fun j=>(MeasurableSet.singleton j |>.preimage (hk.comp measurable_snd)).inter (hA.preimage ((hF j).comp measurable_fst))

def asepFiniteRangeMarkedPastSup (D:Finset Site) (G:(asepFiniteRangeMarkedSupClosure D)) (t:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (v:ℝ):ℝ:=
  limsup (fun n:ℕ=>(G.1 (asepFiniteRangeMarkedJointRegularization D a (asepFiniteRangeMarkedPastMeshTime D t n v))).re) atTop

theorem asepFiniteRangeMarkedPastSupMeasurable (D:Finset Site) (G:(asepFiniteRangeMarkedSupClosure D)) (t:NNReal):
    @Measurable ((ASEPFiniteRangeMarkedRealTimePath D)×ℝ) ℝ
      ((asepFiniteRangeMarkedNaturalPast D t).prod (inferInstance:MeasurableSpace ℝ)) _
      (Function.uncurry (asepFiniteRangeMarkedPastSup D G t)):=
  Measurable.limsup (fun n=>asepFiniteRangeMarkedPastMeshSupMeasurable D G t n)

theorem asepFiniteRangeMarkedPastEnvCylinderExactAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) :
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:NNReal,∀v:ℝ,0≤v→v≤t→
      asepFiniteRangeMarkedPastSup D (asepFiniteRangeMarkedEnvCylinder D ρ V g) t a v=
      ((asepFiniteRangeMarkedEnvCylinder D ρ V g).1 (asepFiniteRangeMarkedJointRegularization D a v.toNNReal)).re:=by
  filter_upwards [asepFiniteRangeMarkedEnvRegularizationAERealCadlag D ρ hρ hρ1 p hp] with a ha
  intro t v hv hvt
  have HE:∀ᶠn:ℕ in atTop,∀x∈V,
      (asepFiniteRangeMarkedEnvRegularization D a (asepFiniteRangeMarkedPastMeshTime D t n v)) x=
      (asepFiniteRangeMarkedEnvRegularization D a v.toNNReal) x:=by
    rw [Finset.eventually_all]
    intro x hx
    have H: Tendsto (fun n:ℕ=>actualPalmRightValue (asepFiniteRangeMarkedClampedEnv D a) (asepFiniteRangeMarkedPastMeshTime D t n v:ℝ) x)
      atTop (𝓝 (actualPalmRightValue (asepFiniteRangeMarkedClampedEnv D a) v x)) :=
      (tendsto_pi_nhds.mp (ha v).1 x).comp (asepFiniteRangeMarkedPastMeshTimeTendsto D t v hv hvt)
    rw [nhds_discrete,tendsto_pure] at H
    filter_upwards [H] with n hn
    change actualPalmRightValue (asepFiniteRangeMarkedClampedEnv D a) (asepFiniteRangeMarkedPastMeshTime D t n v:ℝ) x=
      actualPalmRightValue (asepFiniteRangeMarkedClampedEnv D a) (v.toNNReal:ℝ) x
    rwa [Real.coe_toNNReal _ hv]
  have HT:Tendsto (fun n:ℕ=>((asepFiniteRangeMarkedEnvCylinder D ρ V g).1 (asepFiniteRangeMarkedJointRegularization D a (asepFiniteRangeMarkedPastMeshTime D t n v))).re) atTop
      (𝓝 (((asepFiniteRangeMarkedEnvCylinder D ρ V g).1 (asepFiniteRangeMarkedJointRegularization D a v.toNNReal)).re)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [HE] with n hn
    rw [asepFiniteRangeMarkedEnvCylinderEval,asepFiniteRangeMarkedEnvCylinderEval]
    exact congrArg Complex.re ((actualPalmCylinderEvalObservableSupport ρ (Real.sqrt (ρ*(1-ρ))) V g) _ _ (fun x hx=>(hn x hx).symm))
  exact HT.limsup_eq

def asepFiniteRangeMarkedAdaptedSupIntegral (D:Finset Site) (G:(asepFiniteRangeMarkedSupClosure D)) (t:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):ℝ:=
  ∫v in 0..(t:ℝ),asepFiniteRangeMarkedPastSup D G t a v

theorem asepFiniteRangeMarkedAdaptedSupIntegralMeasurable (D:Finset Site) (G:(asepFiniteRangeMarkedSupClosure D)) (t:NNReal):
    @StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast D t) (asepFiniteRangeMarkedAdaptedSupIntegral D G t):=by
  letI : MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath D):=asepFiniteRangeMarkedNaturalPast D t
  have hd:0≤(t:ℝ):=t.2
  unfold asepFiniteRangeMarkedAdaptedSupIntegral
  simp only [intervalIntegral.integral_of_le hd]
  exact StronglyMeasurable.integral_prod_right (ν:=volume.restrict (Ioc 0 (t:ℝ))) (asepFiniteRangeMarkedPastSupMeasurable D G t).stronglyMeasurable

theorem asepFiniteRangeMarkedAdaptedEnvCylinderIntegralExactAllAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ):
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:NNReal,
      asepFiniteRangeMarkedAdaptedSupIntegral D (asepFiniteRangeMarkedEnvCylinder D ρ V g) t a=
      asepFiniteRangeMarkedSupIntegrated D (asepFiniteRangeMarkedEnvCylinder D ρ V g) 0 t a:=by
  filter_upwards [asepFiniteRangeMarkedPastEnvCylinderExactAE D ρ hρ hρ1 p hp hpos V g] with a ha
  intro t
  unfold asepFiniteRangeMarkedAdaptedSupIntegral asepFiniteRangeMarkedSupIntegrated
  apply intervalIntegral.integral_congr
  intro v hv
  have ht:0≤(t:ℝ):=t.2
  rw [uIcc_of_le ht] at hv
  rw [ha t v hv.1 hv.2]; simp only [zero_add]

#print axioms asepFiniteRangeMarkedPastMeshSupMeasurable
#print axioms asepFiniteRangeMarkedPastSupMeasurable
#print axioms asepFiniteRangeMarkedPastEnvCylinderExactAE
#print axioms asepFiniteRangeMarkedAdaptedSupIntegralMeasurable
#print axioms asepFiniteRangeMarkedAdaptedEnvCylinderIntegralExactAllAE
end
end ASEPTwoPin
