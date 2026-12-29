import ASEPActualPalmMarkedEnvironmentNaturalDynkin
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedPastMeshSupMeasurable (G:actualPalmMarkedSupClosure) (t:NNReal) (n:ℕ):
    @Measurable (ActualPalmMarkedRealTimePath×ℝ) ℝ
      ((actualPalmMarkedNaturalPast t).prod (inferInstance:MeasurableSpace ℝ)) _
      (fun z=>(G.1 (actualPalmMarkedJointRegularization z.1 (actualPalmMarkedPastMeshTime t n z.2))).re):=by
  letI : MeasurableSpace ActualPalmMarkedRealTimePath:=actualPalmMarkedNaturalPast t
  let k:=fun v:ℝ=>⌈max 0 v*((n:ℝ)+1)⌉₊
  have hk:Measurable k:=(Nat.ceil_mono (R:=ℝ)).measurable.comp ((measurable_const.max measurable_id).mul measurable_const)
  let F:=fun j:ℕ=>fun a:ActualPalmMarkedRealTimePath=>(G.1 (actualPalmMarkedJointRegularization a (min t (actualPalmMarkedMeshTime (n+1) j)))).re
  have hF:∀j,Measurable (F j):=fun j=>Complex.continuous_re.measurable.comp ((actualPalmMarkedSupObservableMeasurable G).comp (actualPalmMarkedNaturalPastEvaluation t _ (min_le_left _ _)))
  change Measurable (fun z:ActualPalmMarkedRealTimePath×ℝ=>F (k z.2) z.1)
  intro A hA
  have he:(fun z:ActualPalmMarkedRealTimePath×ℝ=>F (k z.2) z.1) ⁻¹' A=
     ⋃j:ℕ,((fun z:ActualPalmMarkedRealTimePath×ℝ=>k z.2) ⁻¹' {j})∩((fun z:ActualPalmMarkedRealTimePath×ℝ=>F j z.1) ⁻¹' A):=by
    ext z
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_singleton_iff]
    constructor
    · exact fun h=>⟨k z.2,rfl,h⟩
    · rintro ⟨j,hj,h⟩
      simpa [hj] using h
  rw [he]
  exact MeasurableSet.iUnion fun j=>(MeasurableSet.singleton j |>.preimage (hk.comp measurable_snd)).inter (hA.preimage ((hF j).comp measurable_fst))

def actualPalmMarkedPastSup (G:actualPalmMarkedSupClosure) (t:NNReal) (a:ActualPalmMarkedRealTimePath) (v:ℝ):ℝ:=
  limsup (fun n:ℕ=>(G.1 (actualPalmMarkedJointRegularization a (actualPalmMarkedPastMeshTime t n v))).re) atTop

theorem actualPalmMarkedPastSupMeasurable (G:actualPalmMarkedSupClosure) (t:NNReal):
    @Measurable (ActualPalmMarkedRealTimePath×ℝ) ℝ
      ((actualPalmMarkedNaturalPast t).prod (inferInstance:MeasurableSpace ℝ)) _
      (Function.uncurry (actualPalmMarkedPastSup G t)):=
  Measurable.limsup (fun n=>actualPalmMarkedPastMeshSupMeasurable G t n)

theorem actualPalmMarkedPastEnvCylinderExactAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) :
    ∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀t:NNReal,∀v:ℝ,0≤v→v≤t→
      actualPalmMarkedPastSup (actualPalmMarkedEnvCylinder ρ V g) t a v=
      ((actualPalmMarkedEnvCylinder ρ V g).1 (actualPalmMarkedJointRegularization a v.toNNReal)).re:=by
  filter_upwards [actualPalmMarkedEnvRegularizationAERealCadlag ρ hρ hρ1 p hp hpos] with a ha
  intro t v hv hvt
  have HE:∀ᶠn:ℕ in atTop,∀x∈V,
      (actualPalmMarkedEnvRegularization a (actualPalmMarkedPastMeshTime t n v)) x=
      (actualPalmMarkedEnvRegularization a v.toNNReal) x:=by
    rw [Finset.eventually_all]
    intro x hx
    have H: Tendsto (fun n:ℕ=>actualPalmRightValue (actualPalmMarkedClampedEnv a) (actualPalmMarkedPastMeshTime t n v:ℝ) x)
      atTop (𝓝 (actualPalmRightValue (actualPalmMarkedClampedEnv a) v x)) :=
      (tendsto_pi_nhds.mp (ha v).1 x).comp (actualPalmMarkedPastMeshTimeTendsto t v hv hvt)
    rw [nhds_discrete,tendsto_pure] at H
    filter_upwards [H] with n hn
    change actualPalmRightValue (actualPalmMarkedClampedEnv a) (actualPalmMarkedPastMeshTime t n v:ℝ) x=
      actualPalmRightValue (actualPalmMarkedClampedEnv a) (v.toNNReal:ℝ) x
    rwa [Real.coe_toNNReal _ hv]
  have HT:Tendsto (fun n:ℕ=>((actualPalmMarkedEnvCylinder ρ V g).1 (actualPalmMarkedJointRegularization a (actualPalmMarkedPastMeshTime t n v))).re) atTop
      (𝓝 (((actualPalmMarkedEnvCylinder ρ V g).1 (actualPalmMarkedJointRegularization a v.toNNReal)).re)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [HE] with n hn
    rw [actualPalmMarkedEnvCylinderEval,actualPalmMarkedEnvCylinderEval]
    exact congrArg Complex.re ((actualPalmCylinderEvalObservableSupport ρ (Real.sqrt (ρ*(1-ρ))) V g) _ _ (fun x hx=>(hn x hx).symm))
  exact HT.limsup_eq

def actualPalmMarkedAdaptedSupIntegral (G:actualPalmMarkedSupClosure) (t:NNReal) (a:ActualPalmMarkedRealTimePath):ℝ:=
  ∫v in 0..(t:ℝ),actualPalmMarkedPastSup G t a v

theorem actualPalmMarkedAdaptedSupIntegralMeasurable (G:actualPalmMarkedSupClosure) (t:NNReal):
    @StronglyMeasurable _ _ _ (actualPalmMarkedNaturalPast t) (actualPalmMarkedAdaptedSupIntegral G t):=by
  letI : MeasurableSpace ActualPalmMarkedRealTimePath:=actualPalmMarkedNaturalPast t
  have hd:0≤(t:ℝ):=t.2
  unfold actualPalmMarkedAdaptedSupIntegral
  simp only [intervalIntegral.integral_of_le hd]
  exact StronglyMeasurable.integral_prod_right (ν:=volume.restrict (Ioc 0 (t:ℝ))) (actualPalmMarkedPastSupMeasurable G t).stronglyMeasurable

theorem actualPalmMarkedAdaptedEnvCylinderIntegralExactAllAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ):
    ∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀t:NNReal,
      actualPalmMarkedAdaptedSupIntegral (actualPalmMarkedEnvCylinder ρ V g) t a=
      actualPalmMarkedSupIntegrated (actualPalmMarkedEnvCylinder ρ V g) 0 t a:=by
  filter_upwards [actualPalmMarkedPastEnvCylinderExactAE ρ hρ hρ1 p hp hpos V g] with a ha
  intro t
  unfold actualPalmMarkedAdaptedSupIntegral actualPalmMarkedSupIntegrated
  apply intervalIntegral.integral_congr
  intro v hv
  have ht:0≤(t:ℝ):=t.2
  rw [uIcc_of_le ht] at hv
  rw [ha t v hv.1 hv.2]; simp only [zero_add]

#print axioms actualPalmMarkedPastMeshSupMeasurable
#print axioms actualPalmMarkedPastSupMeasurable
#print axioms actualPalmMarkedPastEnvCylinderExactAE
#print axioms actualPalmMarkedAdaptedSupIntegralMeasurable
#print axioms actualPalmMarkedAdaptedEnvCylinderIntegralExactAllAE
end
end ASEPTwoPin
