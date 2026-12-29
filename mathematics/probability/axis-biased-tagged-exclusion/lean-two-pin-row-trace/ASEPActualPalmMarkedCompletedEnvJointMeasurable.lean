import ASEPActualPalmMarkedCompletedEnvCadlag
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualPalmMarkedPastSupJointMeasurable (G:actualPalmMarkedSupClosure):
    Measurable (fun z:(ActualPalmMarkedRealTimePath×NNReal)×ℝ=>actualPalmMarkedPastSup G z.1.2 z.1.1 z.2):=by
  unfold actualPalmMarkedPastSup
  apply Measurable.limsup
  intro n
  let k:=fun v:ℝ=>⌈max 0 v*((n:ℝ)+1)⌉₊
  have hk:Measurable k:=(Nat.ceil_mono (R:=ℝ)).measurable.comp ((measurable_const.max measurable_id).mul measurable_const)
  have hMesh:Measurable (fun v:ℝ=>actualPalmMarkedMeshTime (n+1) (k v)):=
    (measurable_of_countable (actualPalmMarkedMeshTime (n+1))).comp hk
  have hTime:Measurable (fun z:(ActualPalmMarkedRealTimePath×NNReal)×ℝ=>actualPalmMarkedPastMeshTime z.1.2 n z.2):=
    (measurable_snd.comp measurable_fst).min (hMesh.comp measurable_snd)
  exact Complex.continuous_re.measurable.comp ((actualPalmMarkedSupObservableMeasurable G).comp
    (actualPalmMarkedJointRegularizationJointMeasurable.comp ((measurable_fst.comp measurable_fst).prodMk hTime)))

theorem actualPalmMarkedAdaptedSupIntegralJointMeasurable (G:actualPalmMarkedSupClosure):
    Measurable (fun z:ActualPalmMarkedRealTimePath×NNReal=>actualPalmMarkedAdaptedSupIntegral G z.2 z.1):=by
  let H:=fun (z:ActualPalmMarkedRealTimePath×NNReal) (v:ℝ)=>
    if 0<v∧v≤(z.2:ℝ) then actualPalmMarkedPastSup G z.2 z.1 v else 0
  have hI:Measurable (Function.uncurry H):=by
    apply Measurable.ite
    · exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (NNReal.continuous_coe.measurable.comp (measurable_snd.comp measurable_fst)))
    · exact actualPalmMarkedPastSupJointMeasurable G
    · exact measurable_const
  have HH:= (StronglyMeasurable.integral_prod_right (ν:=volume) hI.stronglyMeasurable).measurable
  have he:∀z:ActualPalmMarkedRealTimePath×NNReal,(∫v,H z v ∂volume)=actualPalmMarkedAdaptedSupIntegral G z.2 z.1:=by
    intro z
    unfold actualPalmMarkedAdaptedSupIntegral
    rw [intervalIntegral.integral_of_le (show 0≤(z.2:ℝ) from z.2.2),←integral_indicator measurableSet_Ioc]
    apply integral_congr_ae; exact Eventually.of_forall fun v=>by simp [H,Set.indicator,Set.mem_Ioc]
  simpa only [he] using HH

theorem actualPalmMarkedEnvMartingaleJointMeasurable (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ):
    Measurable (fun z:ActualPalmMarkedRealTimePath×NNReal=>actualPalmMarkedEnvMartingale ρ p V g z.2 z.1):=by
  unfold actualPalmMarkedEnvMartingale
  dsimp only
  exact ((Complex.continuous_re.measurable.comp ((actualPalmMarkedSupObservableMeasurable _).comp actualPalmMarkedJointRegularizationJointMeasurable)).sub
    (Complex.continuous_re.measurable.comp ((actualPalmMarkedSupObservableMeasurable _).comp ((actualPalmMarkedJointRegularizationMeasurable 0).comp measurable_fst)))).sub
    (actualPalmMarkedAdaptedSupIntegralJointMeasurable _)

theorem actualPalmMarkedCompletedEnvMartingaleJointMeasurable (ρ:ℝ) (p:Fin 4→ℝ)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (r:ℕ→ℕ):
    Measurable (fun z:ActualPalmMarkedRealTimePath×NNReal=>actualPalmMarkedCompletedEnvMartingale ρ p V g r z.2 z.1):=by
  let F:=fun n=>fun z:ActualPalmMarkedRealTimePath×NNReal=>actualPalmMarkedEnvMartingale ρ p (V (r n)) (g (r n)) z.2 z.1
  exact actualPalmPointwiseRealLimitMeasurable F (fun n=>actualPalmMarkedEnvMartingaleJointMeasurable ρ p (V (r n)) (g (r n)))

#print axioms actualPalmMarkedPastSupJointMeasurable
#print axioms actualPalmMarkedAdaptedSupIntegralJointMeasurable
#print axioms actualPalmMarkedEnvMartingaleJointMeasurable
#print axioms actualPalmMarkedCompletedEnvMartingaleJointMeasurable
end
end ASEPTwoPin
