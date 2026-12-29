import ASEPFiniteRangeMarkedCompletedEnvCadlag
import ASEPActualPalmMarkedCompletedEnvJointMeasurable
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeMarkedPastSupJointMeasurable (D:Finset Site) (G:(asepFiniteRangeMarkedSupClosure D)):
    Measurable (fun z:((ASEPFiniteRangeMarkedRealTimePath D)×NNReal)×ℝ=>asepFiniteRangeMarkedPastSup D G z.1.2 z.1.1 z.2):=by
  unfold asepFiniteRangeMarkedPastSup
  apply Measurable.limsup
  intro n
  let k:=fun v:ℝ=>⌈max 0 v*((n:ℝ)+1)⌉₊
  have hk:Measurable k:=(Nat.ceil_mono (R:=ℝ)).measurable.comp ((measurable_const.max measurable_id).mul measurable_const)
  have hMesh:Measurable (fun v:ℝ=>actualPalmMarkedMeshTime (n+1) (k v)):=
    (measurable_of_countable (actualPalmMarkedMeshTime (n+1))).comp hk
  have hTime:Measurable (fun z:((ASEPFiniteRangeMarkedRealTimePath D)×NNReal)×ℝ=>asepFiniteRangeMarkedPastMeshTime D z.1.2 n z.2):=
    (measurable_snd.comp measurable_fst).min (hMesh.comp measurable_snd)
  exact Complex.continuous_re.measurable.comp ((asepFiniteRangeMarkedSupObservableMeasurable D G).comp
    ((asepFiniteRangeMarkedJointRegularizationJointMeasurable D).comp ((measurable_fst.comp measurable_fst).prodMk hTime)))

theorem asepFiniteRangeMarkedAdaptedSupIntegralJointMeasurable (D:Finset Site) (G:(asepFiniteRangeMarkedSupClosure D)):
    Measurable (fun z:(ASEPFiniteRangeMarkedRealTimePath D)×NNReal=>asepFiniteRangeMarkedAdaptedSupIntegral D G z.2 z.1):=by
  let H:=fun (z:(ASEPFiniteRangeMarkedRealTimePath D)×NNReal) (v:ℝ)=>
    if 0<v∧v≤(z.2:ℝ) then asepFiniteRangeMarkedPastSup D G z.2 z.1 v else 0
  have hI:Measurable (Function.uncurry H):=by
    apply Measurable.ite
    · exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (NNReal.continuous_coe.measurable.comp (measurable_snd.comp measurable_fst)))
    · exact asepFiniteRangeMarkedPastSupJointMeasurable D G
    · exact measurable_const
  have HH:= (StronglyMeasurable.integral_prod_right (ν:=volume) hI.stronglyMeasurable).measurable
  have he:∀z:(ASEPFiniteRangeMarkedRealTimePath D)×NNReal,(∫v,H z v ∂volume)=asepFiniteRangeMarkedAdaptedSupIntegral D G z.2 z.1:=by
    intro z
    unfold asepFiniteRangeMarkedAdaptedSupIntegral
    rw [intervalIntegral.integral_of_le (show 0≤(z.2:ℝ) from z.2.2),←integral_indicator measurableSet_Ioc]
    apply integral_congr_ae; exact Eventually.of_forall fun v=>by simp [H,Set.indicator,Set.mem_Ioc]
  simpa only [he] using HH

theorem asepFiniteRangeMarkedEnvMartingaleJointMeasurable (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (V:Finset Site) (g:Finset Site→ℂ):
    Measurable (fun z:(ASEPFiniteRangeMarkedRealTimePath D)×NNReal=>asepFiniteRangeMarkedEnvMartingale D ρ p V g z.2 z.1):=by
  unfold asepFiniteRangeMarkedEnvMartingale
  dsimp only
  exact ((Complex.continuous_re.measurable.comp ((asepFiniteRangeMarkedSupObservableMeasurable D _).comp (asepFiniteRangeMarkedJointRegularizationJointMeasurable D))).sub
    (Complex.continuous_re.measurable.comp ((asepFiniteRangeMarkedSupObservableMeasurable D _).comp ((asepFiniteRangeMarkedJointRegularizationMeasurable D 0).comp measurable_fst)))).sub
    (asepFiniteRangeMarkedAdaptedSupIntegralJointMeasurable D _)

theorem asepFiniteRangeMarkedCompletedEnvMartingaleJointMeasurable (D:Finset Site) (ρ:ℝ) (p:Site→ℝ)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (r:ℕ→ℕ):
    Measurable (fun z:(ASEPFiniteRangeMarkedRealTimePath D)×NNReal=>asepFiniteRangeMarkedCompletedEnvMartingale D ρ p V g r z.2 z.1):=by
  let F:=fun n=>fun z:(ASEPFiniteRangeMarkedRealTimePath D)×NNReal=>asepFiniteRangeMarkedEnvMartingale D ρ p (V (r n)) (g (r n)) z.2 z.1
  exact actualPalmPointwiseRealLimitMeasurable F (fun n=>asepFiniteRangeMarkedEnvMartingaleJointMeasurable D ρ p (V (r n)) (g (r n)))

#print axioms asepFiniteRangeMarkedPastSupJointMeasurable
#print axioms asepFiniteRangeMarkedAdaptedSupIntegralJointMeasurable
#print axioms asepFiniteRangeMarkedEnvMartingaleJointMeasurable
#print axioms asepFiniteRangeMarkedCompletedEnvMartingaleJointMeasurable
end
end ASEPTwoPin
