import ASEPGenericBoundedTestOuterError
import ASEPGenericPhysicalDyadicInterpolation
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
local instance : MeasurableSpace ASEPBrownianVectorPath := borel _
local instance : BorelSpace ASEPBrownianVectorPath := ⟨rfl⟩
set_option maxHeartbeats 5000000
abbrev ASEPVectorPathFunction:=Fin 2→ASEPBrownianInterval→ℝ
def asepContinuousVectorEval (x:ASEPBrownianVectorPath):ASEPVectorPathFunction:=fun k t=>if k=0 then x.1 t else x.2 t
def asepUniformLipschitzPathTest (g:ASEPVectorPathFunction→ℂ)(L:NNReal):Prop:=
  ∀x y d,0≤d→(∀k t,|x k t-y k t|≤d)→‖g x-g y‖≤(L:ℝ)*d
theorem asepContinuousVectorEvalBound (x y:ASEPBrownianVectorPath)(k:Fin 2)(t:ASEPBrownianInterval):
    |asepContinuousVectorEval x k t-asepContinuousVectorEval y k t|≤dist x y:=by
  rw [Prod.dist_eq]
  fin_cases k
  · simp only [asepContinuousVectorEval,Fin.zero_eta,if_true]
    apply le_max_of_le_left
    rw [dist_eq_norm]
    exact ContinuousMap.norm_coe_le_norm (x.1-y.1) t
  · simp only [asepContinuousVectorEval,show (1:Fin 2)≠0 by decide,if_false]
    apply le_max_of_le_right
    rw [dist_eq_norm]
    exact ContinuousMap.norm_coe_le_norm (x.2-y.2) t
theorem asepUniformLipschitzPathTestContinuous (g:ASEPVectorPathFunction→ℂ)(L:NNReal)(hL:asepUniformLipschitzPathTest g L):
    Continuous (fun x:ASEPBrownianVectorPath=>g (asepContinuousVectorEval x)):=by
  apply LipschitzWith.continuous (K:=L)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm]
  exact hL _ _ _ dist_nonneg (asepContinuousVectorEvalBound x y)
theorem asepBrownianDyadicTestConvergence (A B C:ℝ)(g:ASEPVectorPathFunction→ℂ)(L:NNReal)(hL:asepUniformLipschitzPathTest g L)
    (M:ℝ)(hM:∀x,‖g x‖≤M):
    Tendsto (fun n:ℕ=>∫x,g (asepContinuousVectorEval (asepDyadicReconstruct n (asepBrownianVectorDyadicIncrement n x))) ∂asepBrownianVectorBorelLaw A B C) atTop
      (𝓝 (∫x,g (asepContinuousVectorEval x) ∂asepBrownianVectorBorelLaw A B C)):=by
  let G:=fun x:ASEPBrownianVectorPath=>g (asepContinuousVectorEval x)
  have hG:Continuous G:=asepUniformLipschitzPathTestContinuous g L hL
  have hN:=asepBrownianVectorFromNoiseBorel A B C
  have hI(n:ℕ):(∫x,G (asepDyadicReconstruct n (asepBrownianVectorDyadicIncrement n x)) ∂asepBrownianVectorBorelLaw A B C)=
      ∫z,G (asepDyadicReconstruct n (asepBrownianVectorDyadicIncrement n (asepBrownianVectorFromNoise A B C z))) ∂asepInfiniteGaussian (ℕ×Fin 2):=
    integral_map hN.aemeasurable (hG.comp ((asepDyadicReconstructContinuous n).comp (asepBrownianVectorDyadicIncrementContinuous n))).measurable.aestronglyMeasurable
  have hI':(∫x,G x ∂asepBrownianVectorBorelLaw A B C)=∫z,G (asepBrownianVectorFromNoise A B C z) ∂asepInfiniteGaussian (ℕ×Fin 2):=
    integral_map hN.aemeasurable hG.measurable.aestronglyMeasurable
  change Tendsto (fun n:ℕ=>∫x,G (asepDyadicReconstruct n (asepBrownianVectorDyadicIncrement n x)) ∂asepBrownianVectorBorelLaw A B C) atTop (𝓝 (∫x,G x ∂asepBrownianVectorBorelLaw A B C))
  simp_rw [hI,hI']
  apply tendsto_integral_of_dominated_convergence (fun _=>M)
  · intro n
    exact ((hG.comp ((asepDyadicReconstructContinuous n).comp (asepBrownianVectorDyadicIncrementContinuous n))).measurable.comp hN).aestronglyMeasurable
  · exact integrable_const M
  · intro n;exact Eventually.of_forall fun _=>hM _
  · filter_upwards [asepDyadicReconstructBrownianAE A B C] with z hz
    exact hG.continuousAt.tendsto.comp hz
#print axioms asepContinuousVectorEvalBound
#print axioms asepUniformLipschitzPathTestContinuous
#print axioms asepBrownianDyadicTestConvergence
end
end ASEPTwoPin
