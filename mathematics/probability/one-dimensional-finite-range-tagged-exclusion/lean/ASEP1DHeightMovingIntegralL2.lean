import ASEP1DHeightAffineSmoothedMaximal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem heightMovingIntegral_memLp (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (T:NNReal) (G:ℝ→(ℤ→Bool)→ℝ) (hG:Measurable (Function.uncurry G)) (C:ℝ) (hC:∀v η,|G v η|≤C):
    MemLp (fun a=>∫v in 0..(T:ℝ),G v (actualLabOccupation S a v.toNNReal)) 2 (pathLaw S ρ hρ hρ1 p hp):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let f:=fun (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (v:ℝ)=>G v (actualLabOccupation S a v.toNNReal)
  have hq:Measurable (Function.uncurry f):=by
    have Hm:Measurable (fun q:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>(q.1,q.2.toNNReal)):=measurable_fst.prodMk ((show Measurable Real.toNNReal by fun_prop).comp measurable_snd)
    exact hG.comp (measurable_snd.prodMk ((actualLabOccupation_jointMeasurable S).comp Hm))
  let P:=fun a=>∫v in 0..(T:ℝ),f a v
  have hPm:Measurable P:=by
    unfold P
    simp_rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg T)]
    exact (StronglyMeasurable.integral_prod_right (ν:=volume.restrict (Ioc (0:ℝ) (T:ℝ))) hq.stronglyMeasurable).measurable
  change MemLp P 2 μ
  apply MemLp.of_bound hPm.stronglyMeasurable.aestronglyMeasurable (C*(T:ℝ))
  exact Eventually.of_forall fun a=>by
    unfold P
    have H:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=(T:ℝ)) (C:=C)
      (f:=f a) (fun v hv=>by rw [Real.norm_eq_abs];exact hC _ _)
    simpa [abs_of_nonneg (NNReal.coe_nonneg T)] using H
theorem heightCenteredBlock_integral_memLp (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (N ell:ℕ) (hN:0<N) (hell:0<ell) (y c:ℝ) (T:NNReal) (z:ℤ):
    MemLp (fun a=>∫v in 0..(T:ℝ),(heightMovingBlockCentered ρ hρ hρ1 N ell y c T z v.toNNReal).1 (actualLabOccupation S a v.toNNReal)) 2 (pathLaw S ρ hρ hρ1 p hp):=by
  let F:=fun (v:ℝ) η=>heightMovingPair ρ N y c T z v.toNNReal η
  let G:=fun (v:ℝ) η=>(heightMovingBlockAverage ρ hρ hρ1 N ell y c T v.toNNReal).1 η
  have he:∀v η,(heightMovingBlockCentered ρ hρ hρ1 N ell y c T z v.toNNReal).1 η=F v η-G v η:=by
    intro v η
    have h:=heightMovingPair_decompose ρ hρ hρ1 N ell hell y c T v.toNNReal z η
    dsimp [F,G];linarith
  obtain ⟨C,hC⟩:=heightMovingBlockAverage_bound ρ hρ hρ1 N ell y c T
  apply heightMovingIntegral_memLp S ρ hρ hρ1 p hp T _ _
    (1+C) _
  · change Measurable (fun q:ℝ×(ℤ→Bool)=>(heightMovingBlockCentered ρ hρ hρ1 N ell y c T z q.1.toNNReal).1 q.2)
    simp_rw [he]
    exact (heightMovingPair_measurable ρ N y c T z).sub (heightMovingBlockAverage_measurable ρ hρ hρ1 N ell y c T)
  · intro v η
    rw [he]
    exact (abs_sub _ _).trans (add_le_add (heightMovingPair_bound ρ hρ hρ1 N hN y c T v.toNNReal z η) (hC _ _))
#print axioms heightMovingIntegral_memLp
#print axioms heightCenteredBlock_integral_memLp
end
end ASEP1D
