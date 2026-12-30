import ASEP1DWeightedPairMesh
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
abbrev PathTime (S:Finset ℤ):Type:=ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×NNReal
theorem rankMeshWidth_jointMeasurable (S:Finset ℤ) (n:ℕ):
    Measurable (fun q:PathTime S=>rankMeshWidth 0 q.2 n):=by
  unfold rankMeshWidth
  fun_prop
theorem rankMeshTime_jointMeasurable (S:Finset ℤ) (n i:ℕ):
    Measurable (fun q:PathTime S=>rankMeshTime 0 (rankMeshWidth 0 q.2 n) i):=by
  unfold rankMeshTime
  exact measurable_const.add (measurable_const.mul (rankMeshWidth_jointMeasurable S n))
theorem actualRankMeshSum_jointMeasurable (S:Finset ℤ) (n:ℕ):
    Measurable (fun q:PathTime S=>actualRankMeshSum S 0 q.2 n q.1):=by
  unfold actualRankMeshSum
  apply Finset.measurable_sum
  intro i hi
  unfold actualRankStepSigned
  have hE:=asepFiniteRangeMarkedJointRegularizationJointMeasurable (embeddedSupport S)
  exact (rankStepTest_jointMeasurable S).comp
    ((hE.comp (measurable_fst.prodMk (rankMeshTime_jointMeasurable S n i))).prodMk
      (hE.comp (measurable_fst.prodMk ((rankMeshTime_jointMeasurable S n i).add (rankMeshWidth_jointMeasurable S n)))))
theorem actualRankIntegerAdapted_jointMeasurable (S:Finset ℤ):
    Measurable (fun q:PathTime S=>actualRankIntegerAdapted S q.2 q.1):=by
  unfold actualRankIntegerAdapted actualRankAdapted
  exact (Int.floor_mono (R:=ℝ)).measurable.comp (Measurable.limsup (actualRankMeshSum_jointMeasurable S))
theorem actualAmbientOrderEnvAdapted_jointMeasurable (S:Finset ℤ):
    Measurable (fun q:PathTime S=>actualAmbientOrderEnvAdapted S q.2 q.1):=by
  exact orderReroot_variable_measurable (fun q:PathTime S=>envAt S q.1 q.2) (fun q=> -actualRankIntegerAdapted S q.2 q.1)
    (lineConfig_measurable.comp (asepFiniteRangeMarkedEnvRegularizationJointMeasurable (embeddedSupport S)))
    (actualRankIntegerAdapted_jointMeasurable S).neg
theorem actualAmbientOrderEnvAdapted_exactAllAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,actualAmbientOrderEnvAdapted S t a=actualAmbientOrderEnv S a t:=by
  filter_upwards [actualRankIntegerAdapted_exactAllAE S hS ρ hρ hρ1 p hp] with a ha
  intro t
  unfold actualAmbientOrderEnvAdapted actualAmbientOrderEnv
  rw [ha t]
#print axioms rankMeshWidth_jointMeasurable
#print axioms rankMeshTime_jointMeasurable
#print axioms actualRankMeshSum_jointMeasurable
#print axioms actualRankIntegerAdapted_jointMeasurable
#print axioms actualAmbientOrderEnvAdapted_jointMeasurable
#print axioms actualAmbientOrderEnvAdapted_exactAllAE
end
end ASEP1D
