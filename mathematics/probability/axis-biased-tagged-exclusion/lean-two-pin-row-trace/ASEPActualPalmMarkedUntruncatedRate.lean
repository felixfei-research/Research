import ASEPActualPalmMarkedCountMeanBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmMarkedRate (p:Fin 4→ℝ) (i:Fin 4) (u:ActualPalmMarkedState):ℝ:=
  if actualPalmArrowGate (i,none) u.1=true then p i else 0

theorem actualPalmMarkedRateMeasurable (p:Fin 4→ℝ) (i:Fin 4):Measurable (actualPalmMarkedRate p i):=by
  let A:Set ActualPalmMarkedState:={u|actualPalmArrowGate (i,none) u.1=true}
  have hA:ActualPalmMarkedCylinderSet A:=by
    refine ⟨actualPalmArrowGateSupport (i,none),fun η ξ c h=>?_⟩
    change actualPalmArrowGate (i,none) η=true↔actualPalmArrowGate (i,none) ξ=true
    rw [actualPalmArrowGateSupportCongr (i,none) η ξ h]
  exact Measurable.ite (actualPalmMarkedCylinderSetMeasurable A hA) measurable_const measurable_const

theorem actualPalmMarkedRateBounds (p:Fin 4→ℝ) (hp:∀i,0≤p i) (i:Fin 4) (u:ActualPalmMarkedState):
    0≤actualPalmMarkedRate p i u∧actualPalmMarkedRate p i u≤p i:=by
  unfold actualPalmMarkedRate
  split_ifs <;> simp [hp]

theorem actualPalmMarkedCountRateTruncLimit (p:Fin 4→ℝ) (i:Fin 4) (u:ActualPalmMarkedState):
    Tendsto (fun m:ℕ=>((actualPalmMarkedCountRateSup p i m).1 u).re) atTop (𝓝 (actualPalmMarkedRate p i u)):=by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (u.2 i+1)] with m hm
  rw [actualPalmMarkedCountRateSupApply]
  have h:u.2 i<m:=by omega
  by_cases H:actualPalmArrowGate (i,none) u.1=true <;> simp [actualPalmMarkedRate,h,H]

theorem actualPalmMarkedRateJointTimeMeasurable (p:Fin 4→ℝ) (i:Fin 4) (s:NNReal):
    Measurable (fun z:ActualPalmMarkedRealTimePath×ℝ=>actualPalmMarkedRate p i (actualPalmMarkedJointRegularization z.1 (s+z.2.toNNReal))):=by
  have hT:Measurable (fun z:ActualPalmMarkedRealTimePath×ℝ=>s+z.2.toNNReal):=measurable_const.add (actualPalmMarkedRealTimeClampMeasurable.comp measurable_snd)
  have hP:Measurable (fun z:ActualPalmMarkedRealTimePath×ℝ=>(z.1,s+z.2.toNNReal)):=measurable_fst.prodMk hT
  exact (actualPalmMarkedRateMeasurable p i).comp (actualPalmMarkedJointRegularizationJointMeasurable.comp hP)

theorem actualPalmMarkedRateIntegralLimit (p:Fin 4→ℝ) (hp:∀i,0≤p i) (i:Fin 4) (a:ActualPalmMarkedRealTimePath) (s d:NNReal):
    Tendsto (fun m:ℕ=>∫v in 0..(d:ℝ),((actualPalmMarkedCountRateSup p i m).1 (actualPalmMarkedJointRegularization a (s+v.toNNReal))).re)
      atTop (𝓝 (∫v in 0..(d:ℝ),actualPalmMarkedRate p i (actualPalmMarkedJointRegularization a (s+v.toNNReal)))):=by
  have hd:0≤(d:ℝ):=d.2
  simp only [intervalIntegral.integral_of_le hd]
  apply tendsto_integral_of_dominated_convergence (fun _=>p i)
  · exact fun m=>(actualPalmMarkedCountRateTimeMeasurable p i m a s).stronglyMeasurable.aestronglyMeasurable
  · exact integrable_const _
  · intro m
    apply Eventually.of_forall
    intro v
    rw [Real.norm_eq_abs,abs_of_nonneg (actualPalmMarkedCountRateSupNonneg p hp i m _)]
    exact actualPalmMarkedCountRateSupBound p hp i m _
  · exact Eventually.of_forall fun v=>actualPalmMarkedCountRateTruncLimit p i _

theorem actualPalmMarkedRateTruncIntegralMeasurable (p:Fin 4→ℝ) (i:Fin 4) (m:ℕ) (s d:NNReal):
    StronglyMeasurable (fun a:ActualPalmMarkedRealTimePath=>∫v in 0..(d:ℝ),((actualPalmMarkedCountRateSup p i m).1 (actualPalmMarkedJointRegularization a (s+v.toNNReal))).re):=by
  have hd:0≤(d:ℝ):=d.2
  simp only [intervalIntegral.integral_of_le hd]
  exact StronglyMeasurable.integral_prod_right (ν:=volume.restrict (Ioc 0 (d:ℝ)))
    (actualPalmMarkedJointSupTimeEvalMeasurable s (actualPalmMarkedCountRateSup p i m)).stronglyMeasurable

#print axioms actualPalmMarkedRateMeasurable
#print axioms actualPalmMarkedRateBounds
#print axioms actualPalmMarkedCountRateTruncLimit
#print axioms actualPalmMarkedRateJointTimeMeasurable
#print axioms actualPalmMarkedRateIntegralLimit
#print axioms actualPalmMarkedRateTruncIntegralMeasurable
end
end ASEPTwoPin
