import ASEPFiniteRangeMarkedCountMeanBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeMarkedRate (D:Finset Site) (p:Site→ℝ) (i:{z:Site // z∈D}) (u:(ASEPFiniteRangeMarkedState D)):ℝ:=
  if asepFiniteRangeArrowGate (i.val,none) u.1=true then p i else 0

theorem asepFiniteRangeMarkedRateMeasurable (D:Finset Site) (p:Site→ℝ) (i:{z:Site // z∈D}):Measurable (asepFiniteRangeMarkedRate D p i):=by
  let A:Set (ASEPFiniteRangeMarkedState D):={u|asepFiniteRangeArrowGate (i.val,none) u.1=true}
  have hA:ASEPFiniteRangeMarkedCylinderSet D A:=by
    refine ⟨asepFiniteRangeArrowGateSupport (i.val,none),fun η ξ c h=>?_⟩
    change asepFiniteRangeArrowGate (i.val,none) η=true↔asepFiniteRangeArrowGate (i.val,none) ξ=true
    rw [asepFiniteRangeArrowGateSupportCongr (i.val,none) η ξ h]
  exact Measurable.ite (asepFiniteRangeMarkedCylinderSetMeasurable D A hA) measurable_const measurable_const

theorem asepFiniteRangeMarkedRateBounds (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (i:{z:Site // z∈D}) (u:(ASEPFiniteRangeMarkedState D)):
    0≤asepFiniteRangeMarkedRate D p i u∧asepFiniteRangeMarkedRate D p i u≤p i:=by
  unfold asepFiniteRangeMarkedRate
  split_ifs <;> simp [hp]

theorem asepFiniteRangeMarkedCountRateTruncLimit (D:Finset Site) (p:Site→ℝ) (i:{z:Site // z∈D}) (u:(ASEPFiniteRangeMarkedState D)):
    Tendsto (fun m:ℕ=>((asepFiniteRangeMarkedCountRateSup D p i m).1 u).re) atTop (𝓝 (asepFiniteRangeMarkedRate D p i u)):=by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (u.2 i+1)] with m hm
  rw [asepFiniteRangeMarkedCountRateSupApply]
  have h:u.2 i<m:=by omega
  by_cases H:asepFiniteRangeArrowGate (i.val,none) u.1=true <;> simp [asepFiniteRangeMarkedRate,h,H]

theorem asepFiniteRangeMarkedRateJointTimeMeasurable (D:Finset Site) (p:Site→ℝ) (i:{z:Site // z∈D}) (s:NNReal):
    Measurable (fun z:(ASEPFiniteRangeMarkedRealTimePath D)×ℝ=>asepFiniteRangeMarkedRate D p i (asepFiniteRangeMarkedJointRegularization D z.1 (s+z.2.toNNReal))):=by
  have hT:Measurable (fun z:(ASEPFiniteRangeMarkedRealTimePath D)×ℝ=>s+z.2.toNNReal):=measurable_const.add (actualPalmMarkedRealTimeClampMeasurable.comp measurable_snd)
  have hP:Measurable (fun z:(ASEPFiniteRangeMarkedRealTimePath D)×ℝ=>(z.1,s+z.2.toNNReal)):=measurable_fst.prodMk hT
  exact (asepFiniteRangeMarkedRateMeasurable D p i).comp ((asepFiniteRangeMarkedJointRegularizationJointMeasurable D).comp hP)

theorem asepFiniteRangeMarkedRateIntegralLimit (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (i:{z:Site // z∈D}) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (s d:NNReal):
    Tendsto (fun m:ℕ=>∫v in 0..(d:ℝ),((asepFiniteRangeMarkedCountRateSup D p i m).1 (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal))).re)
      atTop (𝓝 (∫v in 0..(d:ℝ),asepFiniteRangeMarkedRate D p i (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal)))):=by
  have hd:0≤(d:ℝ):=d.2
  simp only [intervalIntegral.integral_of_le hd]
  apply tendsto_integral_of_dominated_convergence (fun _=>p i)
  · exact fun m=>(asepFiniteRangeMarkedCountRateTimeMeasurable D p i m a s).stronglyMeasurable.aestronglyMeasurable
  · exact integrable_const _
  · intro m
    apply Eventually.of_forall
    intro v
    rw [Real.norm_eq_abs,abs_of_nonneg (asepFiniteRangeMarkedCountRateSupNonneg D p hp i m _)]
    exact asepFiniteRangeMarkedCountRateSupBound D p hp i m _
  · exact Eventually.of_forall fun v=>asepFiniteRangeMarkedCountRateTruncLimit D p i _

theorem asepFiniteRangeMarkedRateTruncIntegralMeasurable (D:Finset Site) (p:Site→ℝ) (i:{z:Site // z∈D}) (m:ℕ) (s d:NNReal):
    StronglyMeasurable (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>∫v in 0..(d:ℝ),((asepFiniteRangeMarkedCountRateSup D p i m).1 (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal))).re):=by
  have hd:0≤(d:ℝ):=d.2
  simp only [intervalIntegral.integral_of_le hd]
  exact StronglyMeasurable.integral_prod_right (ν:=volume.restrict (Ioc 0 (d:ℝ)))
    (asepFiniteRangeMarkedJointSupTimeEvalMeasurable D s (asepFiniteRangeMarkedCountRateSup D p i m)).stronglyMeasurable

#print axioms asepFiniteRangeMarkedRateMeasurable
#print axioms asepFiniteRangeMarkedRateBounds
#print axioms asepFiniteRangeMarkedCountRateTruncLimit
#print axioms asepFiniteRangeMarkedRateJointTimeMeasurable
#print axioms asepFiniteRangeMarkedRateIntegralLimit
#print axioms asepFiniteRangeMarkedRateTruncIntegralMeasurable
end
end ASEPTwoPin
