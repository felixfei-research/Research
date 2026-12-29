import ASEPFiniteRangeMarkedUntruncatedRate
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedCountTruncExpectationLimit (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
(i:{z:Site // z∈D}) (t:NNReal) (B:Set (ASEPFiniteRangeMarkedRealTimePath D)):
    Tendsto (fun m:ℕ=>∫a in B,((asepFiniteRangeMarkedCountTruncSup D i m).1 (asepFiniteRangeMarkedJointRegularization D a t)).re ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)
      atTop (𝓝 (∫a in B,(asepFiniteRangeMarkedCountRegularization D a t i:ℝ) ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)):=by
  apply tendsto_integral_of_dominated_convergence (fun a=> (asepFiniteRangeMarkedCountRegularization D a t i:ℝ))
  · intro m
    exact (Complex.continuous_re.measurable.comp ((asepFiniteRangeMarkedSupObservableMeasurable D (asepFiniteRangeMarkedCountTruncSup D i m)).comp (asepFiniteRangeMarkedJointRegularizationMeasurable D t))).stronglyMeasurable.aestronglyMeasurable
  · exact (asepFiniteRangeMarkedCountIntegrable D ρ hρ hρ1 p hp i t).integrableOn
  · intro m
    apply Eventually.of_forall
    intro a
    rw [Real.norm_eq_abs,abs_of_nonneg (asepFiniteRangeMarkedCountTruncSupNonneg D i m _),asepFiniteRangeMarkedCountTruncSupApply D]
    change ((min (asepFiniteRangeMarkedCountRegularization D a t i) m:ℕ):ℝ)≤_
    exact_mod_cast min_le_left _ _
  · apply Eventually.of_forall
    intro a
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (asepFiniteRangeMarkedCountRegularization D a t i)] with m hm
    rw [asepFiniteRangeMarkedCountTruncSupApply D]
    change ((asepFiniteRangeMarkedCountRegularization D a t i:ℕ):ℝ)=((min (asepFiniteRangeMarkedCountRegularization D a t i) m:ℕ):ℝ)
    rw [min_eq_left hm]

theorem asepFiniteRangeMarkedRateIntegralExpectationLimit (D:Finset Site) (μ:Measure (ASEPFiniteRangeMarkedRealTimePath D)) [IsFiniteMeasure μ]
    (p:Site→ℝ) (hp:∀i,0≤p i) (i:{z:Site // z∈D}) (s d:NNReal):
    Tendsto (fun m:ℕ=>∫a,(∫v in 0..(d:ℝ),((asepFiniteRangeMarkedCountRateSup D p i m).1 (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal))).re) ∂μ)
      atTop (𝓝 (∫a,(∫v in 0..(d:ℝ),asepFiniteRangeMarkedRate D p i (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal))) ∂μ)):=by
  apply tendsto_integral_of_dominated_convergence (fun _=>(d:ℝ)*p i)
  · exact fun m=>(asepFiniteRangeMarkedRateTruncIntegralMeasurable D p i m s d).aestronglyMeasurable
  · exact integrable_const _
  · intro m
    apply Eventually.of_forall
    intro a
    have hn:0≤∫v in 0..(d:ℝ),((asepFiniteRangeMarkedCountRateSup D p i m).1 (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal))).re:=
      intervalIntegral.integral_nonneg_of_forall d.2 (fun v=>asepFiniteRangeMarkedCountRateSupNonneg D p hp i m _)
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    exact asepFiniteRangeMarkedCountRateIntegralBound D p hp i m a s d
  · exact Eventually.of_forall fun a=>asepFiniteRangeMarkedRateIntegralLimit D p hp i a s d

theorem asepFiniteRangeMarkedHistoryFullCountCompensation (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
(n:ℕ) (τ:Fin (n+1)→NNReal) (hτ:StrictMono τ) (d:NNReal)
    (A:Set (Fin (n+1)→(ASEPFiniteRangeMarkedState D))) (hA:MeasurableSet A) (i:{z:Site // z∈D}):
    let s:=τ (Fin.last n)
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let B:=(fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun j=>asepFiniteRangeMarkedJointRegularization D a (τ j)) ⁻¹' A
    (∫a in B,(∫v in 0..(d:ℝ),asepFiniteRangeMarkedRate D p i (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal))) ∂μ)=
    (∫a in B,(asepFiniteRangeMarkedCountRegularization D a (s+d) i:ℝ) ∂μ)-
    (∫a in B,(asepFiniteRangeMarkedCountRegularization D a s i:ℝ) ∂μ):=by
  dsimp only
  let s:=τ (Fin.last n)
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let B:=(fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun j=>asepFiniteRangeMarkedJointRegularization D a (τ j)) ⁻¹' A
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  have hL:=asepFiniteRangeMarkedRateIntegralExpectationLimit D (μ.restrict B) p hp i s d
  have hR:=(asepFiniteRangeMarkedCountTruncExpectationLimit D ρ hρ hρ1 p hp i (s+d) B).sub
    (asepFiniteRangeMarkedCountTruncExpectationLimit D ρ hρ hρ1 p hp i s B)
  have hE:∀m:ℕ,
      (∫a in B,(∫v in 0..(d:ℝ),((asepFiniteRangeMarkedCountRateSup D p i m).1 (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal))).re) ∂μ)=
      (∫a in B,((asepFiniteRangeMarkedCountTruncSup D i m).1 (asepFiniteRangeMarkedJointRegularization D a (s+d))).re ∂μ)-
      (∫a in B,((asepFiniteRangeMarkedCountTruncSup D i m).1 (asepFiniteRangeMarkedJointRegularization D a s)).re ∂μ):=
    fun m=>asepFiniteRangeMarkedHistoryTruncCompensation D ρ hρ hρ1 p hp n τ hτ d A hA i m
  exact tendsto_nhds_unique hL (hR.congr' (Eventually.of_forall fun m=>(hE m).symm))

#print axioms asepFiniteRangeMarkedCountTruncExpectationLimit
#print axioms asepFiniteRangeMarkedRateIntegralExpectationLimit
#print axioms asepFiniteRangeMarkedHistoryFullCountCompensation
end
end ASEPTwoPin
