import ASEPActualPalmMarkedUntruncatedRate
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedCountTruncExpectationLimit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (i:Fin 4) (t:NNReal) (B:Set ActualPalmMarkedRealTimePath):
    Tendsto (fun m:ℕ=>∫a in B,((actualPalmMarkedCountTruncSup i m).1 (actualPalmMarkedJointRegularization a t)).re ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)
      atTop (𝓝 (∫a in B,(actualPalmMarkedCountRegularization a t i:ℝ) ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)):=by
  apply tendsto_integral_of_dominated_convergence (fun a=> (actualPalmMarkedCountRegularization a t i:ℝ))
  · intro m
    exact (Complex.continuous_re.measurable.comp ((actualPalmMarkedSupObservableMeasurable (actualPalmMarkedCountTruncSup i m)).comp (actualPalmMarkedJointRegularizationMeasurable t))).stronglyMeasurable.aestronglyMeasurable
  · exact (actualPalmMarkedCountIntegrable ρ hρ hρ1 p hp hpos i t).integrableOn
  · intro m
    apply Eventually.of_forall
    intro a
    rw [Real.norm_eq_abs,abs_of_nonneg (actualPalmMarkedCountTruncSupNonneg i m _),actualPalmMarkedCountTruncSupApply]
    change ((min (actualPalmMarkedCountRegularization a t i) m:ℕ):ℝ)≤_
    exact_mod_cast min_le_left _ _
  · apply Eventually.of_forall
    intro a
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (actualPalmMarkedCountRegularization a t i)] with m hm
    rw [actualPalmMarkedCountTruncSupApply]
    change ((actualPalmMarkedCountRegularization a t i:ℕ):ℝ)=((min (actualPalmMarkedCountRegularization a t i) m:ℕ):ℝ)
    rw [min_eq_left hm]

theorem actualPalmMarkedRateIntegralExpectationLimit (μ:Measure ActualPalmMarkedRealTimePath) [IsFiniteMeasure μ]
    (p:Fin 4→ℝ) (hp:∀i,0≤p i) (i:Fin 4) (s d:NNReal):
    Tendsto (fun m:ℕ=>∫a,(∫v in 0..(d:ℝ),((actualPalmMarkedCountRateSup p i m).1 (actualPalmMarkedJointRegularization a (s+v.toNNReal))).re) ∂μ)
      atTop (𝓝 (∫a,(∫v in 0..(d:ℝ),actualPalmMarkedRate p i (actualPalmMarkedJointRegularization a (s+v.toNNReal))) ∂μ)):=by
  apply tendsto_integral_of_dominated_convergence (fun _=>(d:ℝ)*p i)
  · exact fun m=>(actualPalmMarkedRateTruncIntegralMeasurable p i m s d).aestronglyMeasurable
  · exact integrable_const _
  · intro m
    apply Eventually.of_forall
    intro a
    have hn:0≤∫v in 0..(d:ℝ),((actualPalmMarkedCountRateSup p i m).1 (actualPalmMarkedJointRegularization a (s+v.toNNReal))).re:=
      intervalIntegral.integral_nonneg_of_forall d.2 (fun v=>actualPalmMarkedCountRateSupNonneg p hp i m _)
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    exact actualPalmMarkedCountRateIntegralBound p hp i m a s d
  · exact Eventually.of_forall fun a=>actualPalmMarkedRateIntegralLimit p hp i a s d

theorem actualPalmMarkedHistoryFullCountCompensation (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (n:ℕ) (τ:Fin (n+1)→NNReal) (hτ:StrictMono τ) (d:NNReal)
    (A:Set (Fin (n+1)→ActualPalmMarkedState)) (hA:MeasurableSet A) (i:Fin 4):
    let s:=τ (Fin.last n)
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    let B:=(fun a:ActualPalmMarkedRealTimePath=>fun j=>actualPalmMarkedJointRegularization a (τ j)) ⁻¹' A
    (∫a in B,(∫v in 0..(d:ℝ),actualPalmMarkedRate p i (actualPalmMarkedJointRegularization a (s+v.toNNReal))) ∂μ)=
    (∫a in B,(actualPalmMarkedCountRegularization a (s+d) i:ℝ) ∂μ)-
    (∫a in B,(actualPalmMarkedCountRegularization a s i:ℝ) ∂μ):=by
  dsimp only
  let s:=τ (Fin.last n)
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let B:=(fun a:ActualPalmMarkedRealTimePath=>fun j=>actualPalmMarkedJointRegularization a (τ j)) ⁻¹' A
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  have hL:=actualPalmMarkedRateIntegralExpectationLimit (μ.restrict B) p hp i s d
  have hR:=(actualPalmMarkedCountTruncExpectationLimit ρ hρ hρ1 p hp hpos i (s+d) B).sub
    (actualPalmMarkedCountTruncExpectationLimit ρ hρ hρ1 p hp hpos i s B)
  have hE:∀m:ℕ,
      (∫a in B,(∫v in 0..(d:ℝ),((actualPalmMarkedCountRateSup p i m).1 (actualPalmMarkedJointRegularization a (s+v.toNNReal))).re) ∂μ)=
      (∫a in B,((actualPalmMarkedCountTruncSup i m).1 (actualPalmMarkedJointRegularization a (s+d))).re ∂μ)-
      (∫a in B,((actualPalmMarkedCountTruncSup i m).1 (actualPalmMarkedJointRegularization a s)).re ∂μ):=
    fun m=>actualPalmMarkedHistoryTruncCompensation ρ hρ hρ1 p hp hpos n τ hτ d A hA i m
  exact tendsto_nhds_unique hL (hR.congr' (Eventually.of_forall fun m=>(hE m).symm))

#print axioms actualPalmMarkedCountTruncExpectationLimit
#print axioms actualPalmMarkedRateIntegralExpectationLimit
#print axioms actualPalmMarkedHistoryFullCountCompensation
end
end ASEPTwoPin
