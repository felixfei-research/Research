import ASEPActualPalmGlobalFirstChaosExponential
import ASEPFiniteRangeCloudEnvObservable
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem asepFiniteRangeFirstChaosStationaryExponential (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (f:GlobalCloudL2) (hf:∀B,B.card≠1→f B=0)
    (c:ℝ) (hc:|c| * (‖f‖+1)≤Real.sqrt (ρ*(1-ρ))) (t:NNReal):
    (∫⁻a,ENNReal.ofReal (Real.exp (c*asepFiniteRangeCloudEnvObs D ρ hρ hρ1 f a t))
      ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)≤ENNReal.ofReal (Real.exp (c^2*(‖f‖+1)^2)):=by
  unfold asepFiniteRangeCloudEnvObs
  let Y:=fun η:ActualPalmConfig=>ENNReal.ofReal (Real.exp (c*actualPalmCloudBernoulliRealLp ρ hρ hρ1 f η))
  have hY:Measurable Y:=ENNReal.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp (measurable_const.mul (Lp.stronglyMeasurable _).measurable))
  change (∫⁻a,Y (asepFiniteRangeMarkedEnvRegularization D a t) ∂_)≤_
  rw [(asepFiniteRangeMarkedEnvStationaryMeasurePreserving D hD ρ hρ hρ1 p hp hpos t).lintegral_comp
    hY]
  exact actualPalmFirstChaosGlobalExponential ρ hρ hρ1 f hf c hc

theorem asepFiniteRangeFirstChaosPathTail (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (f:GlobalCloudL2) (hf:∀B,B.card≠1→f B=0)
    (c:ℝ) (hc:0<c) (hcS:c*(‖f‖+1)≤Real.sqrt (ρ*(1-ρ))) (t:NNReal) (ε:ℝ):
    (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp) {a|ε < |asepFiniteRangeCloudEnvObs D ρ hρ hρ1 f a t| }≤
      ENNReal.ofReal (2*Real.exp (c^2*(‖f‖+1)^2-c*ε)):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let X:=fun a=>asepFiniteRangeCloudEnvObs D ρ hρ hρ1 f a t
  have hMeas:Measurable X:=(Lp.stronglyMeasurable _).measurable.comp (asepFiniteRangeMarkedEnvRegularizationMeasurable D t)
  have H (b:ℝ) (hb:b=c∨b= -c):μ {a|c*ε≤b*X a}≤ENNReal.ofReal (Real.exp (c^2*(‖f‖+1)^2-c*ε)):=by
    let Y:=fun a=>ENNReal.ofReal (Real.exp (b*X a))
    have hY:Measurable Y:=ENNReal.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp (measurable_const.mul hMeas))
    have hab:|b|=c:=by rcases hb with rfl|rfl <;> simp [abs_of_pos hc]
    have hb2:b^2=c^2:=by rcases hb with rfl|rfl <;> ring
    have hM:=asepFiniteRangeFirstChaosStationaryExponential D hD ρ hρ hρ1 p hp hpos f hf b (by rw [hab];exact hcS) t
    rw [hb2] at hM
    have hI:μ {a|c*ε≤b*X a}≤μ {a|ENNReal.ofReal (Real.exp (c*ε))≤Y a}:=by
      apply measure_mono
      intro a ha
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ha)
    apply hI.trans
    rw [Real.exp_sub,ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
    apply (ENNReal.le_div_iff_mul_le (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _)))) (Or.inl ENNReal.ofReal_ne_top)).mpr
    rw [mul_comm]
    exact (mul_meas_ge_le_lintegral hY _).trans hM
  have hS:{a|ε < |X a| }⊆{a|c*ε≤c*X a}∪{a|c*ε≤(-c)*X a}:=by
    intro a ha
    change ε < |X a| at ha
    rw [lt_abs] at ha
    rcases ha with h|h
    · exact Or.inl (mul_le_mul_of_nonneg_left h.le hc.le)
    · exact Or.inr (by change c*ε≤(-c)*X a;nlinarith [mul_le_mul_of_nonneg_left h.le hc.le])
  apply (measure_mono hS).trans
  apply (measure_union_le _ _).trans
  apply (add_le_add (H c (Or.inl rfl)) (H (-c) (Or.inr rfl))).trans_eq
  rw [←ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  congr 1;ring

theorem asepFiniteRangeFirstChaosFiniteGridTail (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (f:GlobalCloudL2) (hf:∀B,B.card≠1→f B=0)
    (c:ℝ) (hc:0<c) (hcS:c*(‖f‖+1)≤Real.sqrt (ρ*(1-ρ))) (I:Finset NNReal) (ε:ℝ):
    (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp) {a|∃t∈I,ε < |asepFiniteRangeCloudEnvObs D ρ hρ hρ1 f a t| }≤
      ENNReal.ofReal ((I.card:ℝ)*2*Real.exp (c^2*(‖f‖+1)^2-c*ε)):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let E:=fun t:NNReal=>{a|ε < |asepFiniteRangeCloudEnvObs D ρ hρ hρ1 f a t| }
  have he:{a|∃t∈I,ε < |asepFiniteRangeCloudEnvObs D ρ hρ hρ1 f a t| }=⋃t∈I,E t:=by ext a;simp [E]
  rw [he]
  apply (measure_biUnion_finset_le I E).trans
  apply (Finset.sum_le_sum (fun t _=>asepFiniteRangeFirstChaosPathTail D hD ρ hρ hρ1 p hp hpos f hf c hc hcS t ε)).trans_eq
  rw [Finset.sum_const,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
  congr 1;ring

#print axioms asepFiniteRangeFirstChaosStationaryExponential
#print axioms asepFiniteRangeFirstChaosPathTail
#print axioms asepFiniteRangeFirstChaosFiniteGridTail
end
end ASEPTwoPin
