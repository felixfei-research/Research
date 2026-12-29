import ASEPActualPalmMarkedRealTimeCountJumpBound
import ASEPActualPalmMarkedRightCountRegularity
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedCountBelowRightAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (t:NNReal) (i:Fin 4):
    ∀ᵐ a ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,
      (actualPalmMarkedPathState a t).2 i≤actualPalmMarkedRightCount a t i:=by
  have H:∀ᵐ a ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,
      ∀q:ℚ,t<actualPalmMarkedRatTime q→(actualPalmMarkedPathState a t).2≤(actualPalmMarkedPathState a (actualPalmMarkedRatTime q)).2:=by
    rw [ae_all_iff]
    intro q
    by_cases h:t<actualPalmMarkedRatTime q
    · filter_upwards [actualPalmMarkedRealTimeCountUpAE ρ hρ hρ1 p hp _ _ h.le] with a ha
      exact fun _=>ha
    · exact ae_of_all _ fun _ hx=>False.elim (h hx)
  filter_upwards [H] with a ha
  obtain ⟨q,hq,he⟩:=actualPalmMarkedRightCountAttained a t i
  rw [←he]
  exact ha q hq i

theorem actualPalmMarkedRightCountModificationAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:NNReal) (i:Fin 4):
    ∀ᵐ a ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,
      actualPalmMarkedRightCount a t i=(actualPalmMarkedPathState a t).2 i:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let A:Set ActualPalmMarkedRealTimePath:={a|actualPalmMarkedRightCount a t i≠(actualPalmMarkedPathState a t).2 i}
  have hA:μ A=0:=by
    apply le_antisymm _ bot_le
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    change μ A≤(0:ENNReal)+↑ε
    rw [zero_add]
    let P:=∑j:Fin 4,p j
    have hP:0≤P:=Finset.sum_nonneg fun j _=>hp j
    let δ:NNReal:=⟨(ε:ℝ)/(P+1),by positivity⟩
    have hδ:0<δ:=by change 0<(ε:ℝ)/(P+1);positivity
    obtain ⟨q,hq,hq'⟩:=actualPalmMarkedRatDense t (t+δ) (by exact lt_add_of_pos_right _ hδ)
    let B:Set ActualPalmMarkedRealTimePath:={a|(actualPalmMarkedPathState a t).2≠(actualPalmMarkedPathState a (actualPalmMarkedRatTime q)).2}
    have HAB:μ A≤μ B:=by
      apply measure_mono_ae
      filter_upwards [actualPalmMarkedCountBelowRightAE ρ hρ hρ1 p hp t i] with a ha
      intro hA
      change actualPalmMarkedRightCount a t i≠(actualPalmMarkedPathState a t).2 i at hA
      change (actualPalmMarkedPathState a t).2≠(actualPalmMarkedPathState a (actualPalmMarkedRatTime q)).2
      intro hB
      apply hA
      have H:=actualPalmMarkedRightCountLe a t i q hq
      rw [←hB] at H
      exact le_antisymm H ha
    calc
      μ A≤μ B:=HAB
      _≤ENNReal.ofReal (P*((actualPalmMarkedRatTime q:ℝ)-(t:ℝ))):=actualPalmMarkedRealTimeCountChangeBound ρ hρ hρ1 p hp t _ hq.le
      _≤ε:=by
        rw [←ENNReal.ofReal_coe_nnreal]
        apply ENNReal.ofReal_le_ofReal
        have hD:(actualPalmMarkedRatTime q:ℝ)-(t:ℝ)≤δ:=by
          have H:(actualPalmMarkedRatTime q:ℝ)<(t:ℝ)+(δ:ℝ):=by exact_mod_cast hq'
          linarith
        have H:=mul_le_mul_of_nonneg_left hD hP
        have he:P*(δ:ℝ)≤ε:=by
          change P*((ε:ℝ)/(P+1))≤(ε:ℝ)
          rw [←mul_div_assoc]
          apply (div_le_iff₀ (show 0<P+1 by linarith)).mpr
          nlinarith [show 0≤(ε:ℝ) by positivity] 
        exact H.trans he
  rw [ae_iff]
  exact hA

#print axioms actualPalmMarkedCountBelowRightAE
#print axioms actualPalmMarkedRightCountModificationAE
end
end ASEPTwoPin
