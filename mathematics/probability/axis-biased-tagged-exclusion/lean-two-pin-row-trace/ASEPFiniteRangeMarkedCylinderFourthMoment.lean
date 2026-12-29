import ASEPFiniteRangeMarkedCylinderFourthStep
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeMarkedCylinderIncrementSecondBound (D:Finset Site) (hD0:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (r s:NNReal) (hrs:r≤s):
    (∫a,(asepFiniteRangeMarkedEnvMartingale D ρ p V g s a-asepFiniteRangeMarkedEnvMartingale D ρ p V g r a)^2
      ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)≤((s-r:NNReal):ℝ)*‖asepFiniteRangeMarkedCylinderBracketObs D ρ p V g‖:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  have H:=asepFiniteRangeMarkedCylinderConditionalSquare D hD0 ρ hρ hρ1 p hp hpos V g hg hR r (s-r) (fun _=>1)
    stronglyMeasurable_const 1 zero_le_one (Eventually.of_forall fun _=>⟨zero_le_one,le_rfl⟩)
  dsimp only at H
  simpa only [add_tsub_cancel_of_le hrs,one_mul,integral_const,measureReal_univ_eq_one,one_smul,mul_one] using H

theorem asepFiniteRangeMarkedCylinderIncrementFourthBound (D:Finset Site) (hD0:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (r s:NNReal) (hrs:r≤s):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let K:=asepFiniteRangeMarkedCylinderIncrementBoundConst D ρ p V g
    let C:=‖asepFiniteRangeMarkedCylinderBracketObs D ρ p V g‖
    (∫a,(asepFiniteRangeMarkedEnvMartingale D ρ p V g s a-asepFiniteRangeMarkedEnvMartingale D ρ p V g r a)^4 ∂μ)≤
      4*C^2*((s-r:NNReal):ℝ)^2+3*K^2*C*((s-r:NNReal):ℝ):=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let M:=asepFiniteRangeMarkedEnvMartingale D ρ p V g
  let K:=asepFiniteRangeMarkedCylinderIncrementBoundConst D ρ p V g
  let C:=‖asepFiniteRangeMarkedCylinderBracketObs D ρ p V g‖
  have hC:0≤C:=norm_nonneg _
  have H (d:NNReal) (hd:d≤1) (n:ℕ):
      (∫a,(M (r+(n:NNReal)*d) a-M r a)^4 ∂μ)≤4*C^2*((n:ℝ)*(d:ℝ))^2+3*K^2*C*((n:ℝ)*(d:ℝ)):=by
    induction n with
    | zero=>simp
    | succ n ih=>
      let t:=r+(n:NNReal)*d
      have hrt:r≤t:=le_add_of_nonneg_right (zero_le _)
      have hstep:=asepFiniteRangeMarkedCylinderFourthStep D hD0 ρ hρ hρ1 p hp hpos V g hg hR r t d hrt hd
      dsimp only at hstep
      have h2:=asepFiniteRangeMarkedCylinderIncrementSecondBound D hD0 ρ hρ hρ1 p hp hpos V g hg hR r t hrt
      have he:t-r=(n:NNReal)*d:=by unfold t;exact add_tsub_cancel_left _ _
      rw [he,NNReal.coe_mul,NNReal.coe_natCast] at h2
      have he':r+((n+1:ℕ):NNReal)*d=t+d:=by unfold t;push_cast;ring
      rw [he',Nat.cast_succ]
      change (∫a,(M (t+d) a-M r a)^4 ∂μ)≤_
      apply hstep.trans
      change (∫a,(M t a-M r a)^4 ∂μ)+8*((d:ℝ)*C)*(∫a,(M t a-M r a)^2 ∂μ)+3*K^2*((d:ℝ)*C)≤_
      have h2':(∫a,(M t a-M r a)^2 ∂μ)≤(n:ℝ)*(d:ℝ)*C:=h2
      have h3:=mul_le_mul_of_nonneg_left h2' (by positivity:0≤8*((d:ℝ)*C))
      have hi:(∫a,(M t a-M r a)^4 ∂μ)≤4*C^2*((n:ℝ)*(d:ℝ))^2+3*K^2*C*((n:ℝ)*(d:ℝ)):=ih
      nlinarith only [h3,hi,sq_nonneg (C*(d:ℝ))]
  obtain ⟨n,hn⟩:=exists_nat_ge (s-r:NNReal)
  let d:NNReal:=(s-r)/((n:NNReal)+1)
  have hnp:0<((n:NNReal)+1):=by positivity
  have hd:d≤1:=by unfold d;apply (div_le_one hnp).mpr;exact hn.trans (by simp)
  have he:((n:NNReal)+1)*d=s-r:=by unfold d;field_simp
  have hh:=H d hd (n+1)
  rw [Nat.cast_succ,he,add_tsub_cancel_of_le hrs] at hh
  have hE:((n:ℝ)+1)*(d:ℝ)=((s-r:NNReal):ℝ):=by exact_mod_cast he
  rw [Nat.cast_succ,hE] at hh
  exact hh

#print axioms asepFiniteRangeMarkedCylinderIncrementSecondBound
#print axioms asepFiniteRangeMarkedCylinderIncrementFourthBound
end
end ASEPTwoPin
