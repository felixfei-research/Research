import ASEP1DActualOrderLabelRegularity
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem actualAmbientGap_spacingAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,∀j:ℤ,
      actualOrderPosition S a t (j+1)-actualOrderPosition S a t j=(actualAmbientGap S a t j:ℤ)+1:=by
  filter_upwards [actualAmbientGap_shiftAE S hS ρ hρ hρ1 p hp] with a ha
  intro t j
  rw [ha t j]
  unfold actualOrderPosition
  have h:=orderPosition_step (envAt S a t) (j-actualOrderRank S a t)
  rw [show j+1-actualOrderRank S a t=j-actualOrderRank S a t+1 by omega]
  omega
def ambientGapBefore (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal) (j:ℤ):ℕ:=
  Int.toNat (orderPositionBefore S a t (j+1)-orderPositionBefore S a t j-1)
theorem actualAmbientGap_locallyRegAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀j:ℤ,
      (∀t:NNReal,0<t→leftConstantAt (fun v=>actualAmbientGap S a v j) t (ambientGapBefore S a t j))∧
      (∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→actualAmbientGap S a v j=actualAmbientGap S a t j):=by
  filter_upwards [actualOrderPosition_locallyRegAE S hS ρ hρ hρ1 p hp,actualAmbientGap_spacingAE S hS ρ hρ hρ1 p hp] with a hreg hspace
  intro j
  constructor
  · intro t ht
    obtain ⟨l,hl,hL⟩:=(hreg j).1 t ht
    obtain ⟨r,hr,hR⟩:=(hreg (j+1)).1 t ht
    refine ⟨max l r,max_lt hl hr,fun v hv hvt=>?_⟩
    have H:=hspace v j
    have H1:=hL v ((le_max_left _ _).trans_lt hv) hvt
    have H2:=hR v ((le_max_right _ _).trans_lt hv) hvt
    dsimp only at H1 H2
    rw [H1,H2] at H
    unfold ambientGapBefore
    dsimp only
    omega
  · intro t
    obtain ⟨l,hl,hL⟩:=(hreg j).2 t
    obtain ⟨r,hr,hR⟩:=(hreg (j+1)).2 t
    refine ⟨min l r,lt_min hl hr,fun v hv hvt=>?_⟩
    have H:=hspace v j
    rw [hL v hv (hvt.trans_le (min_le_left _ _)),hR v hv (hvt.trans_le (min_le_right _ _))] at H
    have Ht:=hspace t j
    omega
theorem actualAmbientGap_locallyFiniteAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀j:ℤ,∀T:NNReal,{t|t≤T∧localHasJump (fun v=>actualAmbientGap S a v j) t}.Finite:=by
  filter_upwards [actualAmbientGap_locallyRegAE S hS ρ hρ hρ1 p hp] with a ha
  intro j T
  exact localJumps_finite _ (fun t ht=>by obtain ⟨l,hl,hL⟩:=(ha j).1 t ht;exact ⟨l,hl,_,hL⟩) (ha j).2 T
#print axioms actualAmbientGap_spacingAE
#print axioms actualAmbientGap_locallyRegAE
#print axioms actualAmbientGap_locallyFiniteAE
end
end ASEP1D
