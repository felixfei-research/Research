import ASEP1DOrderArrowIncrementSupport
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualAmbientEnvCoord_locallyRegAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀x:ℤ,
      (∀t:NNReal,0<t→leftConstantAt (fun v=>palmOccupation (actualAmbientOrderEnv S a v) x) t (palmOccupation (ambientOrderEnvBefore S a t) x))∧
      (∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→palmOccupation (actualAmbientOrderEnv S a v) x=palmOccupation (actualAmbientOrderEnv S a t) x):=by
  filter_upwards [actualAmbientOrderEnv_labAE S hS ρ hρ hρ1 p hp,ambientOrderEnvBefore_labAE S hS ρ hρ hρ1 p hp,actualOrderPosition_locallyRegAE S hS ρ hρ hρ1 p hp,actualLabLocallyRegAE S hS ρ hρ hρ1 p hp] with a he hL hp' hreg
  intro x
  constructor
  · intro t ht
    obtain ⟨l,hl,hpos⟩:=(hp' 0).1 t ht
    let y:=orderPositionBefore S a t 0+x
    obtain ⟨r,hr,c,hc⟩:=hreg.2.2.1 y t ht
    have hy:labLeft S a t y=c:=localLeftValue_eq _ _ ⟨r,hr,hc⟩
    refine ⟨max l r,max_lt hl hr,fun v hv hvt=>?_⟩
    dsimp only
    rw [he v x,hL t ht x]
    have H:=hpos v ((le_max_left _ _).trans_lt hv) hvt
    dsimp only at H
    rw [H]
    exact (hc v ((le_max_right _ _).trans_lt hv) hvt).trans hy.symm
  · intro t
    obtain ⟨l,hl,hpos⟩:=(hp' 0).2 t
    let y:=actualOrderPosition S a t 0+x
    obtain ⟨r,hr,hc⟩:=hreg.2.2.2 y t
    refine ⟨min l r,lt_min hl hr,fun v hv hvt=>?_⟩
    rw [he v x,he t x,hpos v hv (hvt.trans_le (min_le_left _ _))]
    exact hc v hv (hvt.trans_le (min_le_right _ _))
def ambientTagOffset (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℤ:=
  tagPosition S a t-actualOrderPosition S a t 0
def ambientTagOffsetBefore (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℤ:=
  tagLeft S a t-orderPositionBefore S a t 0
theorem ambientTagOffset_locallyRegAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,
      (∀t:NNReal,0<t→leftConstantAt (ambientTagOffset S a) t (ambientTagOffsetBefore S a t))∧
      (∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→ambientTagOffset S a v=ambientTagOffset S a t):=by
  filter_upwards [actualOrderPosition_locallyRegAE S hS ρ hρ hρ1 p hp,actualLabLocallyRegAE S hS ρ hρ hρ1 p hp] with a hp' hreg
  constructor
  · intro t ht
    obtain ⟨l,hl,hpos⟩:=(hp' 0).1 t ht
    obtain ⟨r,hr,X,hX⟩:=hreg.1 t ht
    have hXL:tagLeft S a t=X:=localLeftValue_eq _ _ ⟨r,hr,hX⟩
    refine ⟨max l r,max_lt hl hr,fun v hv hvt=>?_⟩
    unfold ambientTagOffset ambientTagOffsetBefore
    have H:=hpos v ((le_max_left _ _).trans_lt hv) hvt
    dsimp only at H
    rw [hX v ((le_max_right _ _).trans_lt hv) hvt,H,hXL]
  · intro t
    obtain ⟨l,hl,hpos⟩:=(hp' 0).2 t
    obtain ⟨r,hr,hX⟩:=hreg.2.1 t
    refine ⟨min l r,lt_min hl hr,fun v hv hvt=>?_⟩
    unfold ambientTagOffset
    rw [hX v hv (hvt.trans_le (min_le_right _ _)),hpos v hv (hvt.trans_le (min_le_left _ _))]
#print axioms actualAmbientEnvCoord_locallyRegAE
#print axioms ambientTagOffset_locallyRegAE
end
end ASEP1D
