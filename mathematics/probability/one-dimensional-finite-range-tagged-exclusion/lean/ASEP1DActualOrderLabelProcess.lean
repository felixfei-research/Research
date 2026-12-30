import ASEP1DActualGapInfiniteAllTime
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def actualLabLabel (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal) (x:ℤ):ℤ:=
  labIntervalCount S a 0 x t-actualNetCurrent S a 0 t
def actualOrderPosition (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal) (j:ℤ):ℤ:=
  tagPosition S a t+orderPosition (envAt S a t) (j-actualOrderRank S a t)
def actualAmbientOrderEnv (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℤ→Bool:=
  orderReroot (envAt S a t) (-actualOrderRank S a t)
def actualAmbientGap (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal) (j:ℤ):ℕ:=
  gapSequence (actualAmbientOrderEnv S a t) j
theorem actualOrderRank_initial (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,actualOrderRank S a 0=0:=by
  filter_upwards [tagPosition_initial S ρ hρ hρ1 p hp] with a ha
  unfold actualOrderRank
  rw [ha,actualNetCurrent_initial];simp [labIntervalCount,orderedIntervalCount_same]
theorem actualLabIntervalCount_relative (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal) (x y:ℤ):
    labIntervalCount S a (tagPosition S a t+x) (tagPosition S a t+y) t=
      orderedIntervalCount (palmOccupation (envAt S a t)) x y:=by
  let X:=tagPosition S a t
  have H:=orderedIntervalCount_translate X x y (actualLabOccupation S a t)
  unfold labIntervalCount
  rw [←H]
  congr 1
  funext z
  change palmOccupation (envAt S a t) (X+z-X)=palmOccupation (envAt S a t) z
  rw [show X+z-X=z by omega]
theorem actualOrderLabel_exactAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,∀j:ℤ,
      actualLabOccupation S a t (actualOrderPosition S a t j)=true∧
      actualLabLabel S a t (actualOrderPosition S a t j)=j:=by
  filter_upwards [actualEnvInfiniteAllTime S hS ρ hρ hρ1 p hp] with a ha
  intro t j
  let X:=tagPosition S a t
  let η:=envAt S a t
  let R:=actualOrderRank S a t
  let z:=orderPosition η (j-R)
  have hocc:=orderPosition_occupied η (ha t).1 (ha t).2 (j-R)
  have he:=orderPosition_count η (ha t).1 (ha t).2 (j-R)
  constructor
  · change palmOccupation η (X+z-X)=true
    rw [show X+z-X=z by omega]
    exact hocc
  · have hC:=actualLabIntervalCount_relative S a t 0 z
    rw [add_zero] at hC
    change labIntervalCount S a X (X+z) t=orderedIntervalCount (palmOccupation η) 0 z at hC
    rw [show orderedIntervalCount (palmOccupation η) 0 z=j-R from he] at hC
    have hA:=orderedIntervalCount_add (actualLabOccupation S a t) 0 X (X+z)
    change labIntervalCount S a 0 X t+labIntervalCount S a X (X+z) t=labIntervalCount S a 0 (X+z) t at hA
    change labIntervalCount S a 0 (X+z) t-actualNetCurrent S a 0 t=j
    unfold R actualOrderRank at hC
    change labIntervalCount S a X (X+z) t=j-(labIntervalCount S a 0 X t-actualNetCurrent S a 0 t) at hC
    omega
theorem actualOrderPosition_enumerationAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,
      StrictMono (actualOrderPosition S a t) ∧
      (∀x:ℤ,actualLabOccupation S a t x=true↔∃!j:ℤ,actualOrderPosition S a t j=x):=by
  filter_upwards [actualEnvInfiniteAllTime S hS ρ hρ hρ1 p hp,actualOrderLabel_exactAE S hS ρ hρ hρ1 p hp] with a ha hl
  intro t
  have hmono:StrictMono (actualOrderPosition S a t):=by
    intro i j hij
    unfold actualOrderPosition
    exact add_lt_add_left (orderPosition_strictMono _ (sub_lt_sub_right hij _)) _
  refine ⟨hmono,?_⟩
  intro x;constructor
  · intro hx
    have he:palmOccupation (envAt S a t) (x-tagPosition S a t)=true:=hx
    obtain ⟨k,hk,_⟩:=(orderPosition_enumerates _ (ha t).1 (ha t).2 _).mp he
    let j:=k+actualOrderRank S a t
    have hj:actualOrderPosition S a t j=x:=by
      unfold actualOrderPosition j;rw [add_sub_cancel_right,hk];omega
    exact ⟨j,hj,fun l he=>hmono.injective (he.trans hj.symm)⟩
  · rintro ⟨j,rfl,_⟩
    exact (hl t j).1
theorem actualAmbientGap_shiftAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,∀j:ℤ,
      actualAmbientGap S a t j=gapSequence (envAt S a t) (j-actualOrderRank S a t):=by
  filter_upwards [actualEnvInfiniteAllTime S hS ρ hρ hρ1 p hp] with a ha
  intro t j
  unfold actualAmbientGap actualAmbientOrderEnv
  rw [gapSequence_reroot _ _ _ (ha t).1 (ha t).2];congr 1;omega
#print axioms actualOrderRank_initial
#print axioms actualLabIntervalCount_relative
#print axioms actualOrderLabel_exactAE
#print axioms actualOrderPosition_enumerationAE
#print axioms actualAmbientGap_shiftAE
end
end ASEP1D
