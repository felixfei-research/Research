import ASEP1DRelativeArrowWeighted
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem embeddedDirection_line (S:Finset ℤ) (i:{z:Site//z∈embeddedSupport S}):i.val=lineSite i.val.1:=by
  obtain ⟨z,hz,he⟩:=Finset.mem_map.mp i.2
  rw [←he];rfl
theorem relativeArrowRateAt_physical (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (b:ℤ) (i:{z:Site//z∈embeddedSupport S}) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):
    relativeArrowRateAt S p b i a t=
      if palmOccupation (envAt S a t) b=true∧palmOccupation (envAt S a t) (b+i.val.1)=false then p i.val.1 else 0:=by
  by_cases hb:b=0
  · subst b
    unfold relativeArrowRateAt actualTagArrowRateAt
    simp only [if_pos rfl,asepFiniteRangeMarkedRate,palmOccupation,zero_add,true_and]
    have hi:=embeddedDirection_line S i
    have h0:i.val.1≠0:=fun H=>hS (H ▸ embeddedDirection_mem S i)
    simp only [h0,if_false]
    change (if asepFiniteRangeArrowGate (i.val,none) (asepFiniteRangeMarkedEnvRegularization (embeddedSupport S) a t)=true then embeddedRate p i else 0)=_
    have hGate:asepFiniteRangeArrowGate (i.val,none) (asepFiniteRangeMarkedEnvRegularization (embeddedSupport S) a t)= !(lineConfig (asepFiniteRangeMarkedEnvRegularization (embeddedSupport S) a t) (squeeze i.val.1)):=by
      conv_lhs => rw [hi]
      exact tag_gate_line _ _
    rw [hGate]
    have hRate:embeddedRate p i=p i.val.1:=by unfold embeddedRate;rw [hi];rfl
    simp [envAt,hRate]
  · unfold relativeArrowRateAt actualRelativeBulkRateAt relativeBulkRate bulkGate
    rw [if_neg hb]
    by_cases h:b= -i.val.1
    · have H:b+i.val.1=0:=by omega
      simp [h,H,palmOccupation]
    · have H:b+i.val.1≠0:=by omega
      simp [hb,h,H,palmOccupation,Bool.and_eq_true]
theorem relativeArrowRateAt_ambientAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,∀b:ℤ,∀i:{z:Site//z∈embeddedSupport S},
      relativeArrowRateAt S p b i a t=if palmOccupation (actualAmbientOrderEnv S a t) (ambientTagOffset S a t+b)=true∧
        palmOccupation (actualAmbientOrderEnv S a t) (ambientTagOffset S a t+b+i.val.1)=false then p i.val.1 else 0:=by
  filter_upwards [actualAmbientOrderEnv_labAE S hS ρ hρ hρ1 p hp] with a ha
  intro t b i
  rw [relativeArrowRateAt_physical S hS,ha,ha]
  unfold ambientTagOffset actualLabOccupation labOccupation
  rw [show actualOrderPosition S a t 0+(tagPosition S a t-actualOrderPosition S a t 0+b)-tagPosition S a t=b by ring]
  rw [show actualOrderPosition S a t 0+(tagPosition S a t-actualOrderPosition S a t 0+b+i.val.1)-tagPosition S a t=b+i.val.1 by ring]
#print axioms embeddedDirection_line
#print axioms relativeArrowRateAt_physical
#print axioms relativeArrowRateAt_ambientAE
end
end ASEP1D
