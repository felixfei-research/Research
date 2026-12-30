import ASEP1DARelativeArrowJumpSum
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def ambientWeightedCountCutoff (S:Finset ℤ) (F:(ℤ→Bool)→ℝ) (φ:ℝ→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t:NNReal) (K:ℕ):ℝ:=
  ∑i:{z:Site//z∈embeddedSupport S},∑b∈Finset.Icc (-(K:ℤ)) (K:ℤ),
    relativeArrowWeightedCount S b i a s t (fun v=>φ (ambientArrowCoefficientAdapted S b i.val.1 F a v))
theorem ambientJumpWeight_sum_legal (S:Finset ℤ) (F:(ℤ→Bool)→ℝ) (φ:ℝ→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (v:NNReal) (K:ℕ)
    (u z:ℤ) (h:legalArrowAt S a v u z):
    (∑i:{z:Site//z∈embeddedSupport S},∑b∈Finset.Icc (-(K:ℤ)) (K:ℤ),ambientJumpWeight S b i F φ a v)=
    if |u-tagLeft S a v|≤(K:ℤ) then φ (actualAmbientCylinder S F a v-ambientCylinderBefore S F a v) else 0:=by
  let j:{z:Site//z∈embeddedSupport S}:=⟨lineSite z,Finset.mem_map.mpr ⟨z,h.1,rfl⟩⟩
  let b0:=u-tagLeft S a v
  have hj:j.val.1=z:=rfl
  have he:∀i:{z:Site//z∈embeddedSupport S},∀b:ℤ,legalArrowAt S a v (tagLeft S a v+b) i.val.1↔i=j∧b=b0:=by
    intro i b
    constructor
    · intro H
      have H1:=legalArrow_unique S a v (tagLeft S a v+b) i.val.1 u z H h
      refine ⟨?_,by unfold b0;omega⟩
      apply Subtype.ext
      rw [embeddedDirection_line S i,H1.2]
    · rintro ⟨rfl,rfl⟩
      rw [hj,show tagLeft S a v+b0=u by unfold b0;omega]
      exact h
  rw [Finset.sum_eq_single j]
  · by_cases hb:|b0|≤(K:ℤ)
    · have hm:b0∈Finset.Icc (-(K:ℤ)) (K:ℤ):=by rw [Finset.mem_Icc];exact abs_le.mp hb
      rw [Finset.sum_eq_single b0]
      · unfold ambientJumpWeight
        rw [if_pos ((he j b0).mpr ⟨rfl,rfl⟩)]
        exact (if_pos hb).symm
      · intro b hb hne
        unfold ambientJumpWeight
        rw [if_neg (fun H=>hne ((he j b).mp H).2)]
      · exact fun H=>False.elim (H hm)
    · rw [Finset.sum_eq_zero]
      · exact (if_neg hb).symm
      · intro b hm
        unfold ambientJumpWeight
        apply if_neg
        intro H
        obtain ⟨_,rfl⟩:=(he j b).mp H
        exact hb (abs_le.mpr (Finset.mem_Icc.mp hm))
  · intro i hi hne
    apply Finset.sum_eq_zero;intro b hb
    unfold ambientJumpWeight
    rw [if_neg (fun H=>hne ((he i b).mp H).1)]
  · simp
theorem actualAmbientCylinderJump_legalAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (R:ℤ) (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀v:NNReal,0<v→localHasJump (actualAmbientCylinder S F a) v→∃u z,legalArrowAt S a v u z:=by
  filter_upwards [actualAmbientCylinder_jumpAE S hS ρ hρ hρ1 p hp F,actualAmbientCylinder_locallyRegAE S hS ρ hρ hρ1 p hp R F hF,actualLabJump_leftValueAE S hS ρ hρ hρ1 p hp] with a hj hr hl
  intro v hv h
  rcases hl v hv with H|⟨z,hz,u,hn,ha,hb,hc,hd⟩
  · have hF:=hj v hv |>.1 H.2
    rw [localHasJump_iff_leftValue _ _ ⟨_,hr.1 v hv⟩,localLeftValue_eq _ _ (hr.1 v hv)] at h
    exact False.elim (h hF)
  · exact ⟨u,z,hz,hn,ha,hb,hc⟩
#print axioms ambientJumpWeight_sum_legal
#print axioms actualAmbientCylinderJump_legalAE
end
end ASEP1D
