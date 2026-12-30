import ASEP1DTagWeightedCompensation
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualTagArrowScore_physicalAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,0<t→∀i:{z:Site//z∈embeddedSupport S},
      actualTagArrowScore S i a t=if legalArrowAt S a t (tagLeft S a t) i.val.1 then 1 else 0:=by
  filter_upwards [asepFiniteRangeMarkedExactTagJumpAE (embeddedSupport S) ρ hρ hρ1 (embeddedRate p) (embeddedRate_nonneg p hp)] with a hj
  intro t ht i
  obtain ⟨c,L,hc,hL,hjump⟩:=hj t ht
  have hcL:leftConstantAt (tagArrowCount S i a) t (c i:ℝ):=by
    obtain ⟨l,hl,hC⟩:=hc
    exact ⟨l,hl,fun v hv hvt=>by unfold tagArrowCount;rw [hC v hv hvt]⟩
  unfold actualTagArrowScore
  rw [localLeftValue_eq _ _ hcL]
  let X:=tagPositionCount S c
  let ζ:=labOccupation X (lineConfig L)
  obtain ⟨hleft,hleft'⟩:=actualLabLeft S a t c L hc hL
  have hXL:tagLeft S a t=X:=localLeftValue_eq _ _ hleft
  have hζL:labLeft S a t=ζ:=funext fun x=>localLeftValue_eq _ _ (hleft' x)
  rcases hjump with he|⟨j,⟨hj,hg,hjoint⟩,hu⟩
  · have hpos:tagPosition S a t=X:=by unfold tagPosition X;rw [he]
    have hno:¬legalArrowAt S a t (tagLeft S a t) i.val.1:=by
      intro H
      have H1:=legalArrow_departure S a t _ _ H
      rw [hXL,←hpos] at H1
      unfold actualLabOccupation labOccupation palmOccupation at H1
      simp at H1
    unfold tagArrowCount
    rw [he,sub_self,if_neg hno]
  · obtain ⟨d,hd,hd'⟩:=Finset.mem_map.mp j.2
    have hjz:j.val=lineSite d:=hd'.symm
    have hn:d≠0:=fun he=>hS (he▸hd)
    have hpos:tagPosition S a t=X+d:=by unfold tagPosition X;rw [hj,tagPositionCount_increment,hjz];rfl
    have henv:=congrArg Prod.fst hjoint
    change asepFiniteRangeMarkedEnvRegularization (embeddedSupport S) a t=(asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (j.val,none) (L,c)).1 at henv
    rw [asepFiniteRangeMarkedArrowEnvironment,hjz] at henv
    rw [hjz] at hg
    obtain ⟨h0,h1⟩:=tagGate_labLegal X d hn L hg
    have hocc:actualLabOccupation S a t=ordinaryJump ζ X (X+d):=by
      funext x
      unfold actualLabOccupation envAt ζ ordinaryJump
      rw [hpos,henv]
      exact actualAcceptedTagLabUpdate X d hn L hg x
    have hle:legalArrowAt S a t X d:=by unfold legalArrowAt;rw [hζL];exact ⟨hd,hn,h0,h1,hocc⟩
    have hI:legalArrowAt S a t (tagLeft S a t) i.val.1↔i=j:=by
      constructor
      · intro H
        have H1:=legalArrow_unique S a t X d (tagLeft S a t) i.val.1 hle H
        apply Subtype.ext
        obtain ⟨u,hu,heu⟩:=Finset.mem_map.mp i.2
        rw [←heu,hjz]
        change lineSite u=lineSite d
        congr 1
        have hi:u=i.val.1:=by rw [←heu];rfl
        omega
      · rintro rfl
        rw [hXL,hjz]
        exact hle
    unfold tagArrowCount
    rw [hj,asepFiniteRangeCountIncrementSubtype]
    by_cases H:i=j
    · subst j;rw [if_pos (hI.mpr rfl)];simp
    · rw [if_neg (fun h=>H (hI.mp h))]
      simp [H]
#print axioms actualTagArrowScore_physicalAE
end
end ASEP1D
