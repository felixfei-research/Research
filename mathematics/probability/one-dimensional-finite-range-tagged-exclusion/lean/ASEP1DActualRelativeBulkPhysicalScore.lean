import ASEP1DActualRelativeBulkScore
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 14000000
theorem actualRelativeBulkScore_physicalAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,0<t→∀b w:ℤ,b≠0→
      actualRelativeBulkScore S b w a t=if legalArrowAt S a t (tagLeft S a t+b) w then 1 else 0:=by
  filter_upwards [asepFiniteRangeMarkedExactTagJumpAE (embeddedSupport S) ρ hρ hρ1 (embeddedRate p) (embeddedRate_nonneg p hp),
      bulkPathPhysicalAE (embeddedSupport S) ρ hρ hρ1 (embeddedRate p) (embeddedRate_nonneg p hp)] with a hj hb
  intro t ht b w hb0
  obtain ⟨c,L,hc,hL,hjump⟩:=hj t ht
  rw [actualRelativeBulkScore_ofJoint S b w a t c L hc hL]
  let X:=tagPositionCount S c
  let ζ:=labOccupation X (lineConfig L)
  obtain ⟨hleft,hleft'⟩:=actualLabLeft S a t c L hc hL
  have hXL:tagLeft S a t=X:=localLeftValue_eq _ _ hleft
  have hζL:labLeft S a t=ζ:=funext fun x=>localLeftValue_eq _ _ (hleft' x)
  rcases hjump with he|⟨i,⟨hi,hg,hjoint⟩,hu⟩
  · have hpos:tagPosition S a t=X:=by unfold tagPosition X;rw [he]
    by_cases henv:asepFiniteRangeMarkedEnvRegularization (embeddedSupport S) a t=L
    · have hJ:asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a t=(L,c):=Prod.ext henv he
      rw [hJ,relativeBulkCountTest_self]
      have hζ:actualLabOccupation S a t=labLeft S a t:=by unfold actualLabOccupation envAt;rw [hζL,hpos,henv]
      rw [if_neg (show ¬legalArrowAt S a t (tagLeft S a t+b) w from fun h=>noLegalArrow_if_unchanged S a t hζ ⟨(tagLeft S a t+b,w),h⟩)]
    · obtain ⟨x,hx⟩:∃x,asepFiniteRangeMarkedEnvRegularization (embeddedSupport S) a t x≠L x:=by
        by_contra! h;exact henv (funext h)
      obtain ⟨⟨z,a0⟩,hcan,hu'⟩:=hb t ht c L hc hL he x hx
      obtain ⟨z',hz',hz''⟩:=Finset.mem_biUnion.mp hcan
      have hz:z=z':=by
        simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hz''
        rcases hz'' with h|h <;> exact h.1
      subst z'
      obtain ⟨d,hd,hd'⟩:=Finset.mem_map.mp hz'
      have hdz:z=lineSite d:=hd'.symm
      subst z
      change asepFiniteRangeMarkedEnvRegularization (embeddedSupport S) a t=asepFiniteRangeArrowUpdate (lineSite d,some a0) L at hu'
      have hn:d≠0:=fun he=>hS (he▸hd)
      have hg':asepFiniteRangeArrowGate (lineSite d,some a0) L=true:=by
        by_contra! hg';exact henv (hu'.trans (by simp [asepFiniteRangeArrowUpdate,hg']))
      have hJ:asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a t=
          asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite d,some a0) (L,c):=by
        apply Prod.ext
        · exact hu'.trans (asepFiniteRangeMarkedArrowEnvironment (embeddedSupport S) (lineSite d,some a0) (L,c)).symm
        · funext i
          rw [asepFiniteRangeMarkedArrowCount]
          simpa using congrFun he i
      rcases a0 with ⟨u,v⟩
      by_cases hv:v=0
      · subst v
        have hlegal:=bulkGate_labLegal X d u L hg'
        have hocc:actualLabOccupation S a t=ordinaryJump ζ (X+u) (X+u+d):=by
          funext x
          unfold actualLabOccupation envAt ζ ordinaryJump
          rw [hpos,hu']
          change labOccupation X (lineConfig (asepFiniteRangeArrowUpdate (lineSite d,some (lineSite u)) L)) x=_
          rw [actualAcceptedBulkLabUpdate X d u x hn L hg']
          split_ifs <;> simp_all <;> omega
        have hle:legalArrowAt S a t (X+u) d:=by
          unfold legalArrowAt;rw [hζL];exact ⟨hd,hn,hlegal.2.2.1,hlegal.2.2.2,hocc⟩
        rw [hJ]
        change relativeBulkCountTest S b w (L,c) (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite d,some (lineSite u)) (L,c))=_
        rw [relativeBulkCountTest_bulk S b w u d hn]
        have hg0:bulkGate d u (lineConfig L)=true:=by exact (bulkGate_line d u L).symm.trans hg'
        have H:legalArrowAt S a t (tagLeft S a t+b) w↔d=w∧u=b:=by
          constructor
          · intro H
            have h:=legalArrow_unique S a t (X+u) d (tagLeft S a t+b) w hle H
            rw [hXL] at h;exact ⟨h.2,by omega⟩
          · rintro ⟨rfl,rfl⟩;simpa [hXL] using hle
        by_cases h:d=w∧u=b
        · obtain ⟨rfl,rfl⟩:=h;rw [if_pos (H.mpr ⟨rfl,rfl⟩)];simp [hg0]
        · rw [if_neg (fun h' => h ⟨h'.1,h'.2.1⟩),if_neg (fun h'=>h (H.mp h'))]
      · rw [hJ,relativeBulkCountTest_offline S b w d u v hv]
        have hζ:actualLabOccupation S a t=labLeft S a t:=by
          unfold actualLabOccupation envAt;rw [hζL,hpos,hu',bulk_update_offline d u v hv L]
        rw [if_neg (show ¬legalArrowAt S a t (tagLeft S a t+b) w from fun h=>noLegalArrow_if_unchanged S a t hζ ⟨(tagLeft S a t+b,w),h⟩)]
  · obtain ⟨d,hd,hd'⟩:=Finset.mem_map.mp i.2
    have hiz:i.val=lineSite d:=hd'.symm
    have hn:d≠0:=fun he=>hS (he▸hd)
    have hpos:tagPosition S a t=X+d:=by unfold tagPosition X;rw [hi,tagPositionCount_increment,hiz];rfl
    have henv:=congrArg Prod.fst hjoint
    change asepFiniteRangeMarkedEnvRegularization (embeddedSupport S) a t=(asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (i.val,none) (L,c)).1 at henv
    rw [asepFiniteRangeMarkedArrowEnvironment,hiz] at henv
    rw [hiz] at hg
    obtain ⟨h0,h1⟩:=tagGate_labLegal X d hn L hg
    have hocc:actualLabOccupation S a t=ordinaryJump ζ X (X+d):=by
      funext x
      unfold actualLabOccupation envAt ζ ordinaryJump
      rw [hpos,henv]
      exact actualAcceptedTagLabUpdate X d hn L hg x
    have hle:legalArrowAt S a t X d:=by unfold legalArrowAt;rw [hζL];exact ⟨hd,hn,h0,h1,hocc⟩
    rw [hjoint,hiz,relativeBulkCountTest_tag S b w d hd]
    rw [if_neg (fun h=>hb0 (by have H:=legalArrow_unique S a t X d (tagLeft S a t+b) w hle h;rw [hXL] at H;omega))]
#print axioms actualRelativeBulkScore_physicalAE
end
end ASEP1D
