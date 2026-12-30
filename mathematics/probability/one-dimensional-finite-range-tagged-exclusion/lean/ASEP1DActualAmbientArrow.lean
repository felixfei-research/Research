import ASEP1DActualOrderLabelJump
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def orderArrowCandidate (ζ:ℤ→Bool) (u z x:ℤ):Prop:=
  x∈Finset.Icc (min u (u+z)) (max u (u+z))∧
  ordinaryJump ζ u (u+z) x=true∧orderedIntervalCount ζ 0 x-jumpCurrent x u (u+z)=0
def orderArrowShift (ζ:ℤ→Bool) (u z:ℤ):ℤ:=
  if 0<min u (u+z)∨max u (u+z)<0 then 0 else
  if h:∃x,orderArrowCandidate ζ u z x then Classical.choose h else 0
def orderArrowUpdate (η:ℤ→Bool) (u z:ℤ):ℤ→Bool:=
  if palmOccupation η u=true∧palmOccupation η (u+z)=false then
    fun x=>ordinaryJump (palmOccupation η) u (u+z) (orderArrowShift (palmOccupation η) u z+unsqueeze x) else η
theorem actualAmbientOrderEnv_labAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,∀x:ℤ,
      palmOccupation (actualAmbientOrderEnv S a t) x=actualLabOccupation S a t (actualOrderPosition S a t 0+x):=by
  filter_upwards [actualEnvInfiniteAllTime S hS ρ hρ hρ1 p hp] with a ha
  intro t x
  unfold actualAmbientOrderEnv
  rw [orderReroot_palm _ _ (ha t).1 (ha t).2]
  change palmOccupation (envAt S a t) (orderPosition (envAt S a t) (-actualOrderRank S a t)+x)=_
  unfold actualOrderPosition actualLabOccupation labOccupation
  rw [zero_sub];congr 1;omega
def ambientOrderEnvBefore (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℤ→Bool:=
  orderReroot (leftEnv S a t) (-rankBefore S a t)
theorem ambientOrderEnvBefore_labAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,0<t→∀x:ℤ,
      palmOccupation (ambientOrderEnvBefore S a t) x=labLeft S a t (orderPositionBefore S a t 0+x):=by
  filter_upwards [actualLabLeftInfiniteAE S hS ρ hρ hρ1 p hp,leftTagOccupiedAE S hS ρ hρ hρ1 p hp] with a hL hT
  intro t ht x
  have H:=leftEnv_twoSided S a t (hL t ht)
  unfold ambientOrderEnvBefore
  rw [orderReroot_palm _ _ H.1 H.2,leftEnv_palm S a t (hT t ht)]
  unfold orderPositionBefore
  rw [zero_sub];congr 1;omega
theorem ordinaryJump_translate (ζ:ℤ→Bool) (X u z x:ℤ):
    ordinaryJump (fun y=>ζ (X+y)) (u-X) ((u-X)+z) x=ordinaryJump ζ u (u+z) (X+x):=by
  unfold ordinaryJump
  have h1:x=u-X+z↔X+x=u+z:=by omega
  have h2:x=u-X↔X+x=u:=by omega
  simp [h1,h2]
theorem actualAmbientArrow_shiftAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,0<t→∀u z:ℤ,legalArrowAt S a t u z→
      actualOrderPosition S a t 0-orderPositionBefore S a t 0=
      orderArrowShift (palmOccupation (ambientOrderEnvBefore S a t)) (u-orderPositionBefore S a t 0) z:=by
  filter_upwards [actualOrderPosition_jumpBoundAE S hS ρ hρ hρ1 p hp,actualLabLabel_jumpAE S hS ρ hρ hρ1 p hp,
    actualOrderPosition_enumerationAE S hS ρ hρ hρ1 p hp,actualOrderLabel_exactAE S hS ρ hρ hρ1 p hp,
    ambientOrderEnvBefore_labAE S hS ρ hρ hρ1 p hp,actualLabLeftInfiniteAE S hS ρ hρ hρ1 p hp,leftTagOccupiedAE S hS ρ hρ hρ1 p hp] with a hb hj hen hl henv hleft htag
  intro t ht u z h
  let X:=orderPositionBefore S a t 0
  let Y:=actualOrderPosition S a t 0
  let x:=Y-X
  let v:=u-X
  let ζ:=palmOccupation (ambientOrderEnvBefore S a t)
  have hx:=orderPositionBefore_exact S a t (hleft t ht) (htag t ht) 0
  have hx0:labLabelBefore S a t X=0:=hx.2
  have hy:=hl t 0
  have he:ζ=fun r=>labLeft S a t (X+r):=funext fun r=>henv t ht r
  have relLabel (r:ℤ):orderedIntervalCount ζ 0 r-jumpCurrent r v (v+z)=actualLabLabel S a t (X+r):=by
    rw [he,orderedIntervalCount_translate,add_zero]
    have H:=hj t ht (X+r)
    rw [currentAt_legal S a t _ u z h] at H
    have H2:=orderedIntervalCount_add (labLeft S a t) 0 X (X+r)
    have H3:jumpCurrent r v (v+z)=jumpCurrent (X+r) u (u+z):=by unfold v;rw [←jumpCurrent_translate X r (u-X) (u-X+z)];congr 1 <;> omega
    rw [H3]
    unfold labLabelBefore at H hx0
    omega
  have relOcc (r:ℤ):ordinaryJump ζ v (v+z) r=actualLabOccupation S a t (X+r):=by
    rw [he,ordinaryJump_translate,h.2.2.2.2]
  have uniq (r:ℤ) (hr:orderArrowCandidate ζ v z r):r=x:=by
    obtain ⟨_,ho,hl'⟩:=hr
    rw [relOcc] at ho
    rw [relLabel] at hl'
    obtain ⟨j,hj',_⟩:=((hen t).2 (X+r)).mp ho
    have H:= (hl t j).2
    rw [hj',hl'] at H
    subst j
    change Y=X+r at hj'
    unfold x;omega
  change x=orderArrowShift ζ v z
  unfold orderArrowShift
  split_ifs with hOut hExists
  · have hB:¬(min u (u+z)≤X∧X≤max u (u+z)):=by unfold v at hOut;omega
    rcases (hb t ht 0).2 u z h with heq|hboth
    · unfold x Y X;omega
    · exact False.elim (hB ⟨hboth.1,hboth.2.1⟩)
  · exact (uniq _ (Classical.choose_spec hExists)).symm
  · exfalso
    apply hExists
    refine ⟨x,?_ ,?_ ,?_⟩
    · rw [Finset.mem_Icc]
      rcases (hb t ht 0).2 u z h with heq|hboth
      · have hh:x=0:=by unfold x X Y;omega
        rw [hh];omega
      · change min u (u+z)≤X∧X≤max u (u+z)∧min u (u+z)≤Y∧Y≤max u (u+z)∧|Y-X|≤|z| at hboth
        unfold x v;omega
    · rw [relOcc,show X+x=Y by unfold x;omega];exact hy.1
    · rw [relLabel,show X+x=Y by unfold x;omega];exact hy.2
theorem actualAmbientArrow_updateAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,0<t→∀u z:ℤ,legalArrowAt S a t u z→
      actualAmbientOrderEnv S a t=orderArrowUpdate (ambientOrderEnvBefore S a t) (u-orderPositionBefore S a t 0) z:=by
  filter_upwards [actualAmbientArrow_shiftAE S hS ρ hρ hρ1 p hp,actualAmbientOrderEnv_labAE S hS ρ hρ hρ1 p hp,
    ambientOrderEnvBefore_labAE S hS ρ hρ hρ1 p hp] with a hs henv hbefore
  intro t ht u z h
  let X:=orderPositionBefore S a t 0
  let Y:=actualOrderPosition S a t 0
  let η:=ambientOrderEnvBefore S a t
  have hg:palmOccupation η (u-X)=true∧palmOccupation η (u-X+z)=false:=by
    unfold η
    rw [hbefore t ht,hbefore t ht,show X+(u-X)=u by omega,show X+(u-X+z)=u+z by omega]
    exact ⟨h.2.2.1,h.2.2.2.1⟩
  funext x
  change actualAmbientOrderEnv S a t x=orderArrowUpdate η (u-X) z x
  unfold orderArrowUpdate
  rw [if_pos hg,←hs t ht u z h]
  have he:palmOccupation η=fun r=>labLeft S a t (X+r):=funext fun r=>hbefore t ht r
  rw [he,ordinaryJump_translate,←h.2.2.2.2,show X+(Y-X+unsqueeze x)=Y+unsqueeze x by omega]
  have H:=henv t (unsqueeze x)
  simpa [palmOccupation,unsqueeze_nonzero,squeeze_unsqueeze] using H
#print axioms actualAmbientOrderEnv_labAE
#print axioms ambientOrderEnvBefore_labAE
#print axioms ordinaryJump_translate
#print axioms actualAmbientArrow_shiftAE
#print axioms actualAmbientArrow_updateAE
end
end ASEP1D
