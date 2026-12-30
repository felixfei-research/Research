import ASEP1DActualAmbientGapRegularity
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualLabLabel_jumpAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,0<t→∀x:ℤ,
      actualLabLabel S a t x-labLabelBefore S a t x= -currentAt S a t x:=by
  filter_upwards [actualLabJump_leftValueAE S hS ρ hρ hρ1 p hp,actualLabLocallyRegAE S hS ρ hρ hρ1 p hp,cutCrossingTimes_finiteAE S hS ρ hρ hρ1 p hp] with a ha hr hf
  intro t ht x
  have hL:∀x:ℤ,∃b,leftConstantAt (fun v=>actualLabOccupation S a v x) t b:=by intro x;obtain ⟨l,hl,b,hb⟩:=hr.2.2.1 x t ht;exact ⟨b,l,hl,hb⟩
  have hJ:actualLabOccupation S a t=labLeft S a t∨∃u z:ℤ,legalArrowAt S a t u z:=by
    rcases ha t ht with he|⟨z,hz,u,hn,h1,h2,h3,h4⟩
    · exact Or.inl he.2
    · exact Or.inr ⟨u,z,hz,hn,h1,h2,h3⟩
  have H:=labInterval_jumpDelta S a 0 x t ht hL hJ
  unfold jumpDeltaInt at H
  rw [localLeftValue_eq _ _ (labInterval_leftConstant S a 0 x t ht hL)] at H
  have H2:=netCurrent_jump S a 0 t ht (hf 0 t)
  unfold actualLabLabel labLabelBefore
  omega
theorem orderPositionBefore_uniqueAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,0<t→∀x j:ℤ,
      labLeft S a t x=true→labLabelBefore S a t x=j → orderPositionBefore S a t j=x:=by
  filter_upwards [actualLabLocallyRegAE S hS ρ hρ hρ1 p hp,cutCrossingTimes_finiteAE S hS ρ hρ hρ1 p hp,
    actualOrderPosition_locallyRegAE S hS ρ hρ hρ1 p hp,actualOrderLabel_exactAE S hS ρ hρ hρ1 p hp,
    actualOrderPosition_enumerationAE S hS ρ hρ hρ1 p hp] with a hr hf hl hlabel hen
  intro t ht x j hocc hlabel'
  have hζ:∀x:ℤ,∃b,leftConstantAt (fun v=>actualLabOccupation S a v x) t b:=by intro x;obtain ⟨l,hl,b,hb⟩:=hr.2.2.1 x t ht;exact ⟨b,l,hl,hb⟩
  obtain ⟨l,hl0,hL⟩:=actualLabLabel_leftConstant S a t ht x hζ (hf 0 t)
  obtain ⟨r,hr0,hR⟩:=localLeftValue_constant (fun v=>actualLabOccupation S a v x) t (hζ x)
  obtain ⟨w,hw,hW⟩:=(hl j).1 t ht
  obtain ⟨v,hv,hvt⟩:=exists_between (max_lt hl0 (max_lt hr0 hw))
  have he:actualLabOccupation S a v x=true:=(hR v (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hv) hvt).trans hocc
  obtain ⟨i,hi,_⟩:=((hen v).2 x).mp he
  have hiL:actualLabLabel S a v x=i:=hi ▸ (hlabel v i).2
  have hjL:actualLabLabel S a v x=j:=(hL v ((le_max_left _ _).trans_lt hv) hvt).trans hlabel'
  have hij:i=j:=by omega
  rw [hij] at hi
  exact (hW v (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hv) hvt).symm.trans hi
theorem currentAt_zero_outside (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal) (u z x:ℤ)
    (h:legalArrowAt S a t u z) (hx:x<min u (u+z)∨max u (u+z)<x):
    currentAt S a t x=0:=by
  rw [currentAt_legal S a t x u z h,jumpCurrent_crossing_sign]
  split_ifs <;> omega
theorem actualOrderPosition_jumpBoundAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,0<t→∀j:ℤ,
      (actualLabOccupation S a t=labLeft S a t→actualOrderPosition S a t j=orderPositionBefore S a t j)∧
      (∀u z:ℤ,legalArrowAt S a t u z→
        actualOrderPosition S a t j=orderPositionBefore S a t j∨
        (min u (u+z)≤orderPositionBefore S a t j∧orderPositionBefore S a t j≤max u (u+z)∧
         min u (u+z)≤actualOrderPosition S a t j∧actualOrderPosition S a t j≤max u (u+z)∧
         |actualOrderPosition S a t j-orderPositionBefore S a t j|≤|z|)):=by
  filter_upwards [actualLabLabel_jumpAE S hS ρ hρ hρ1 p hp,orderPositionBefore_uniqueAE S hS ρ hρ hρ1 p hp,
    actualOrderPosition_enumerationAE S hS ρ hρ hρ1 p hp,actualOrderLabel_exactAE S hS ρ hρ hρ1 p hp,
    actualLabLeftInfiniteAE S hS ρ hρ hρ1 p hp,leftTagOccupiedAE S hS ρ hρ hρ1 p hp] with a hj hu hen hl hleft htag
  intro t ht j
  let x:=orderPositionBefore S a t j
  let y:=actualOrderPosition S a t j
  have hx:=orderPositionBefore_exact S a t (hleft t ht) (htag t ht) j
  have hy:=hl t j
  have unique (w:ℤ) (ho:actualLabOccupation S a t w=true) (hL:actualLabLabel S a t w=j):y=w:=by
    obtain ⟨i,hi,_⟩:=((hen t).2 w).mp ho
    have he:actualLabLabel S a t w=i:=hi ▸ (hl t i).2
    have hij:i=j:=by omega
    rw [hij] at hi;exact hi
  constructor
  · intro he
    apply unique x
    · rw [he];exact hx.1
    · have H:=hj t ht x
      have hc:currentAt S a t x=0:=by unfold currentAt;rw [dif_neg (noLegalArrow_if_unchanged S a t he)]
      have hxl:labLabelBefore S a t x=j:=hx.2
      omega
  · intro u z h
    by_cases hEq:y=x
    · exact Or.inl hEq
    · right
      have hX:¬(x<min u (u+z)∨max u (u+z)<x):=by
        intro H
        have hxu:x≠u:=by omega
        have hxv:x≠u+z:=by omega
        have hocc:actualLabOccupation S a t x=true:=by rw [h.2.2.2.2];simp [ordinaryJump,hxu,hxv];exact hx.1
        have hc:=currentAt_zero_outside S a t u z x h H
        have HJ:=hj t ht x
        have hxl:labLabelBefore S a t x=j:=hx.2
        exact hEq (unique x hocc (by omega))
      have hY:¬(y<min u (u+z)∨max u (u+z)<y):=by
        intro H
        have hyu:y≠u:=by omega
        have hyv:y≠u+z:=by omega
        have hoc:labLeft S a t y=true:=by
          have H0:actualLabOccupation S a t y=true:=hy.1
          rw [h.2.2.2.2] at H0;simpa [ordinaryJump,hyu,hyv] using H0
        have hc:=currentAt_zero_outside S a t u z y h H
        have HJ:=hj t ht y
        have hyl:actualLabLabel S a t y=j:=hy.2
        exact hEq (hu t ht y j hoc (by omega)).symm
      have h1:min u (u+z)≤x:=by omega
      have h2:x≤max u (u+z):=by omega
      have h3:min u (u+z)≤y:=by omega
      have h4:y≤max u (u+z):=by omega
      refine ⟨h1,h2,h3,h4,?_⟩
      by_cases hz:0≤z
      · rw [abs_of_nonneg hz,abs_le];omega
      · rw [abs_of_nonpos (by omega:z≤0),abs_le];omega
#print axioms actualLabLabel_jumpAE
#print axioms orderPositionBefore_uniqueAE
#print axioms currentAt_zero_outside
#print axioms actualOrderPosition_jumpBoundAE
end
end ASEP1D
