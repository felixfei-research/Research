import ASEP1DActualOrderLabelLeft
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def labLabelBefore (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal) (x:ℤ):ℤ:=
  orderedIntervalCount (labLeft S a t) 0 x-netCurrentBefore S a 0 t
def orderPositionBefore (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal) (j:ℤ):ℤ:=
  tagLeft S a t+orderPosition (leftEnv S a t) (j-rankBefore S a t)
theorem orderPositionBefore_exact (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal)
    (h:labTwoSided (labLeft S a t)) (hX:labLeft S a t (tagLeft S a t)=true) (j:ℤ):
    labLeft S a t (orderPositionBefore S a t j)=true∧labLabelBefore S a t (orderPositionBefore S a t j)=j:=by
  let X:=tagLeft S a t
  let η:=leftEnv S a t
  let R:=rankBefore S a t
  let z:=orderPosition η (j-R)
  have H:=leftEnv_twoSided S a t h
  have hocc:=orderPosition_occupied η H.1 H.2 (j-R)
  have hcount:=orderPosition_count η H.1 H.2 (j-R)
  have hP:∀x,palmOccupation η x=labLeft S a t (X+x):=leftEnv_palm S a t hX
  have hC:=orderedIntervalCount_translate X 0 z (labLeft S a t)
  have hF:(fun x=>labLeft S a t (X+x))=palmOccupation η:=funext fun x=>(hP x).symm
  rw [hF,hcount,add_zero] at hC
  have hA:=orderedIntervalCount_add (labLeft S a t) 0 X (X+z)
  refine ⟨(hP z).symm ▸ hocc,?_⟩
  change orderedIntervalCount (labLeft S a t) 0 (X+z)-netCurrentBefore S a 0 t=j
  have hR:orderedIntervalCount (labLeft S a t) 0 X-netCurrentBefore S a 0 t=R:=rfl
  omega
theorem actualLabLabel_leftConstant (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal) (ht:0<t) (x:ℤ)
    (hζ:∀x:ℤ,∃b,leftConstantAt (fun v=>actualLabOccupation S a v x) t b) (hf:(cutCrossingTimes S a 0 t).Finite):
    leftConstantAt (fun v=>actualLabLabel S a v x) t (labLabelBefore S a t x):=by
  obtain ⟨l,hl,hA⟩:=labInterval_leftConstant S a 0 x t ht hζ
  obtain ⟨r,hr,hB⟩:=netCurrentBefore_leftConstant S a 0 t ht hf
  refine ⟨max l r,max_lt hl hr,fun v hv hvt=>?_⟩
  unfold actualLabLabel labLabelBefore
  dsimp only
  rw [hA v ((le_max_left _ _).trans_lt hv) hvt,hB v ((le_max_right _ _).trans_lt hv) hvt]
theorem actualLabLabel_rightConstant (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal) (x:ℤ)
    (hζ:∀x:ℤ,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→actualLabOccupation S a v x=actualLabOccupation S a t x)
    (hf:(cutCrossingTimes S a 0 (t+1)).Finite):
    ∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→actualLabLabel S a v x=actualLabLabel S a t x:=by
  obtain ⟨l,hl,hA⟩:=labInterval_rightConstant S a 0 x t hζ
  obtain ⟨r,hr,hB⟩:=netCurrent_rightConstant S a 0 t hf
  refine ⟨min l r,lt_min hl hr,fun v hv hvt=>?_⟩
  unfold actualLabLabel
  rw [hA v hv (hvt.trans_le (min_le_left _ _)),hB v hv (hvt.trans_le (min_le_right _ _))]
theorem actualOrderPosition_locallyRegAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀j:ℤ,
      (∀t:NNReal,0<t→leftConstantAt (fun v=>actualOrderPosition S a v j) t (orderPositionBefore S a t j))∧
      (∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→actualOrderPosition S a v j=actualOrderPosition S a t j):=by
  filter_upwards [actualLabLocallyRegAE S hS ρ hρ hρ1 p hp,cutCrossingTimes_finiteAE S hS ρ hρ hρ1 p hp,
    actualLabLeftInfiniteAE S hS ρ hρ hρ1 p hp,leftTagOccupiedAE S hS ρ hρ hρ1 p hp,
    actualOrderPosition_enumerationAE S hS ρ hρ hρ1 p hp,actualOrderLabel_exactAE S hS ρ hρ hρ1 p hp] with a hreg hf hleft htag hen hlabel
  intro j
  have unique (v:NNReal) (x:ℤ) (ho:actualLabOccupation S a v x=true) (hl:actualLabLabel S a v x=j):
      actualOrderPosition S a v j=x:=by
    obtain ⟨i,hi,_⟩:=((hen v).2 x).mp ho
    have he:actualLabLabel S a v x=i:=hi ▸ (hlabel v i).2
    rw [←show i=j by omega];exact hi
  constructor
  · intro t ht
    let x:=orderPositionBefore S a t j
    have hx:=orderPositionBefore_exact S a t (hleft t ht) (htag t ht) j
    obtain ⟨l,hl,hA⟩:=actualLabLabel_leftConstant S a t ht x (fun x=>by obtain ⟨l,hl,b,hb⟩:=hreg.2.2.1 x t ht;exact ⟨b,l,hl,hb⟩) (hf 0 t)
    obtain ⟨r,hr,hB⟩:=localLeftValue_constant (fun v=>actualLabOccupation S a v x) t (by obtain ⟨l,hl,b,hb⟩:=hreg.2.2.1 x t ht;exact ⟨b,l,hl,hb⟩)
    refine ⟨max l r,max_lt hl hr,fun v hv hvt=>?_⟩
    apply unique v x
    · exact (hB v ((le_max_right _ _).trans_lt hv) hvt).trans hx.1
    · exact (hA v ((le_max_left _ _).trans_lt hv) hvt).trans hx.2
  · intro t
    let x:=actualOrderPosition S a t j
    obtain ⟨l,hl,hA⟩:=actualLabLabel_rightConstant S a t x (fun x=>hreg.2.2.2 x t) (hf 0 (t+1))
    obtain ⟨r,hr,hB⟩:=hreg.2.2.2 x t
    refine ⟨min l r,lt_min hl hr,fun v hv hvt=>?_⟩
    apply unique v x
    · rw [hB v hv (hvt.trans_le (min_le_right _ _))];exact (hlabel t j).1
    · rw [hA v hv (hvt.trans_le (min_le_left _ _))];exact (hlabel t j).2
#print axioms orderPositionBefore_exact
#print axioms actualLabLabel_leftConstant
#print axioms actualLabLabel_rightConstant
#print axioms actualOrderPosition_locallyRegAE
end
end ASEP1D
