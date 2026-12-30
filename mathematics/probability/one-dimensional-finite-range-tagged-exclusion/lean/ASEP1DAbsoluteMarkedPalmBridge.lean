import ASEP1DAbsoluteMarkedUniformTag
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology Relation
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
def absolutePalm (s:AbsoluteMarkedState):ℤ→Bool:=fun x=>s.2 (s.1+unsqueeze x)
theorem absolutePalm_occupation (s:AbsoluteMarkedState) (hs:s.2 s.1=true):labOccupation s.1 (absolutePalm s)=s.2:=by
  funext x
  unfold labOccupation palmOccupation absolutePalm
  by_cases h:x=s.1
  · subst x;simp [hs]
  · rw [if_neg (by omega:x-s.1≠0),unsqueeze_squeeze _ (by omega)]
    rw [show s.1+(x-s.1)=x by omega]
theorem absolutePalm_lab (q:ℤ) (η:ℤ→Bool):absolutePalm (q,labOccupation q η)=η:=by
  funext x
  change palmOccupation η ((q+unsqueeze x)-q)=η x
  rw [add_sub_cancel_left]
  unfold palmOccupation
  rw [if_neg (unsqueeze_nonzero _),squeeze_unsqueeze]
theorem absoluteMarkedStep_palm (S:Finset ℤ) (p:ℤ→ℝ) (s t:AbsoluteMarkedState) (u v:ℤ)
    (hEdge:generatingEdge S p u v) (hU:s.2 u=true) (hV:s.2 v=false) (hS:s.2 s.1=true)
    (hT:t.1=(if s.1=u then v else s.1)) (hη:t.2=s.2 ∘ Equiv.swap u v):
    palmOccupation (absolutePalm s) (u-s.1)=true∧palmOccupation (absolutePalm s) (v-s.1)=false∧
    absolutePalm t=markedArrowUpdate (u-s.1) (v-u) (absolutePalm s):=by
  have hs:=absolutePalm_occupation s hS
  have hOccU:palmOccupation (absolutePalm s) (u-s.1)=true:=by have H:=congrFun hs u;exact H.trans hU
  have hOccV:palmOccupation (absolutePalm s) (v-s.1)=false:=by have H:=congrFun hs v;exact H.trans hV
  refine ⟨hOccU,hOccV,?_⟩
  have hz:v-u≠0:=by have h:=hEdge.1;omega
  have htOcc:=absoluteMarkedLegalStep_occupied S p (s:=s) (t:=t) ⟨u,v,hEdge,hU,hV,hS,hT,hη⟩
  have ht:=absolutePalm_occupation t htOcc
  have hSwap (r:ℤ):t.2 r=if r=u then false else if r=v then true else s.2 r:=by
    rw [hη]
    by_cases h:r=u
    · subst r;simp [hV]
    by_cases h':r=v
    · subst r;simp [h,hU]
    simp [Function.comp_apply,h,h',Equiv.swap_apply_of_ne_of_ne h h']
  by_cases h:s.1=u
  · have hzero:u-s.1=0:=by omega
    rw [hzero]
    unfold markedArrowUpdate
    rw [if_pos rfl]
    have hgate:(absolutePalm s) (squeeze (v-u))=false:=by
      rw [h,show v-u=v-u by rfl] at hOccV
      simpa [palmOccupation,hz] using hOccV
    have hL:labOccupation (s.1+(v-u)) (tagUpdate (v-u) (absolutePalm s))=t.2:=by
      funext r
      rw [acceptedTagLabUpdate s.1 (v-u) hz _ hgate,hs,hSwap,h]
      rw [show u+(v-u)=v by omega]
      by_cases hr:r=u <;> by_cases hr':r=v <;> simp_all
    have hTag:t.1=s.1+(v-u):=by rw [hT,if_pos h];omega
    have H:=congrArg (fun η:ℤ→Bool=>absolutePalm (t.1,η)) hL
    change absolutePalm (t.1,labOccupation _ _) = absolutePalm (t.1,t.2) at H
    rw [←hTag] at H
    rw [absolutePalm_lab] at H
    exact H.symm
  · have hzero:u-s.1≠0:=by omega
    have hDest:v-s.1≠0:=by
      intro E
      have H:v=s.1:=by omega
      have H1:s.2 s.1=false:=by simpa [H] using hV
      rw [hS] at H1
      contradiction
    unfold markedArrowUpdate
    rw [if_neg hzero]
    have hgate:bulkGate (v-u) (u-s.1) (absolutePalm s)=true:=by
      have h1:(absolutePalm s) (squeeze (u-s.1))=true:=by simpa [palmOccupation,hzero] using hOccU
      have h2:(absolutePalm s) (squeeze (v-s.1))=false:=by simpa [palmOccupation,hDest] using hOccV
      simp [bulkGate,hzero,show s.1≠v by omega,show u-s.1≠ -(v-u) by omega,show u-s.1+(v-u)=v-s.1 by ring,h1,h2]
    have hL:labOccupation s.1 (bulkUpdate (v-u) (u-s.1) (absolutePalm s))=t.2:=by
      funext r
      unfold labOccupation
      rw [acceptedBulkOccupation (v-u) (u-s.1) (r-s.1) hz _ hgate,hSwap]
      have h1:r-s.1=u-s.1↔r=u:=by omega
      have h2:r-s.1=u-s.1+(v-u)↔r=v:=by omega
      simp only [h1,h2]
      rw [show palmOccupation (absolutePalm s) (r-s.1)=s.2 r from congrFun hs r]
    have hTag:t.1=s.1:=by rw [hT,if_neg h]
    have H:=congrArg (fun η:ℤ→Bool=>absolutePalm (t.1,η)) hL
    change absolutePalm (t.1,labOccupation s.1 (bulkUpdate (v-u) (u-s.1) (absolutePalm s)))=absolutePalm (t.1,t.2) at H
    rw [hTag,absolutePalm_lab] at H
    change absolutePalm (t.1,t.2)=_
    rw [hTag]
    exact H.symm
#print axioms absolutePalm_occupation
#print axioms absolutePalm_lab
#print axioms absoluteMarkedStep_palm
end
end ASEP1D
