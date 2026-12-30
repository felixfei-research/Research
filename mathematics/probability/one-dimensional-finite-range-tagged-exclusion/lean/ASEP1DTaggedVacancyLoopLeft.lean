import ASEP1DTaggedVacancyLoopRight
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem tagVacancyLoopLeft (η:ℤ→Bool) (hη:labTwoSided η) (h1:palmOccupation η 1=true) (h2:palmOccupation η (-1)=false):
    let a:=bulkUpdate (-2) 1 η
    let b:=tagUpdate 1 a
    bulkGate (-2) 1 η=true∧a (squeeze 1)=false∧bulkGate 1 (-2) b=true∧
      bulkUpdate 1 (-2) b=orderReroot η 1:=by
  let a:=bulkUpdate (-2) 1 η
  let b:=tagUpdate 1 a
  have h1':η (squeeze 1)=true:=by simpa [palmOccupation] using h1
  have h2':η (squeeze (-1))=false:=by simpa [palmOccupation] using h2
  have hg:bulkGate (-2) 1 η=true:=by simp [bulkGate,h1',show (1:ℤ)+(-2)= -1 by norm_num,h2']
  have ha(r:ℤ):palmOccupation a r=if r=1 then false else if r= -1 then true else palmOccupation η r:=by
    have H:=acceptedBulkOccupation (-2) 1 r (by norm_num) η hg
    simpa only [show (1:ℤ)+(-2)= -1 by norm_num] using H
  have ha1:a (squeeze 1)=false:=by have E:=ha 1;simpa [palmOccupation] using E
  have hb(r:ℤ):palmOccupation b r=if r=0 then true else if r= -1 then false else palmOccupation a (r+1):=acceptedTagOccupation 1 (by norm_num) a ha1 r
  have hb1:b (squeeze (-2))=true:=by have E:=hb (-2);rw [ha (-2+1)] at E;simpa [palmOccupation] using E
  have hb2:b (squeeze (-1))=false:=by have E:=hb (-1);simpa [palmOccupation] using E
  have hbG:bulkGate 1 (-2) b=true:=by simp [bulkGate,hb1,show (-2:ℤ)+1= -1 by norm_num,hb2]
  refine ⟨hg,ha1,hbG,?_⟩
  have hc(r:ℤ):palmOccupation (bulkUpdate 1 (-2) b) r=if r= -2 then false else if r= -1 then true else palmOccupation b r:=by
    have H:=acceptedBulkOccupation 1 (-2) r (by norm_num) b hbG
    simpa only [show (-2:ℤ)+1= -1 by norm_num] using H
  have hpos:=orderPosition_one_of_occupied η hη h1
  ext x
  let r:=unsqueeze x
  have hr:r≠0:=unsqueeze_nonzero x
  have E:palmOccupation (bulkUpdate 1 (-2) b) r=palmOccupation (orderReroot η 1) r:=by
    rw [hc r,orderReroot_palm η 1 hη.1 hη.2,hpos]
    by_cases h:r= -2
    · rw [h];norm_num;exact h2
    · rw [if_neg h]
      by_cases h':r= -1
      · rw [h'];norm_num [palmOccupation]
      · rw [if_neg h',hb r,if_neg hr,if_neg h',ha (r+1),if_neg (by omega),if_neg (by omega)]
        congr 1;omega
  simpa [r,palmOccupation,unsqueeze_nonzero,squeeze_unsqueeze] using E
#print axioms tagVacancyLoopLeft
end
end ASEP1D
