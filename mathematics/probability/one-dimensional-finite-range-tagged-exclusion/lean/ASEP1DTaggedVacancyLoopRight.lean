import ASEP1DGapDecodeEncodeInverse
import ASEP1DOrdinaryBulkUpdate
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem orderPosition_one_of_occupied (η:ℤ→Bool) (hη:labTwoSided η) (h:palmOccupation η 1=true):
    orderPosition η 1=1:=by
  have H:=orderPosition_strictMono η (show (0:ℤ)<1 by norm_num)
  rw [orderPosition_zero] at H
  by_contra! he
  have H1:1<orderPosition η 1:=by omega
  have H0:orderPosition η 0<1:=by rw [orderPosition_zero];norm_num
  have E:=orderPosition_between_vacant η hη.1 hη.2 0 1 H0 H1
  rw [h] at E;contradiction
theorem tagVacancyLoopRight (η:ℤ→Bool) (hη:labTwoSided η) (h1:palmOccupation η 1=true) (h2:palmOccupation η 2=false):
    let a:=tagUpdate 2 η
    let b:=bulkUpdate (-1) (-1) a
    η (squeeze 2)=false∧bulkGate (-1) (-1) a=true∧b (squeeze (-1))=false∧
      tagUpdate (-1) b=orderReroot η 1:=by
  let a:=tagUpdate 2 η
  let b:=bulkUpdate (-1) (-1) a
  have hg:η (squeeze 2)=false:=by simpa [palmOccupation] using h2
  have ha(r:ℤ):palmOccupation a r=if r=0 then true else if r= -2 then false else palmOccupation η (r+2):=acceptedTagOccupation 2 (by norm_num) η hg r
  have ha1:a (squeeze (-1))=true:=by
    have E:=ha (-1)
    norm_num at E
    rw [h1] at E
    simpa [palmOccupation] using E
  have ha2:a (squeeze (-2))=false:=by
    have E:=ha (-2);simpa [palmOccupation] using E
  have hbG:bulkGate (-1) (-1) a=true:=by simp [bulkGate,ha1,show (-1:ℤ)+(-1)= -2 by norm_num,ha2]
  have hb(r:ℤ):palmOccupation b r=if r= -1 then false else if r= -1+(-1) then true else palmOccupation a r:=acceptedBulkOccupation (-1) (-1) r (by norm_num) a hbG
  have hb1:b (squeeze (-1))=false:=by have E:=hb (-1);simpa [palmOccupation] using E
  refine ⟨hg,hbG,hb1,?_⟩
  have hc:=acceptedTagOccupation (-1) (by norm_num) b hb1
  have hpos:=orderPosition_one_of_occupied η hη h1
  ext x
  let r:=unsqueeze x
  have hr:r≠0:=unsqueeze_nonzero x
  have E:palmOccupation (tagUpdate (-1) b) r=palmOccupation (orderReroot η 1) r:=by
    rw [hc r,orderReroot_palm η 1 hη.1 hη.2,hpos]
    rw [show (- -1:ℤ)=1 by norm_num]
    by_cases h:r=1
    · rw [h]
      norm_num
      exact h2
    · rw [if_neg hr,if_neg h,hb (r+(-1))]
      by_cases h':r= -1
      · rw [h'];norm_num [palmOccupation]
      · have h11:r+(-1)≠ -1:=by omega
        have h12:r+(-1)≠ -1+(-1):=by omega
        rw [if_neg h11,if_neg h12,ha (r+(-1)),if_neg (by omega),if_neg (by omega)]
        congr 1;omega
  simpa [r,palmOccupation,unsqueeze_nonzero,squeeze_unsqueeze] using E
#print axioms orderPosition_one_of_occupied
#print axioms tagVacancyLoopRight
end
end ASEP1D
