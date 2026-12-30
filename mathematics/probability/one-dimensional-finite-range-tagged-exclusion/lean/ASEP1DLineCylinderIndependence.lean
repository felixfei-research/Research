import ASEP1DLinePalmProductMeasure
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2500000
theorem lineMaskExtend_measurable (V:Finset ℤ):Measurable (lineMaskExtend V):=by
  apply measurable_pi_lambda
  intro i
  by_cases hi:i∈V
  · simpa [lineMaskExtend,hi] using (measurable_pi_apply (⟨i,hi⟩:V):Measurable (fun x:V→Bool=>x ⟨i,hi⟩))
  · simpa [lineMaskExtend,hi] using (measurable_const:Measurable (fun _:V→Bool=>false))
theorem lineCylinder_disjointIndep (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V W:Finset ℤ) (hVW:Disjoint V W)
    (F G:(ℤ→Bool)→ℝ) (hF:Measurable F) (hG:Measurable G) (hFV:orderCylinderSupport V F) (hGW:orderCylinderSupport W G):
    IndepFun F G (palmMeasure ρ hρ hρ1):=by
  have H:=(linePalm_iIndepFun ρ hρ hρ1).indepFun_finset V W hVW (fun i=>measurable_pi_apply i)
  have E1:(F ∘ lineMaskExtend V ∘ (fun g:ℤ→Bool=>fun i:V=>g i))=F:=by
    funext g
    apply hFV
    intro i hi
    simp [lineMaskExtend,hi]
  have E2:(G ∘ lineMaskExtend W ∘ (fun g:ℤ→Bool=>fun i:W=>g i))=G:=by
    funext g
    apply hGW
    intro i hi
    simp [lineMaskExtend,hi]
  have E:=H.comp (hF.comp (lineMaskExtend_measurable V)) (hG.comp (lineMaskExtend_measurable W))
  rw [←E1,←E2]
  exact E
#print axioms lineMaskExtend_measurable
#print axioms lineCylinder_disjointIndep
end
end ASEP1D
