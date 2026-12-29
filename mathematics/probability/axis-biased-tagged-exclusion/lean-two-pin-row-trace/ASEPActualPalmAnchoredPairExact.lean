import ASEPActualPalmFreeTupleInnerExact
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualPinCreationCoefficientAdjoint (a:Site) (u v:Finset Site→ℂ)
    (hu:Summable fun B=>‖u B‖^2) (hv:Summable fun B=>‖v B‖^2):
    actualCylinderCoefficientInner v (actualPinCreation a u)=actualCylinderCoefficientInner (pinSlice a v) u:=by
  unfold actualCylinderCoefficientInner
  let e:=actualVacancyPairEquiv a
  let F:=fun B=>star (v B)*actualPinCreation a u B
  let G:=fun B=>star (pinSlice a v B)*u B
  have hF:Summable F:=(actualCountableComplexPairCauchy _ _ (actualPinCreation_l2 a u hu) hv).1
  have hG:Summable G:=(actualCountableComplexPairCauchy _ _ hu (pinSlice_l2 v a hv)).1
  change (∑'B,F B)=∑'B,G B
  rw [←e.tsum_eq F,←e.tsum_eq G]
  change (∑'p,(F∘e) p)=∑'p,(G∘e) p
  rw [(e.summable_iff.mpr hF).tsum_prod,(e.summable_iff.mpr hG).tsum_prod]
  apply tsum_congr;intro B
  rw [tsum_bool,tsum_bool]
  change F B.val+F (insert a B.val)=G B.val+G (insert a B.val)
  simp [F,G,actualPinCreation,pinSlice,B.property]

theorem actualAnchoredOrdinaryShiftPairExact (m:ℕ) (p:Fin 2→ℤ) (a b:Site) (u v:Finset Site→ℂ)
    (hu:Summable fun B=>‖u B‖^2) (hv:Summable fun B=>‖v B‖^2)
    (hU:∀B,B.card≠m+1→u B=0) (hV:∀B,B.card≠m+1→v B=0):
    actualCylinderCoefficientInner v (actualPinCreation b (actualDiagonalCloudDifference p (pinSlice a u)))=
      inner ℂ (actualFreeTupleSeq m (pinSlice b v) (pinSlice_l2 v b hv))
        (freeTupleShift (freeDiagonalIndex p) (actualFreeTupleSeq m (pinSlice a u) (pinSlice_l2 u a hu))-
          actualFreeTupleSeq m (pinSlice a u) (pinSlice_l2 u a hu)):=by
  let U:=pinSlice a u
  let V:=pinSlice b v
  have h1:=pinSlice_l2 u a hu
  have h2:=pinSlice_l2 v b hv
  have h3:=actualDiagonalCloudDifference_l2 p U h1
  have hD:∀B,B.card≠m→actualDiagonalCloudDifference p U B=0:=by
    intro B hB
    unfold actualDiagonalCloudDifference U
    rw [pinSlice_card m u a hU (jointShiftCloud (-p) B) (by rwa [jointShiftCloud_card]),pinSlice_card m u a hU _ hB,sub_zero]
  rw [actualPinCreationCoefficientAdjoint b _ _ h3 hv,←actualFreeDiagonalCloudDifference m p U h1]
  let D:GlobalCloudL2:=⟨actualDiagonalCloudDifference p U,memℓp_gen (by simpa using h3)⟩
  let W:GlobalCloudL2:=⟨V,memℓp_gen (by simpa using h2)⟩
  change actualCylinderCoefficientInner W D=inner ℂ (actualFreeCloudLp m W) (actualFreeCloudLp m D)
  rw [actualFreeCloudLpInner m D W hD (pinSlice_card m v b hV),actualGlobalCloudInnerExact]

#print axioms actualPinCreationCoefficientAdjoint
#print axioms actualAnchoredOrdinaryShiftPairExact
end
end ASEPTwoPin
