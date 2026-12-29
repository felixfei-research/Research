import ASEPActualPalmCommonPinHighParentLowChild
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualCommonPinSingleShift (a:Site) (p:Fin 2→ℤ) (u v:Finset Site→ℂ):ℂ:=
  actualCylinderCoefficientInner v (actualPinCreation a (actualDiagonalCloudDifference p u))

theorem actualCommonPinSingleShiftExact (n:ℕ) (a:Site) (p:Fin 2→ℤ) (u v:Finset Site→ℂ)
    (hu:Summable fun B=>‖u B‖^2) (hv:Summable fun B=>‖v B‖^2)
    (hU:∀ B,B.card≠n→u B=0) (hV:∀ B,B.card≠n+1→v B=0):
    actualCommonPinSingleShift a p u v=
      inner ℂ (actualFreeTupleSeq n (pinSlice a v) (pinSlice_l2 v a hv))
        (freeTupleShift (freeDiagonalIndex p) (actualFreeTupleSeq n u hu)-actualFreeTupleSeq n u hu):=by
  let U:=actualDiagonalCloudDifference p u
  let V:=pinSlice a v
  have hUs:=actualDiagonalCloudDifference_l2 p u hu
  have hVs:=pinSlice_l2 v a hv
  have hUc:∀B,B.card≠n→U B=0:=by
    intro B hB
    unfold U actualDiagonalCloudDifference
    rw [hU _ (by rwa [jointShiftCloud_card]),hU B hB,sub_zero]
  unfold actualCommonPinSingleShift
  rw [actualPinCreationCoefficientAdjoint a _ _ hUs hv,←actualFreeDiagonalCloudDifference n p u hu]
  let D:GlobalCloudL2:=⟨U,memℓp_gen (by simpa using hUs)⟩
  let W:GlobalCloudL2:=⟨V,memℓp_gen (by simpa using hVs)⟩
  change actualCylinderCoefficientInner W D=inner ℂ (actualFreeCloudLp n W) (actualFreeCloudLp n D)
  rw [actualFreeCloudLpInner n D W hUc (pinSlice_card n v a hV),actualGlobalCloudInnerExact]

theorem actualCommonPinSingleShiftMassBound (n:ℕ) (a:Site) (p:Fin 2→ℤ) (u v:Finset Site→ℂ)
    (hu:Summable fun B=>‖u B‖^2) (hv:Summable fun B=>‖v B‖^2)
    (hU:∀ B,B.card≠n→u B=0) (hV:∀ B,B.card≠n+1→v B=0):
    ENNReal.ofReal (‖actualCommonPinSingleShift a p u v‖^2)≤
      homogeneousSqMass n (pinSlice a v)*homogeneousSqMass n (actualDiagonalCloudDifference p u):=by
  let U:=actualDiagonalCloudDifference p u
  let V:=pinSlice a v
  have hUs:=actualDiagonalCloudDifference_l2 p u hu
  have hVs:=pinSlice_l2 v a hv
  have hUc:∀B,B.card≠n→U B=0:=by
    intro B hB
    unfold U actualDiagonalCloudDifference
    rw [hU _ (by rwa [jointShiftCloud_card]),hU B hB,sub_zero]
  have hVc:=pinSlice_card n v a hV
  have hmass (f:Finset Site→ℂ) (hf:∀B,B.card≠n→f B=0):
      homogeneousSqMass n f=∑'B,ENNReal.ofReal (‖f B‖^2):=by
    unfold homogeneousSqMass
    apply tsum_congr;intro B;split_ifs with hB
    · rfl
    · simp [hf B hB]
  unfold actualCommonPinSingleShift
  rw [actualPinCreationCoefficientAdjoint a _ _ hUs hv]
  have hh:=ENNReal.ofReal_le_ofReal (actualCountableComplexPairCauchy U V hUs hVs).2
  rw [ENNReal.ofReal_mul (tsum_nonneg fun _=>sq_nonneg _),ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hVs,
    ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hUs] at hh
  exact hh.trans_eq (by rw [hmass V hVc,hmass U hUc])

#print axioms actualCommonPinSingleShiftExact
#print axioms actualCommonPinSingleShiftMassBound
end
end ASEPTwoPin
