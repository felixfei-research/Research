import ASEPActualCutoffPlateauDecomposition
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualOrientedConveyorDifference_card (rev:Bool) (n:ℕ) (g:Finset Site→ℂ) (hcard:∀B,B.card≠n→g B=0):
    ∀B,B.card≠n→actualOrientedConveyorDifference rev g B=0:=by
  intro B hB
  unfold actualOrientedConveyorDifference
  rw [hcard _ (by rwa [actualOrientedConveyor_card]),hcard B hB,sub_self]

theorem actualConveyorCommutatorLowFormula (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C R:ℝ) (hc:0<c) (hC:0<C) (n:ℕ) (hn:0<n) (r:ℝ) (hr:C*actualVacancyCutoffDelta γ c n≤r) (rev:Bool)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hcard:∀B,B.card≠n→g B=0):
    let p:=actualCutoffTorusSymbol χ1 χ2 γ c C R n
    let hp:=actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C R n
    let hb:=actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C R n
    let D:=actualOrientedConveyorDifference rev
    let V:=D g
    let hV:=actualOrientedConveyorDifference_l2 rev g hg
    let L:=actualPhysicalBallProjection n hn r g hg
    let hL:=actualPhysicalBallL2 n hn r g hg
    let W:=actualPhysicalBallProjection n hn r V hV
    let hW:=actualPhysicalBallL2 n hn r V hV
    let s:=actualDoubleLogPlateauScalar χ1 χ2 γ R n
    (fun B=>D (actualPhysicalBoundedMultiplier n hn p hp hb g hg) B-actualPhysicalBoundedMultiplier n hn p hp hb V hV B)=
      (fun B=>D (fun A=>actualPhysicalBoundedMultiplier n hn p hp hb L hL A-s*L A) B-
        (actualPhysicalBoundedMultiplier n hn p hp hb W hW B-s*W B)):=by
  intro p hp hb D V hV L hL W hW s
  have h1:=actualCutoffMinusPlateauLow χ1 χ2 hm1 hm2 hb1 hb2 γ c C R hc hC n hn r hr g hg hcard
  have h2:=actualCutoffMinusPlateauLow χ1 χ2 hm1 hm2 hb1 hb2 γ c C R hc hC n hn r hr V hV
      (actualOrientedConveyorDifference_card rev n g hcard)
  change (fun B=>actualPhysicalBoundedMultiplier n hn p hp hb g hg B-s*g B)=_ at h1
  change (fun B=>actualPhysicalBoundedMultiplier n hn p hp hb V hV B-s*V B)=_ at h2
  rw [←h1]
  funext B
  have hh:=congrFun h2 B
  change actualPhysicalBoundedMultiplier n hn p hp hb V hV B-s*V B=actualPhysicalBoundedMultiplier n hn p hp hb W hW B-s*W B at hh
  rw [←hh]
  unfold D
  rw [actualOrientedConveyorDifference_sub,actualOrientedConveyorDifference_scale]
  unfold V
  ring

#print axioms actualConveyorCommutatorLowFormula
end
end ASEPTwoPin
