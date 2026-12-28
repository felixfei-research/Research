import ASEPActualConveyorBothDirections
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualCutoffMinusPlateauLow (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C R:ℝ) (hc:0<c) (hC:0<C) (n:ℕ) (hn:0<n) (r:ℝ) (hr:C*actualVacancyCutoffDelta γ c n≤r)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hcard:∀B,B.card≠n→g B=0):
    let p:=actualCutoffTorusSymbol χ1 χ2 γ c C R n
    let hp:=actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C R n
    let hb:=actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C R n
    let L:=actualPhysicalBallProjection n hn r g hg
    let hL:=actualPhysicalBallL2 n hn r g hg
    let s:=actualDoubleLogPlateauScalar χ1 χ2 γ R n
    (fun B=>actualPhysicalBoundedMultiplier n hn p hp hb g hg B-s*g B)=
      (fun B=>actualPhysicalBoundedMultiplier n hn p hp hb L hL B-s*L B):=by
  intro p hp hb L hL s
  let H:=actualHighDegreeOutput n r g hg
  let hH:=actualHighDegreeOutput_l2 n r g hg
  have he:H=(fun B=>g B-L B):=by
    unfold H actualHighDegreeOutput
    rw [dif_pos hn]
  have hF:actualPhysicalBoundedMultiplier n hn p hp hb H hH=(fun B=>s*H B):=by
    unfold s actualDoubleLogPlateauScalar
    rw [if_neg hn.ne']
    exact actualCutoffHighScalarIdentity χ1 χ2 hm1 hm2 hb1 hb2 γ c C R hc hC n hn r hr g hg hcard
  have hsub:=actualPhysicalBoundedMultiplier_sub n hn p hp hb g L hg hL
  have hcongr:actualPhysicalBoundedMultiplier n hn p hp hb H hH=
      actualPhysicalBoundedMultiplier n hn p hp hb (fun B=>g B-L B) (actualL2_sub g L hg hL):=by congr 1
  rw [←hcongr,hF,he] at hsub
  funext B
  have hh:=congrFun hsub B
  linear_combination -hh

theorem actualOrientedConveyorDifference_sub (rev:Bool) (f g:Finset Site→ℂ):
    actualOrientedConveyorDifference rev (fun B=>f B-g B)=
      (fun B=>actualOrientedConveyorDifference rev f B-actualOrientedConveyorDifference rev g B):=by
  funext B;unfold actualOrientedConveyorDifference;ring

theorem actualOrientedConveyorDifference_scale (rev:Bool) (s:ℂ) (f:Finset Site→ℂ):
    actualOrientedConveyorDifference rev (fun B=>s*f B)=
      (fun B=>s*actualOrientedConveyorDifference rev f B):=by
  funext B;unfold actualOrientedConveyorDifference;ring

#print axioms actualCutoffMinusPlateauLow
#print axioms actualOrientedConveyorDifference_sub
end
end ASEPTwoPin
