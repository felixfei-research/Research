import ASEPActualConveyorCommutatorFixedDegree
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 800000

theorem actualScalarMassContract (n:ℕ) (s:ℂ) (hs:‖s‖≤1) (g:Finset Site→ℂ):
    homogeneousSqMass n (fun B=>s*g B)≤homogeneousSqMass n g:=by
  rw [actualHomogeneousMassScale]
  have h:ENNReal.ofReal (‖s‖^2)≤1:=by
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ‖s‖,mul_nonneg (norm_nonneg s) (sub_nonneg.mpr hs)])
  exact (mul_le_mul_right' h _).trans_eq (one_mul _)

theorem actualConveyorCommutatorLowBound (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C R:ℝ) (hc:0<c) (hC:0<C) (n:ℕ) (hn:0<n) (r:ℝ) (hr:C*actualVacancyCutoffDelta γ c n≤r)
    (hr0:0≤r) (hrπ:r<Real.pi) (rev:Bool)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hcard:∀B,B.card≠n→g B=0):
    let p:=actualCutoffTorusSymbol χ1 χ2 γ c C R n
    let hp:=actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C R n
    let hb:=actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C R n
    let D:=actualOrientedConveyorDifference rev
    let V:=D g
    let hV:=actualOrientedConveyorDifference_l2 rev g hg
    homogeneousSqMass n (fun B=>D (actualPhysicalBoundedMultiplier n hn p hp hb g hg) B-actualPhysicalBoundedMultiplier n hn p hp hb V hV B)≤
      8*((n:ℝ≥0∞)*ENNReal.ofReal (2*(r/Real.pi))*complexExchangeEnergy n g+
        ENNReal.ofReal (2*(n:ℝ)*(r/Real.pi))*(n:ℝ≥0∞)*complexExchangeEnergy n g):=by
  intro p hp hb D V hV
  let L:=actualPhysicalBallProjection n hn r g hg
  let hL:=actualPhysicalBallL2 n hn r g hg
  let W:=actualPhysicalBallProjection n hn r V hV
  let hW:=actualPhysicalBallL2 n hn r V hV
  let s:=actualDoubleLogPlateauScalar χ1 χ2 γ R n
  let A:=(n:ℝ≥0∞)*ENNReal.ofReal (2*(r/Real.pi))*complexExchangeEnergy n g
  let B:=ENNReal.ofReal (2*(n:ℝ)*(r/Real.pi))*(n:ℝ≥0∞)*complexExchangeEnergy n g
  let F:=fun f hf=>actualPhysicalBoundedMultiplier n hn p hp hb f hf
  have hs:‖s‖≤1:=actualDoubleLogPlateauScalar_bound χ1 χ2 hb1 hb2 γ R n
  have hF:homogeneousSqMass n (D (F L hL))≤A:=by
    have he:=actualPhysicalBallBoundedCommutation n hn r p hp hb g hg
    change actualPhysicalBallProjection n hn r (F g hg) (actualPhysicalBoundedMultiplierL2 n hn p hp hb g hg)=F L hL at he
    rw [←he]
    apply (actualOrientedConveyorLowInput rev n hn r hr0 hrπ (F g hg) (actualPhysicalBoundedMultiplierL2 n hn p hp hb g hg)).trans
    exact mul_le_mul_left' (actualPhysicalBoundedMultiplierEnergy n hn p hp hb g hg) _
  have hLmass:homogeneousSqMass n (D L)≤A:=actualOrientedConveyorLowInput rev n hn r hr0 hrπ g hg
  have hWmass:homogeneousSqMass n W≤B:=actualOrientedConveyorLowOutput rev n hn r hr0 hrπ g hg
  have hleft:homogeneousSqMass n (D (fun X=>F L hL X-s*L X))≤4*A:=by
    unfold D
    rw [actualOrientedConveyorDifference_sub,actualOrientedConveyorDifference_scale]
    apply (homogeneousSqMass_sub n _ _).trans
    apply (mul_le_mul_left' (add_le_add hF ((actualScalarMassContract n s hs (D L)).trans hLmass)) 2).trans_eq
    ring
  have hright:homogeneousSqMass n (fun X=>F W hW X-s*W X)≤4*B:=by
    apply (homogeneousSqMass_sub n _ _).trans
    apply (mul_le_mul_left' (add_le_add ((actualPhysicalBoundedMultiplierMass n hn p hp hb W hW).trans hWmass) ((actualScalarMassContract n s hs W).trans hWmass)) 2).trans_eq
    ring
  have he:=actualConveyorCommutatorLowFormula χ1 χ2 hm1 hm2 hb1 hb2 γ c C R hc hC n hn r hr rev g hg hcard
  change (fun X=>D (F g hg) X-F V hV X)=(fun X=>D (fun T=>F L hL T-s*L T) X-(F W hW X-s*W X)) at he
  change homogeneousSqMass n (fun X=>D (F g hg) X-F V hV X)≤8*(A+B)
  rw [he]
  apply (homogeneousSqMass_sub n _ _).trans
  apply (mul_le_mul_left' (add_le_add hleft hright) 2).trans_eq
  ring

#print axioms actualConveyorCommutatorLowBound
end
end ASEPTwoPin
