import ASEPActualConveyorLowInputBall
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def actualOrientedConveyor (rev:Bool):Finset Site≃Finset Site:=
  if rev then actualConveyorCloudEquiv.symm else actualConveyorCloudEquiv

theorem actualOrientedConveyor_card (rev:Bool) (B:Finset Site): (actualOrientedConveyor rev B).card=B.card:=by
  cases rev
  · simp [actualOrientedConveyor,actualConveyorCloudEquiv,successorCloud]
  · simp [actualOrientedConveyor,actualConveyorCloudEquiv,predecessorCloud_card]

def actualOrientedConveyorDifference (rev:Bool) (g:Finset Site→ℂ) (B:Finset Site):ℂ:=
  g (actualOrientedConveyor rev B)-g B

theorem actualOrientedConveyorDifference_l2 (rev:Bool) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    Summable fun B=>‖actualOrientedConveyorDifference rev g B‖^2:=by
  cases rev
  · exact actualConveyorCloudDifference_l2 g hg
  · exact actualReverseConveyorCloudDifference_l2 g hg

theorem actualOrientedConveyorDifferenceMass (rev:Bool) (n:ℕ) (g:Finset Site→ℂ):
    homogeneousSqMass n (actualOrientedConveyorDifference rev g)≤(n:ℝ≥0∞)*complexExchangeEnergy n g:=by
  cases rev
  · exact actualConveyorDifferenceMass n g
  · exact actualReverseConveyorDifferenceMass n g

theorem actualOrientedConveyorDifferenceBound (rev:Bool) (n:ℕ) (g:Finset Site→ℂ):
    homogeneousSqMass n (actualOrientedConveyorDifference rev g)≤4*homogeneousSqMass n g:=by
  let e:=actualOrientedConveyor rev
  have hh:homogeneousSqMass n (fun B=>g (e B))=homogeneousSqMass n g:=by
    unfold homogeneousSqMass
    calc
      _=(∑'B,if (e B).card=n then ENNReal.ofReal (‖g (e B)‖^2) else 0):=by
        apply tsum_congr;intro B;rw [actualOrientedConveyor_card rev B]
      _=_:=e.tsum_eq (fun B:Finset Site=>if B.card=n then ENNReal.ofReal (‖g B‖^2) else 0)
  change homogeneousSqMass n (fun B=>g (e B)-g B)≤_
  apply (homogeneousSqMass_sub n _ _).trans
  rw [hh]
  ring_nf
  exact le_rfl

theorem actualOrientedConveyorLowInput (rev:Bool) (n:ℕ) (hn:0<n) (δ:ℝ) (hδ0:0≤δ) (hδ:δ<Real.pi)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    homogeneousSqMass n (actualOrientedConveyorDifference rev (actualPhysicalBallProjection n hn δ g hg))≤
      (n:ℝ≥0∞)*ENNReal.ofReal (2*(δ/Real.pi))*complexExchangeEnergy n g:=by
  cases rev
  · exact actualLowConveyorBallInput n hn δ hδ0 hδ g hg
  · exact actualLowReverseConveyorBallInput n hn δ hδ0 hδ g hg

theorem actualOrientedConveyorLowOutput (rev:Bool) (n:ℕ) (hn:0<n) (δ:ℝ) (hδ0:0≤δ) (hδ:δ<Real.pi)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    homogeneousSqMass n (actualPhysicalBallProjection n hn δ (actualOrientedConveyorDifference rev g)
      (actualOrientedConveyorDifference_l2 rev g hg))≤
      ENNReal.ofReal (2*(n:ℝ)*(δ/Real.pi))*(n:ℝ≥0∞)*complexExchangeEnergy n g:=by
  cases rev
  · exact actualLowConveyorBallOutput n hn δ hδ0 hδ g hg
  · exact actualLowReverseConveyorBallOutput n hn δ hδ0 hδ g hg

#print axioms actualOrientedConveyorDifferenceBound
#print axioms actualOrientedConveyorLowInput
#print axioms actualOrientedConveyorLowOutput
end
end ASEPTwoPin
