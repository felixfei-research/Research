import ASEPActualForwardTaggedPinLowering
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩

def actualReverseConveyorCloudDifference (g:Finset Site→ℂ) (B:Finset Site):ℂ:=g (predecessorCloud B)-g B

theorem actualReverseConveyorCloudDifference_l2 (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    Summable fun B=>‖actualReverseConveyorCloudDifference g B‖^2:=by
  have hi:Function.Injective predecessorCloud:=fun _ _ h=>by simpa only [successor_predecessor_cloud] using congrArg successorCloud h
  have hs:=hg.comp_injective hi
  apply ((hs.add hg).mul_left 2).of_nonneg_of_le (fun _=>sq_nonneg _) _
  intro B
  unfold actualReverseConveyorCloudDifference
  have ht:=norm_sub_le (g (predecessorCloud B)) (g B)
  have hh:‖g (predecessorCloud B)-g B‖^2≤(‖g (predecessorCloud B)‖+‖g B‖)^2:=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 ht
  simp only [Function.comp_def]
  nlinarith [sq_nonneg (‖g (predecessorCloud B)‖-‖g B‖)]

def actualConveyorCloudEquiv:Finset Site≃Finset Site:=⟨successorCloud,predecessorCloud,predecessor_successor_cloud,successor_predecessor_cloud⟩

theorem actualReverseConveyorDifferenceMass (n:ℕ) (g:Finset Site→ℂ):
    homogeneousSqMass n (actualReverseConveyorCloudDifference g)≤(n:ℝ≥0∞)*complexExchangeEnergy n g:=by
  have he:homogeneousSqMass n (actualReverseConveyorCloudDifference g)=homogeneousSqMass n (actualConveyorCloudDifference g):=by
    unfold homogeneousSqMass
    rw [←actualConveyorCloudEquiv.tsum_eq (fun B=>if B.card=n then ENNReal.ofReal (‖actualReverseConveyorCloudDifference g B‖^2) else 0)]
    apply tsum_congr;intro B
    change (if (successorCloud B).card=n then ENNReal.ofReal (‖g (predecessorCloud (successorCloud B))-g (successorCloud B)‖^2) else 0)=_
    rw [show (successorCloud B).card=B.card by simp [successorCloud],predecessor_successor_cloud,norm_sub_rev]
    rfl
  rw [he]
  exact actualConveyorDifferenceMass n g

theorem actualReverseConveyorOrbitSupport (B:Finset Site) (g:Finset Site→ℂ) (k:ℤ)
    (hk:k∉rowHitShifts B ({-1,0}:Finset ℤ)):
    g (predecessorCloud (verticalShiftCloud k B))-g (verticalShiftCloud k B)=0:=by
  have h:successorCloud (verticalShiftCloud k B)=verticalShiftCloud k B:=by
    apply conveyorCloud_fixed_withoutRows
    intro p hp hd
    exact hk ((rowHitShift_iff _ _ _).mpr ⟨p,hp,hd⟩)
  have hp:=congrArg predecessorCloud h
  rw [predecessor_successor_cloud] at hp
  rw [←hp]
  simp

theorem actualLowReverseConveyorStripOutput (n:ℕ) (hn:0<n) (δ:ℝ) (hδ0:0≤δ) (hδ:δ<Real.pi)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    let V:=actualReverseConveyorCloudDifference g
    let hV:=actualReverseConveyorCloudDifference_l2 g hg
    homogeneousSqMass n (actualCloudMomentumProjection n hn δ V hV)≤
      ENNReal.ofReal (2*(n:ℝ)*(δ/Real.pi)) * (n:ℝ≥0∞)*complexExchangeEnergy n g:=by
  intro V hV
  have h:homogeneousSqMass n (actualCloudMomentumProjection n hn δ V hV)≤
      ENNReal.ofReal (2*(n:ℝ)*(δ/Real.pi))*homogeneousSqMass n V:=by
    rw [homogeneousSqMass_orbit n hn,homogeneousSqMass_orbit n hn,←ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro A
    simp_rw [actualCloudProjection_orbit]
    let u:=physicalOrbitSeq n V hV A
    let s:=rowHitShifts A.val.val ({-1,0}:Finset ℤ)
    have hs:∀ p,p∉s→u p=0:=by
      intro p hp
      change g (predecessorCloud (verticalShiftCloud p A.val.val))-g (verticalShiftCloud p A.val.val)=0
      exact actualReverseConveyorOrbitSupport _ _ _ hp
    have hcard:(s.card:ℝ)≤2*(n:ℝ):=by exact_mod_cast (actualConveyorRowOrbitCard A.val.val).trans_eq (by rw [A.property])
    have hband:=actualFiniteOrbitBandOutput δ hδ0 hδ u s hs
    have hsum:(∑' p:ℤ,‖actualOrbitMomentumProjection δ u p‖^2)≤(2*(n:ℝ)*(δ/Real.pi))*(∑' p:ℤ,‖u p‖^2):=by
      apply hband.trans
      have hf:0≤(δ/Real.pi)*(∑' p:ℤ,‖u p‖^2):=mul_nonneg (by positivity) (tsum_nonneg fun _=>sq_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_right hcard hf]
    have hsu:Summable fun p:ℤ=>‖u p‖^2:=by simpa using (lp.memℓp u).summable (by norm_num)
    have hsp:Summable fun p:ℤ=>‖actualOrbitMomentumProjection δ u p‖^2:=by simpa using (lp.memℓp (actualOrbitMomentumProjection δ u)).summable (by norm_num)
    change (∑' p:ℤ,ENNReal.ofReal (‖actualOrbitMomentumProjection δ u p‖^2))≤
      ENNReal.ofReal (2*(n:ℝ)*(δ/Real.pi))*(∑' p:ℤ,ENNReal.ofReal (‖u p‖^2))
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hsp,←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hsu,←ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hsum
  apply h.trans
  simpa only [mul_assoc] using mul_le_mul_left' (actualReverseConveyorDifferenceMass n g) (ENNReal.ofReal (2*(n:ℝ)*(δ/Real.pi)))

theorem actualLowReverseConveyorBallOutput (n:ℕ) (hn:0<n) (δ:ℝ) (hδ0:0≤δ) (hδ:δ<Real.pi)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    let V:=actualReverseConveyorCloudDifference g
    let hV:=actualReverseConveyorCloudDifference_l2 g hg
    homogeneousSqMass n (actualPhysicalBallProjection n hn δ V hV)≤
      ENNReal.ofReal (2*(n:ℝ)*(δ/Real.pi)) * (n:ℝ≥0∞)*complexExchangeEnergy n g:=by
  intro V hV
  exact (actualPhysicalBallMassLeStrip n hn δ V hV).trans (actualLowReverseConveyorStripOutput n hn δ hδ0 hδ g hg)

theorem actualLowPinnedReverseConveyorBallOutput (m:ℕ) (hm:0<m) (δ:ℝ) (hδ0:0≤δ) (hδ:δ<Real.pi)
    (a:Site) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hgcard:∀ B,B.card≠m+1→g B=0):
    let H:=pinSlice a g
    let hH:=pinSlice_l2 g a hg
    let V:=actualReverseConveyorCloudDifference H
    let hV:=actualReverseConveyorCloudDifference_l2 H hH
    homogeneousSqMass m (actualPhysicalBallProjection m hm δ V hV)≤
      ENNReal.ofReal (2*(m:ℝ)*(δ/Real.pi))*(m:ℝ≥0∞)*((1+192*(m:ℝ≥0∞))*complexExchangeEnergy (m+1) g):=by
  intro H hH V hV
  exact (actualLowReverseConveyorBallOutput m hm δ hδ0 hδ H hH).trans
    (mul_le_mul_left' (actualPinSliceEnergy m g a hgcard hg) _)

#print axioms actualLowReverseConveyorStripOutput
#print axioms actualLowReverseConveyorBallOutput
#print axioms actualLowPinnedReverseConveyorBallOutput
end
end ASEPTwoPin
