import ASEPActualFiniteVerticalOrbitOutput
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩

def actualConveyorCloudDifference (g:Finset Site→ℂ) (B:Finset Site):ℂ:=g (successorCloud B)-g B

theorem actualConveyorCloudDifference_l2 (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    Summable fun B=>‖actualConveyorCloudDifference g B‖^2:=by
  have hs:=hg.comp_injective successorCloud_injective
  apply ((hs.add hg).mul_left 2).of_nonneg_of_le (fun _=>sq_nonneg _) _
  intro B
  unfold actualConveyorCloudDifference
  have ht:=norm_sub_le (g (successorCloud B)) (g B)
  have hh:‖g (successorCloud B)-g B‖^2≤(‖g (successorCloud B)‖+‖g B‖)^2:=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 ht
  simp only [Function.comp_def]
  nlinarith [sq_nonneg (‖g (successorCloud B)‖-‖g B‖)]

theorem actualConveyorDifferenceMass (n:ℕ) (g:Finset Site→ℂ):
    homogeneousSqMass n (actualConveyorCloudDifference g)≤(n:ℝ≥0∞)*complexExchangeEnergy n g:=
  (actualConveyorRowsShiftEnergy n g).trans (mul_le_mul_left' (rows_le_global_energy n g) _)

theorem actualLowConveyorStripOutput (n:ℕ) (hn:0<n) (δ:ℝ) (hδ0:0≤δ) (hδ:δ<Real.pi)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    let V:=actualConveyorCloudDifference g
    let hV:=actualConveyorCloudDifference_l2 g hg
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
      change g (successorCloud (verticalShiftCloud p A.val.val))-g (verticalShiftCloud p A.val.val)=0
      exact actualConveyorOrbitSupport _ _ _ hp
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
  simpa only [mul_assoc] using mul_le_mul_left' (actualConveyorDifferenceMass n g) (ENNReal.ofReal (2*(n:ℝ)*(δ/Real.pi)))

theorem actualLowConveyorBallOutput (n:ℕ) (hn:0<n) (δ:ℝ) (hδ0:0≤δ) (hδ:δ<Real.pi)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    let V:=actualConveyorCloudDifference g
    let hV:=actualConveyorCloudDifference_l2 g hg
    homogeneousSqMass n (actualPhysicalBallProjection n hn δ V hV)≤
      ENNReal.ofReal (2*(n:ℝ)*(δ/Real.pi)) * (n:ℝ≥0∞)*complexExchangeEnergy n g:=by
  intro V hV
  exact (actualPhysicalBallMassLeStrip n hn δ V hV).trans (actualLowConveyorStripOutput n hn δ hδ0 hδ g hg)

theorem actualLowPinnedConveyorBallOutput (m:ℕ) (hm:0<m) (δ:ℝ) (hδ0:0≤δ) (hδ:δ<Real.pi)
    (a:Site) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hgcard:∀ B,B.card≠m+1→g B=0):
    let H:=pinSlice a g
    let hH:=pinSlice_l2 g a hg
    let V:=actualConveyorCloudDifference H
    let hV:=actualConveyorCloudDifference_l2 H hH
    homogeneousSqMass m (actualPhysicalBallProjection m hm δ V hV)≤
      ENNReal.ofReal (2*(m:ℝ)*(δ/Real.pi))*(m:ℝ≥0∞)*((1+192*(m:ℝ≥0∞))*complexExchangeEnergy (m+1) g):=by
  intro H hH V hV
  exact (actualLowConveyorBallOutput m hm δ hδ0 hδ H hH).trans
    (mul_le_mul_left' (actualPinSliceEnergy m g a hgcard hg) _)

#print axioms actualLowConveyorStripOutput
#print axioms actualLowConveyorBallOutput
#print axioms actualLowPinnedConveyorBallOutput
end
end ASEPTwoPin
