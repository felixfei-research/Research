import ASEPActualJointMarkedEnergyContraction
open Finset BigOperators ENNReal MeasureTheory Set Filter
namespace ASEPTwoPin
noncomputable section

theorem actualLowRPBallOneLeg (n:ℕ) (hn:0<n) (δ:ℝ) (hd0:0≤δ) (hd:δ<Real.pi)
    (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2)
    (hgcard:∀ B,B.card≠n→g B=0):
    ENNReal.ofReal (‖actualRPFormL2 (actualPhysicalBallProjection n hn δ f hf) g‖^2)≤
       (24+9*(4608:ℝ≥0∞)^2)*ENNReal.ofReal (2*(δ/Real.pi))*(n:ℝ≥0∞)^3*
         complexExchangeEnergy n g*complexExchangeEnergy n f :=by
  have h:=actualStripRangeRPSkew n hn δ hd0 hd (actualPhysicalBallProjection n hn δ f hf) g
    (actualPhysicalBallL2 n hn δ f hf) hg hgcard (actualBallVerticalStripInclusion n hn δ f hf)
  exact h.trans (mul_le_mul_left' (actualPhysicalBallEnergyContraction n hn δ f hf) _)

theorem actualLowRPBallSymmetric (n:ℕ) (hn:0<n) (δ:ℝ) (hd0:0≤δ) (hd:δ<Real.pi)
    (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2)
    (hfcard:∀ B,B.card≠n→f B=0) (hgcard:∀ B,B.card≠n→g B=0):
    ENNReal.ofReal ((‖actualRPFormL2 (actualPhysicalBallProjection n hn δ f hf) g‖+
      ‖actualRPFormL2 f (actualPhysicalBallProjection n hn δ g hg)‖)^2)≤
      4*(24+9*(4608:ℝ≥0∞)^2)*ENNReal.ofReal (2*(δ/Real.pi))*(n:ℝ≥0∞)^3*
        complexExchangeEnergy n g*complexExchangeEnergy n f :=by
  let a:=‖actualRPFormL2 (actualPhysicalBallProjection n hn δ f hf) g‖
  let b:=‖actualRPFormL2 f (actualPhysicalBallProjection n hn δ g hg)‖
  let c:ℝ≥0∞:=(24+9*(4608:ℝ≥0∞)^2)*ENNReal.ofReal (2*(δ/Real.pi))*(n:ℝ≥0∞)^3*
    complexExchangeEnergy n g*complexExchangeEnergy n f
  have h1:ENNReal.ofReal (a^2)≤c:=actualLowRPBallOneLeg n hn δ hd0 hd f g hf hg hgcard
  have h2:ENNReal.ofReal (b^2)≤c:=by
    unfold b;rw [actualRPFormL2_skew_norm]
    apply (actualLowRPBallOneLeg n hn δ hd0 hd g f hg hf hfcard).trans
    unfold c;ring_nf;exact le_rfl
  have h3:(a+b)^2≤2*(a^2+b^2):=by nlinarith [sq_nonneg (a-b)]
  apply (ENNReal.ofReal_le_ofReal h3).trans
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  norm_num only [ENNReal.ofReal_ofNat]
  calc
    _ ≤ 2*(c+c):=mul_le_mul_left' (add_le_add h1 h2) _
    _ = _ :=by unfold c;ring

#print axioms actualLowRPBallSymmetric
end
end ASEPTwoPin
