import ASEPActualRPFullL2Form
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualRPFormL2_skew_norm (f g:Finset Site→ℂ):‖actualRPFormL2 g f‖=‖actualRPFormL2 f g‖:=by
  rw [actualRPFormL2_skew,norm_neg,norm_star]

theorem actualLowRPSymmetricStrip (n:ℕ) (hn:0<n) (δ:ℝ) (hd0:0≤δ) (hd:δ<Real.pi)
    (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2)
    (hfcard:∀ B,B.card≠n→f B=0) (hgcard:∀ B,B.card≠n→g B=0):
    ENNReal.ofReal ((‖actualRPFormL2 (actualCloudMomentumProjection n hn δ f hf) g‖+
      ‖actualRPFormL2 f (actualCloudMomentumProjection n hn δ g hg)‖)^2)≤
      4*(24+9*(4608:ℝ≥0∞)^2)*ENNReal.ofReal (2*(δ/Real.pi))*(n:ℝ≥0∞)^3*
        complexExchangeEnergy n g*complexExchangeEnergy n f :=by
  let a:=‖actualRPFormL2 (actualCloudMomentumProjection n hn δ f hf) g‖
  let b:=‖actualRPFormL2 f (actualCloudMomentumProjection n hn δ g hg)‖
  let c:ℝ≥0∞:=(24+9*(4608:ℝ≥0∞)^2)*ENNReal.ofReal (2*(δ/Real.pi))*(n:ℝ≥0∞)^3*
    complexExchangeEnergy n g*complexExchangeEnergy n f
  have h1:ENNReal.ofReal (a^2)≤c:=actualLowRPBothL2 n hn δ hd0 hd f g hf hg hgcard
  have h2:ENNReal.ofReal (b^2)≤c:=by
    unfold b
    rw [actualRPFormL2_skew_norm]
    apply (actualLowRPBothL2 n hn δ hd0 hd g f hg hf hfcard).trans
    unfold c;ring_nf;exact le_rfl
  have h3:(a+b)^2≤2*(a^2+b^2):=by nlinarith [sq_nonneg (a-b)]
  apply (ENNReal.ofReal_le_ofReal h3).trans
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  norm_num only [ENNReal.ofReal_ofNat]
  calc
    _ ≤ 2*(c+c):=mul_le_mul_left' (add_le_add h1 h2) _
    _ = _ :=by unfold c;ring

#print axioms actualLowRPSymmetricStrip
end
end ASEPTwoPin
