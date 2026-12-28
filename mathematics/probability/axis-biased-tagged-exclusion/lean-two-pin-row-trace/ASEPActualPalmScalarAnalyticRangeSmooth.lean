import ASEPActualPalmScalarResolventUniqueness
import ASEPActualPalmScalarAnalyticDerivativeSmooth
open Filter Topology Set
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmScalarAnalyticRangeSmooth (F:ℝ→ℝ) (a:ℕ→ℝ) (lam:ℝ) (hlam:0<lam)
    (m:ℕ) (C K:ℝ) (hC:0≤C) (hK:0≤K)
    (ha:∀n:ℕ,a (n+1)=lam*a n)
    (hCoeff:∀n:ℕ,|a n/(n.factorial:ℝ)|≤K*actualPalmTaylorEnvelope m C n)
    (hTaylor:∀t>0,C*t<1→∀k,|F t-∑n∈Finset.range k,(a n/(n.factorial:ℝ))*t^n|≤
      K*actualPalmTaylorEnvelope m (C*t) k)
    (hF:∀x>0,ContDiffAt ℝ (↑(⊤ : ℕ∞)) F x)
    (hDer:∀n:ℕ,∀x>0,|iteratedDeriv n F x|≤K*C^n*((m+n).factorial:ℝ)/(m.factorial:ℝ))
    (hBound:∀t>0,|F t|≤K):a 0=0:=by
  have he:∀n:ℕ,a n=a 0*lam^n:=by
    intro n
    induction n with
    | zero=>simp
    | succ n ih=>rw [ha,ih,pow_succ];ring
  have hA:=actualPalmScalarAnalyticFromDerivativeGrowthSmooth F m C K hC hK hF hDer
  let r:ℝ:=1/(C+1)
  have hr:0<r:=by unfold r;positivity
  apply actualPalmScalarBoundedExponentialZero F (a 0) lam r K hlam hr hA
  · intro t ht
    have ht':0<t:=ht.1
    have hCt:C*t<1:=by
      have hh:=mul_le_mul_of_nonneg_left ht.2.le hC
      have hh':C*r<1:=by unfold r;rw [mul_one_div,div_lt_iff₀ (by positivity:0<C+1)];linarith
      exact hh.trans_lt hh'
    exact actualPalmScalarInitialExponential F (a 0) lam m C K hC hK
      (by intro n; rw [←he n]; exact hCoeff n)
      (by intro t ht hCt k; have H:=hTaylor t ht hCt k; convert H using 2; congr 1; apply Finset.sum_congr rfl; intro n _; rw [he n]) t ht' hCt
  · exact hBound
#print axioms actualPalmScalarAnalyticRangeSmooth
end
end ASEPTwoPin
