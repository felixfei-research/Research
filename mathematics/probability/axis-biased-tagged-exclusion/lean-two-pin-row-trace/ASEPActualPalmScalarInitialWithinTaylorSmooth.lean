import ASEPActualPalmCylinderResolventDense
import ASEPActualPalmScalarAnalyticRangeSmooth
import ASEPActualPalmScalarTaylorRemainderSmooth
open Filter Topology Set
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmScalarInitialWithinTaylorSmooth (F:ℝ→ℝ) (t:ℝ) (ht:0<t)
    (a:ℕ→ℝ) (m:ℕ) (C K:ℝ) (hC:0≤C) (hK:0≤K)
    (hF:ContDiffOn ℝ (↑(⊤ : ℕ∞)) F (Icc 0 t))
    (hstart:∀n:ℕ,iteratedDerivWithin n F (Icc 0 t) 0=a n)
    (hDer:∀n:ℕ,∀x∈Icc 0 t,|iteratedDerivWithin n F (Icc 0 t) x|≤K*C^n*((m+n).factorial:ℝ)/(m.factorial:ℝ)) (k:ℕ):
    |F t-∑n∈Finset.range k,a n/(n.factorial:ℝ)*t^n|≤K*actualPalmTaylorEnvelope m (C*t) k:=by
  cases k with
  | zero=>
    simpa [actualPalmTaylorEnvelope,iteratedDerivWithin_zero,mul_div_assoc] using hDer 0 t ⟨ht.le,le_rfl⟩
  | succ k=>
    obtain ⟨x,hx,hr⟩:=taylor_mean_remainder_lagrange ht (hF.of_le (by exact_mod_cast (le_top : (k:ℕ∞)≤⊤)))
      ((hF.differentiableOn_iteratedDerivWithin (by exact_mod_cast ENat.coe_lt_top k) (uniqueDiffOn_Icc ht)).mono Ioo_subset_Icc_self)
    rw [actualPalmTaylorWithinEvalSumSmooth] at hr
    simp_rw [hstart,sub_zero] at hr
    rw [hr,abs_div,abs_mul,abs_pow,abs_of_pos ht,abs_of_nonneg (by positivity:0≤((k+1).factorial:ℝ))]
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hDer (k+1) x (Ioo_subset_Icc_self hx)) (pow_nonneg ht.le _)) (by positivity)).trans_eq
    unfold actualPalmTaylorEnvelope
    rw [mul_pow]
    have hm:(m.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero m
    have hk:((k+1).factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero (k+1)
    field_simp

#print axioms actualPalmScalarInitialWithinTaylorSmooth
end
end ASEPTwoPin
