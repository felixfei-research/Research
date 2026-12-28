import ASEPActualReferenceGraphMass
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualReferenceEnergy_le_mass (n:ℕ) (f:Finset Site→ℂ):
    complexExchangeEnergy n f≤(32*n:ℕ)*homogeneousSqMass n f:=by
  rw [actualReferenceIndexEnergy]
  have h:∀a:ActualReferenceIndex n,ENNReal.ofReal (‖f a.val.1-f (swapSet a.val.2.1 a.val.2.2 a.val.1)‖^2)≤
    2*ENNReal.ofReal (‖f a.val.1‖^2)+2*ENNReal.ofReal (‖f (swapSet a.val.2.1 a.val.2.2 a.val.1)‖^2):=by
    intro a
    rw [←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),
      ←ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have ht:=norm_sub_le (f a.val.1) (f (swapSet a.val.2.1 a.val.2.2 a.val.1))
    apply ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr ht).trans
    nlinarith [sq_nonneg (‖f a.val.1‖-‖f (swapSet a.val.2.1 a.val.2.2 a.val.1)‖)]
  apply (ENNReal.tsum_le_tsum h).trans
  rw [ENNReal.tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left]
  have he:(∑'a:ActualReferenceIndex n,ENNReal.ofReal (‖f (swapSet a.val.2.1 a.val.2.2 a.val.1)‖^2))=
      ∑'a:ActualReferenceIndex n,ENNReal.ofReal (‖f a.val.1‖^2):=
    (actualReferenceSwapEquiv n).tsum_eq (fun a:ActualReferenceIndex n=>ENNReal.ofReal (‖f a.val.1‖^2))
  rw [he]
  apply (add_le_add (mul_le_mul_left' (actualReferenceIndexMass n f) 2) (mul_le_mul_left' (actualReferenceIndexMass n f) 2)).trans_eq
  push_cast
  ring

def actualReferenceQ0 (n:ℕ) (f:Finset Site→ℂ) (B:Finset Site):ℂ:=
  if B.card=n then ∑ e∈actualReferenceActiveEdges B,(f B-f (swapSet e.1 e.2 B)) else 0

theorem actualReferenceQ0_point (n:ℕ) (f:Finset Site→ℂ) (B:Finset Site):
    ENNReal.ofReal (‖actualReferenceQ0 n f B‖^2)≤
    (8*n:ℕ)*(if B.card=n then ∑e∈actualReferenceActiveEdges B,ENNReal.ofReal (‖f B-f (swapSet e.1 e.2 B)‖^2) else 0):=by
  classical
  by_cases h:B.card=n
  · simp only [actualReferenceQ0,h,if_true]
    have hs:=norm_sum_le (actualReferenceActiveEdges B) (fun e=>f B-f (swapSet e.1 e.2 B))
    have hc:=Finset.sum_mul_sq_le_sq_mul_sq (s:=actualReferenceActiveEdges B) (f:=fun _=> (1:ℝ)) (g:=fun e=>‖f B-f (swapSet e.1 e.2 B)‖)
    simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hc
    rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _),←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    apply ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg (fun _ _=>norm_nonneg _))).mpr hs).trans
    apply hc.trans
    apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
    exact_mod_cast (actualReferenceActiveEdges_card B).trans_eq (by rw [h])
  · simp [actualReferenceQ0,h]

theorem actualReferenceQ0_bound (n:ℕ) (f:Finset Site→ℂ):
    (∑' B:Finset Site,ENNReal.ofReal (‖actualReferenceQ0 n f B‖^2))≤
    (8*n:ℕ)*complexExchangeEnergy n f:=by
  apply (ENNReal.tsum_le_tsum (actualReferenceQ0_point n f)).trans_eq
  rw [ENNReal.tsum_mul_left,←actualReferenceFiniteEnergy]

#print axioms actualReferenceEnergy_le_mass
#print axioms actualReferenceQ0_bound
end
end ASEPTwoPin
