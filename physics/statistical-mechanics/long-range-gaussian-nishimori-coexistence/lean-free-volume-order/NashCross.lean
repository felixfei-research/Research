import NashGaussianTail
import NashScales

noncomputable section
namespace NishimoriOrder
open Finset ProbabilityTheory MeasureTheory Function
open scoped BigOperators NNReal ENNReal

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def crossCoeff (α : ℝ) (r : I×J → ℝ) (a : Spin I) (b : Spin J) (A B : Bool) (e : I×J) :=
  ((r e)^(α/2)) * (sign A*sign (a e.1)) * (sign B*sign (b e.2))
def crossMean (α β : ℝ) (r : I×J → ℝ) (x : Spin I) (z : Spin J) (e : I×J) :=
  2*β*(r e)^(-α/2) * sign (x e.1) * sign (z e.2)

def corrOverlap {I : Type*} [Fintype I] (a x : Spin I) (A : Bool) :=
  ∑ i, sign A * sign (a i)*sign (x i)

theorem cross_actual_mean (α β : ℝ) (r : I×J → ℝ) (hr : ∀ e, 0<r e)
    (a : Spin I) (b : Spin J) (A B : Bool) (x : Spin I) (z : Spin J) :
    (∑ e, crossCoeff α r a b A B e*crossMean α β r x z e) =
      2*β*corrOverlap a x A*corrOverlap b z B := by
  unfold corrOverlap
  rw [← Finset.univ_product_univ,Finset.sum_product,mul_assoc,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h := hr (i,j)
  have R : (r (i,j))^(α/2) * (r (i,j))^(-α/2) = 1 := by
    rw [← Real.rpow_add h]
    simp only [neg_div]
    rw [add_neg_cancel,Real.rpow_zero]
  unfold crossCoeff crossMean
  dsimp only
  linear_combination 2*β*sign A*sign B*sign (a i)*sign (b j)*sign (x i)*sign (z j)*(R)

theorem cross_actual_variance (α : ℝ) (r : I×J → ℝ) (hr : ∀ e, 0<r e)
    (a : Spin I) (b : Spin J) (A B : Bool) :
    (↑(∑ e, varianceScale (crossCoeff α r a b A B e)) : ℝ) =
      ∑ e, (r e)^α := by
  rw [NNReal.coe_sum]
  apply Finset.sum_congr rfl
  intro e _
  change (crossCoeff α r a b A B e)^2 = _
  unfold crossCoeff
  simp_rw [mul_pow,sign_sq,mul_one]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (hr e).le]
  congr 1
  ring

theorem actual_two_child_corrected_weak_tail {α β U ℓ σ : ℝ}
    (hα : 0≤α) (hβ : 0≤β) (hU : 0<U) (hℓ : 0<ℓ) (hσ : 0<σ)
    (hI : (Fintype.card I:ℝ)=ℓ) (hJ : (Fintype.card J:ℝ)=ℓ)
    (r : I×J → ℝ) (hr : ∀ e, 0<r e ∧ r e≤U)
    (a : Spin I) (b : Spin J) (A B : Bool) (x : Spin I) (z : Spin J)
    (hA : ℓ*σ≤corrOverlap a x A) (hB : ℓ*σ≤corrOverlap b z B) :
    (gaussianVector (crossMean α β r x z)).real
      {y | (∑ e, crossCoeff α r a b A B e*y e)≤0} ≤
        Real.exp (-(2*β*ℓ^2*σ^2)^2/(2*(ℓ^2*U^α))) := by
  have U0 := Real.rpow_pos_of_pos hU α
  have L0 : 0≤ℓ*σ := (mul_pos hℓ hσ).le
  have hposA : 0≤corrOverlap a x A := L0.trans hA
  have hposB : 0≤corrOverlap b z B := L0.trans hB
  have ML : 2*β*ℓ^2*σ^2 ≤ (∑ e, crossCoeff α r a b A B e*crossMean α β r x z e) := by
    rw [cross_actual_mean α β r (fun e => (hr e).1)]
    calc
      2*β*ℓ^2*σ^2 = (2*β)*((ℓ*σ)*(ℓ*σ)) := by ring
      _ ≤ (2*β)*(corrOverlap a x A*corrOverlap b z B) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hA hB L0 hposA) (by positivity)
      _ = _ := by ring
  have M : 0≤∑ e, crossCoeff α r a b A B e*crossMean α β r x z e :=
    (by positivity : 0≤2*β*ℓ^2*σ^2).trans ML
  refine (actual_gaussian_wrong_sign _ _ M).trans ?_
  apply Real.exp_le_exp.mpr
  rw [cross_actual_variance α r (fun e => (hr e).1)]
  have V : (∑ e, (r e)^α) ≤ ℓ^2*U^α := by
    calc (∑ e, (r e)^α) ≤ ∑ _ : I×J, U^α := Finset.sum_le_sum fun e _ =>
          Real.rpow_le_rpow (hr e).1.le (hr e).2 hα
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,hI,hJ,pow_two]
  have qI : Nonempty I := Fintype.card_pos_iff.mp (by exact_mod_cast hI ▸ hℓ)
  have qJ : Nonempty J := Fintype.card_pos_iff.mp (by exact_mod_cast hJ ▸ hℓ)
  have Vp : 0 < ∑ e, (r e)^α := Finset.sum_pos (fun e _ => Real.rpow_pos_of_pos (hr e).1 α) Finset.univ_nonempty
  rw [neg_div,neg_div,neg_le_neg_iff]
  apply div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (by positivity) ML 2)
    (by positivity) (by linarith)
  
#print axioms actual_two_child_corrected_weak_tail
