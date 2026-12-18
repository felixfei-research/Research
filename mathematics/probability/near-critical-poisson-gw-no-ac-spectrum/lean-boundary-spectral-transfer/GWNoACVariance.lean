import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic

open scoped BigOperators InnerProductSpace
open Finset
noncomputable section
namespace GWNoAC

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def avg {ι : Type*} [Fintype ι] (w : ι→ℝ) (f : ι→F) : F := ∑ i,w i • f i

theorem variance_identity {ι : Type*} [Fintype ι] (w : ι→ℝ) (f : ι→F) (hOne : ∑ i,w i=1) :
    ‖avg w f‖^2 + (∑ i,w i * ‖f i-avg w f‖^2) = ∑ i,w i*‖f i‖^2 := by
  let v := avg w f
  have hi : (∑ i,w i*⟪f i,v⟫_ℝ)=‖v‖^2 := by
    rw [←real_inner_self_eq_norm_sq]
    conv_rhs => lhs; unfold v avg
    rw [sum_inner]
    simp only [real_inner_smul_left]
  have hnorm (i : ι) : ‖f i-v‖^2=‖f i‖^2 - 2*⟪f i,v⟫_ℝ+‖v‖^2 := by
    rw [sub_eq_add_neg,norm_add_sq_real,inner_neg_right,norm_neg]
    ring
  change ‖v‖^2+(∑ i,w i*‖f i-v‖^2)=_
  simp_rw [hnorm,mul_add,mul_sub]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,hOne,one_mul,
      show (∑ i,w i*(2*⟪f i,v⟫_ℝ))=2*(∑ i,w i*⟪f i,v⟫_ℝ) by rw [Finset.mul_sum]; apply sum_congr rfl; intro i _; ring,
    hi]
  ring

theorem two_pair_variance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι→ℝ) (f : ι→F) (hOne : ∑ i,w i=1) (hw : ∀ i,0≤w i)
    (i j k : ι) (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (hi : 0<w i) (hj : 0<w j) (hk : w k=w j)
    (N : ℝ) (hN : 0≤N) (hBound : ∀ a,‖f a‖≤N) :
    ‖avg w f‖^2 + (w i*w j/2)*(‖f i-f j‖^2+‖f i-f k‖^2) ≤ N^2 := by
  let v := avg w f
  let a := w i
  let b := w j
  let g := fun r : ι=>w r*‖f r-v‖^2
  have hn (r : ι) : 0≤g r := mul_nonneg (hw _) (sq_nonneg _)
  have hThree : g i+g j+g k ≤ ∑ r,g r := by
    have hh := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i,j,k}:Finset ι)) (fun r _ _=>hn r)
    simpa [Finset.sum_insert,Finset.mem_insert,hij,hik,hjk,add_assoc] using hh
  have hMass : a+b+b≤1 := by
    have hh := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i,j,k}:Finset ι)) (fun r _ _=>hw r)
    rw [hOne] at hh
    simpa [a,b,Finset.sum_insert,Finset.mem_insert,hij,hik,hjk,hk,add_assoc] using hh
  have ha1 : a≤1 := by dsimp [a,b] at hMass ⊢; linarith [hw j]
  have hbb : 2*b≤1 := by dsimp [a,b] at hMass ⊢; linarith [hw i]
  have hTriangle (x y : F) :
      ‖x-y‖^2≤2*(‖x-v‖^2+‖y-v‖^2) := by
    have hh : ‖x-y‖≤‖x-v‖+‖y-v‖ := by
      rw [←sub_sub_sub_cancel_right x y v]
      exact norm_sub_le _ _
    have h := pow_le_pow_left₀ (norm_nonneg _) hh 2
    nlinarith [sq_nonneg (‖x-v‖-‖y-v‖)]
  have hPair : (a*b/2)*(‖f i-f j‖^2+‖f i-f k‖^2) ≤ g i+g j+g k := by
    have hx := hTriangle (f i) (f j)
    have hy := hTriangle (f i) (f k)
    have hab : 0≤a*b/2 := by dsimp [a,b]; positivity
    have hP := mul_le_mul_of_nonneg_left (add_le_add hx hy) hab
    have h1 := mul_le_mul_of_nonneg_right hbb (show 0≤a*‖f i-v‖^2 by dsimp [a]; positivity)
    have h2 := mul_le_mul_of_nonneg_right ha1 (show 0≤b*‖f j-v‖^2 by dsimp [b]; positivity)
    have h3 := mul_le_mul_of_nonneg_right ha1 (show 0≤b*‖f k-v‖^2 by dsimp [b]; positivity)
    change _ ≤ w i*‖f i-v‖^2+w j*‖f j-v‖^2+w k*‖f k-v‖^2
    rw [hk]
    change _ ≤ a*‖f i-v‖^2+b*‖f j-v‖^2+b*‖f k-v‖^2
    nlinarith
  have hB : (∑ r,w r*‖f r‖^2)≤N^2 := by
    calc
      _ ≤ ∑ r,w r*N^2 := sum_le_sum fun r _=>mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hBound r) 2) (hw r)
      _ = _ := by rw [←Finset.sum_mul,hOne,one_mul]
  have hV := variance_identity w f hOne
  exact (add_le_add_left (hPair.trans hThree) _).trans (hV.le.trans hB)

#print axioms two_pair_variance
end GWNoAC
