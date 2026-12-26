import KleinGordonPureCubicScaling

open Finset
open scoped BigOperators
namespace KGActual
set_option maxHeartbeats 2300000

theorem cubic_weight_choose_pair (m i : ℕ) (hi : i≤m) :
    (((2*i).factorial:ℂ)*((2*(m-i)).factorial:ℂ)/((2*m).factorial:ℂ))=
      ((KGStokes.w m i:ℝ):ℂ) := by
  unfold KGStokes.w
  have h := Nat.choose_mul_factorial_mul_factorial (show 2*i≤2*m by omega)
  rw [show 2*m-2*i=2*(m-i) by omega] at h
  have hc : ((2*m).choose (2*i):ℂ)≠0 := by exact_mod_cast (Nat.choose_pos (show 2*i≤2*m by omega)).ne'
  have hf : ((2*m).factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero _
  push_cast
  field_simp [hc,hf]
  exact_mod_cast (by nlinarith only [h] : (2*i).factorial*(2*(m-i)).factorial*((2*m).choose (2*i))=(2*m).factorial)

theorem cubic_weight_choose (m i j : ℕ) (hi : i≤m) (hj : j≤m-i) :
    cubicWeight m i j=((KGStokes.w m i*KGStokes.w (m-i) j:ℝ):ℂ) := by
  unfold cubicWeight
  push_cast
  rw [←cubic_weight_choose_pair m i hi,←cubic_weight_choose_pair (m-i) j hj]
  have hf : ((2*(m-i)).factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hm : ((2*m).factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp [hm,hf] <;> ring

theorem cubic_w_zero (m : ℕ) : KGStokes.w m 0=1 := by simp [KGStokes.w]
theorem cubic_w_last (m : ℕ) : KGStokes.w m m=1 := by simp [KGStokes.w]
theorem cubic_w_nonneg (m i : ℕ) : 0≤KGStokes.w m i := by unfold KGStokes.w;positivity

theorem sum_range_two_endpoints {A : Type*} [AddCommMonoid A] (f : ℕ→A) (m : ℕ) (hm : 1≤m) :
    ∑ i∈Finset.range (m+1),f i=f 0+f m+∑ i∈Finset.Ico 1 m,f i := by
  have hs : Finset.range m=insert 0 (Finset.Ico 1 m) := by
    ext n;simp;omega
  rw [Finset.sum_range_succ,hs,Finset.sum_insert (by simp)]
  abel

noncomputable def cubicPairRemainder (m : ℕ) : Fourier :=
  ∑ i∈Finset.Ico 1 m,scalarFourier ((KGStokes.w m i:ℝ):ℂ)*cubicW 0*cubicW i*cubicW (m-i)

noncomputable def cubicTripleRemainder (m : ℕ) : Fourier :=
  ∑ i∈Finset.Ico 1 m,∑ j∈Finset.Ico 1 (m-i),
    scalarFourier ((KGStokes.w m i*KGStokes.w (m-i) j:ℝ):ℂ)*cubicW i*cubicW j*cubicW (m-i-j)

noncomputable def cubicRemainder (m : ℕ) : Fourier :=
  3*cubicPairRemainder m+cubicTripleRemainder m

/-- The three extreme corners of the actual cubic convolution give
the linearized leading state, all remaining terms are partitioned
into exactly two or three positive indices. -/
theorem cubic_weighted_decomposition (m : ℕ) (hm : 1≤m) :
    cubicWeighted m=3*cubicW 0^2*cubicW m+cubicRemainder m := by
  have h : cubicWeighted m=
      ∑ i∈Finset.range (m+1),∑ j∈Finset.range (m-i+1),
        scalarFourier ((KGStokes.w m i*KGStokes.w (m-i) j:ℝ):ℂ)*cubicW i*cubicW j*cubicW (m-i-j) := by
    unfold cubicWeighted
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [cubic_weight_choose _ _ _ (by have := Finset.mem_range.mp hi;omega) (by have := Finset.mem_range.mp hj;omega)]
  rw [h,sum_range_two_endpoints _ m hm]
  have h0 : (∑ j∈Finset.range (m-0+1),
        scalarFourier ((KGStokes.w m 0*KGStokes.w (m-0) j:ℝ):ℂ)*cubicW 0*cubicW j*cubicW (m-0-j))=
      2*cubicW 0^2*cubicW m+cubicPairRemainder m := by
    simp only [Nat.sub_zero,cubic_w_zero,one_mul]
    rw [sum_range_two_endpoints _ m hm,cubic_w_zero,cubic_w_last,Complex.ofReal_one,scalarFourier_one,one_mul,Nat.sub_self,Nat.sub_zero]
    change _+_+cubicPairRemainder m=_
    ring
  have hm' : (∑ j∈Finset.range (m-m+1),
        scalarFourier ((KGStokes.w m m*KGStokes.w (m-m) j:ℝ):ℂ)*cubicW m*cubicW j*cubicW (m-m-j))=
      cubicW 0^2*cubicW m := by
    simp [cubic_w_last,cubic_w_zero,scalarFourier_one]
    ring
  have hi : (∑ i∈Finset.Ico 1 m,∑ j∈Finset.range (m-i+1),
        scalarFourier ((KGStokes.w m i*KGStokes.w (m-i) j:ℝ):ℂ)*cubicW i*cubicW j*cubicW (m-i-j))=
      2*cubicPairRemainder m+cubicTripleRemainder m := by
    unfold cubicPairRemainder cubicTripleRemainder
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_Ico.mp hi
    rw [sum_range_two_endpoints _ (m-i) (by omega),cubic_w_zero,cubic_w_last,mul_one,Nat.sub_zero,Nat.sub_self]
    ring
  rw [h0,hm',hi]
  unfold cubicRemainder
  ring

/-- Remainder envelope in the exact Wiener norm used by the checked
barrier solver; no unverified coefficient bound is supplied here. -/
theorem cubic_remainder_envelope (m : ℕ) (hS : fourierL1 (cubicW 0)=1) :
    fourierL1 (cubicRemainder m)≤KGStokes.envelope (fun i=>fourierL1 (cubicW i)) m := by
  let v := fun i=>fourierL1 (cubicW i)
  have hpair : fourierL1 (cubicPairRemainder m)≤
      ∑ i∈Finset.Ico 1 m,KGStokes.w m i*v i*v (m-i) := by
    unfold cubicPairRemainder
    refine (fourierL1_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro i hi
    refine (fourierL1_mul_le _ _).trans ?_
    apply mul_le_mul_of_nonneg_right _ (fourierL1_nonneg _)
    refine (fourierL1_mul_le _ _).trans ?_
    apply mul_le_mul_of_nonneg_right _ (fourierL1_nonneg _)
    refine (fourierL1_scalar_mul_le _ _).trans_eq ?_
    rw [hS,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cubic_w_nonneg _ _)]
  have htri : fourierL1 (cubicTripleRemainder m)≤
      ∑ i∈Finset.Ico 1 m,KGStokes.w m i*v i*
        (∑ j∈Finset.Ico 1 (m-i),KGStokes.w (m-i) j*v j*v (m-i-j)) := by
    unfold cubicTripleRemainder
    refine (fourierL1_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro i hi
    refine (fourierL1_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    refine (fourierL1_mul_le _ _).trans ?_
    have h1 := fourierL1_mul_le (scalarFourier (↑(KGStokes.w m i*KGStokes.w (m-i) j):ℂ)*cubicW i) (cubicW j)
    have h2 := fourierL1_scalar_mul_le (↑(KGStokes.w m i*KGStokes.w (m-i) j):ℂ) (cubicW i)
    refine (mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_right h2 (fourierL1_nonneg _))) (fourierL1_nonneg _)).trans_eq ?_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (cubic_w_nonneg _ _) (cubic_w_nonneg _ _))]
    unfold v;ring
  unfold cubicRemainder KGStokes.envelope
  have he : (3:Fourier)=scalarFourier 3 := by
    change ((3:ℕ):Fourier)=scalarFourier ((3:ℕ):ℂ)
    rw [AddMonoidAlgebra.natCast_def];rfl
  rw [he]
  refine (fourierL1_add_le _ _).trans (add_le_add ((fourierL1_scalar_mul_le _ _).trans ?_) htri)
  rw [show ‖(3:ℂ)‖=3 by norm_num]
  exact mul_le_mul_of_nonneg_left hpair (by norm_num)

end KGActual
#print axioms KGActual.cubic_weighted_decomposition
#print axioms KGActual.cubic_remainder_envelope
