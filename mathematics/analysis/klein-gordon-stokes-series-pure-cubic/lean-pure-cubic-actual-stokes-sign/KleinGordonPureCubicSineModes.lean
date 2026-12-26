import KleinGordonPureCubicRemainder

open Finset
open scoped BigOperators
namespace KGActual
set_option maxHeartbeats 2200000

noncomputable def sineCoordinate (v : Fourier) (n : ℤ) : ℝ := ((2*Complex.I)*v n).re

theorem sineCoordinate_real (v : Fourier) (hv : ImagFourier v) (n : ℤ) :
    ((sineCoordinate v n:ℝ):ℂ)=(2*Complex.I)*v n := by
  apply Complex.ext <;> simp [sineCoordinate,Complex.mul_im] <;> exact hv n

theorem sineCoordinate_norm (v : Fourier) (hv : ImagFourier v) (n : ℤ) :
    |sineCoordinate v n|=2*‖v n‖ := by
  have he := congrArg norm (sineCoordinate_real v hv n)
  simpa [Complex.norm_real,Real.norm_eq_abs,norm_mul] using he

theorem sineCoordinate_abs_le (v : Fourier) (hv : reflection v= -v) (n : ℤ) (hn : n≠0) :
    |sineCoordinate v n|≤fourierL1 v := by
  have hs := congrArg (fun p : Fourier=>p n) hv
  change reflection v n = -v n at hs
  rw [reflection_apply] at hs
  have hnn : -n≠n := by omega
  have hpair : (∑ j∈({n,-n}:Finset ℤ),‖v j‖)≤fourierL1 v := by
    let S := v.support ∪ ({n,-n}:Finset ℤ)
    rw [fourierL1_enlarge v S Finset.subset_union_left]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right (fun _ _ _=>norm_nonneg _)
  rw [Finset.sum_insert (by simp [Ne.symm hnn]),Finset.sum_singleton,hs,norm_neg] at hpair
  calc
    _ ≤ ‖(2*Complex.I)*v n‖ := Complex.abs_re_le_norm _
    _ = 2*‖v n‖ := by simp [norm_mul]
    _ ≤ _ := by linarith

theorem cubicSine_apply_pos (n : ℤ) (hn : n≠0) : cubicSine n n=(2*Complex.I)⁻¹ := by
  unfold cubicSine
  simp [show -n≠n by omega]

theorem cubicSine_apply_neg (n : ℤ) (hn : n≠0) : cubicSine n (-n)= -(2*Complex.I)⁻¹ := by
  unfold cubicSine
  simp [show n≠ -n by omega]

theorem cubicSine_apply_other (n m : ℤ) (h1 : m≠n) (h2 : m≠ -n) : cubicSine n m=0 := by
  unfold cubicSine
  simp [Ne.symm h1,Ne.symm h2]

theorem cubicSine_norm (n : ℤ) (hn : n≠0) : fourierL1 (cubicSine n)=1 := by
  have hsub : (cubicSine n).support⊆({n,-n}:Finset ℤ) := by
    intro m hm
    by_contra! hc
    rw [Finset.mem_insert,Finset.mem_singleton,not_or] at hc
    exact (Finsupp.mem_support_iff.mp hm) (cubicSine_apply_other n m hc.1 hc.2)
  rw [fourierL1_enlarge _ _ hsub,Finset.sum_insert (by simp [show n≠ -n by omega]),Finset.sum_singleton,
    cubicSine_apply_pos n hn,cubicSine_apply_neg n hn,norm_neg,norm_inv,norm_mul,Complex.norm_I]
  norm_num

theorem cubicW0_norm : fourierL1 (cubicW 0)=1 := by rw [cubicW_zero,cubicSine_norm 1 (by norm_num)]

noncomputable def cubicHigh (v : Fourier) : Fourier :=
  diagonal (fun n=>if 5≤n.natAbs then 1 else 0) v

theorem cubicHigh_apply (v : Fourier) (n : ℤ) :
    cubicHigh v n=(if 5≤n.natAbs then 1 else 0)*v n := diagonal_apply _ _ _

theorem cubicHigh_norm_le (v : Fourier) : fourierL1 (cubicHigh v)≤fourierL1 v := by
  have h := fourierL1_diagonal_le (fun n=>if 5≤n.natAbs then 1 else 0) v 1 zero_le_one
    (fun n=>by dsimp only;split_ifs <;> norm_num)
  simpa only [one_mul] using h

theorem cubicHigh_reflection (v : Fourier) (hv : reflection v= -v) : reflection (cubicHigh v)= -cubicHigh v := by
  apply diagonal_odd _ _ _ hv
  intro n
  simp

theorem cubic_sine_decompose (v : Fourier) (hv : ImagFourier v) (hr : reflection v= -v) (ho : ModeParity v 1) :
    v=scalarFourier (sineCoordinate v 1:ℂ)*cubicSine 1+
      scalarFourier (sineCoordinate v 3:ℂ)*cubicSine 3+cubicHigh v := by
  have hneg (n : ℤ) : v (-n)= -v n := by
    have h := congrArg (fun p : Fourier=>p n) hr
    change reflection v n= -v n at h
    rwa [reflection_apply] at h
  have hp (n : ℤ) (hn : n≠0) :
      (scalarFourier (sineCoordinate v n:ℂ)*cubicSine n) n=v n := by
    rw [scalarFourier_apply_mul,cubicSine_apply_pos _ hn,sineCoordinate_real v hv]
    field_simp [Complex.I_ne_zero] <;> ring
  have hm (n : ℤ) (hn : n≠0) :
      (scalarFourier (sineCoordinate v n:ℂ)*cubicSine n) (-n)=v (-n) := by
    rw [scalarFourier_apply_mul,cubicSine_apply_neg _ hn,sineCoordinate_real v hv,hneg]
    field_simp [Complex.I_ne_zero] <;> ring
  ext n
  change v n=(scalarFourier (sineCoordinate v 1:ℂ)*cubicSine 1) n+
    (scalarFourier (sineCoordinate v 3:ℂ)*cubicSine 3) n+cubicHigh v n
  by_cases h5 : 5≤n.natAbs
  · have h1 : n≠1 := by intro h;rw [h] at h5;norm_num at h5
    have h2 : n≠ -1 := by intro h;rw [h] at h5;norm_num at h5
    have h3 : n≠3 := by intro h;rw [h] at h5;norm_num at h5
    have h4 : n≠ -3 := by intro h;rw [h] at h5;norm_num at h5
    rw [scalarFourier_apply_mul,scalarFourier_apply_mul,cubicSine_apply_other _ _ h1 h2,cubicSine_apply_other _ _ h3 h4,
      cubicHigh_apply,if_pos h5,mul_zero,mul_zero,zero_add,zero_add,one_mul]
  · obtain ⟨hn1,hn2⟩ : -4≤n ∧ n≤4 := by omega
    interval_cases n <;> first
      | rw [hp _ (by norm_num),scalarFourier_apply_mul,cubicSine_apply_other _ _ (by norm_num) (by norm_num),cubicHigh_apply]; norm_num
      | rw [hm _ (by norm_num),scalarFourier_apply_mul,cubicSine_apply_other _ _ (by norm_num) (by norm_num),cubicHigh_apply]; norm_num
      | rw [scalarFourier_apply_mul,hp _ (by norm_num),cubicSine_apply_other _ _ (by norm_num) (by norm_num),cubicHigh_apply]; norm_num
      | rw [scalarFourier_apply_mul,hm _ (by norm_num),cubicSine_apply_other _ _ (by norm_num) (by norm_num),cubicHigh_apply]; norm_num
      | rw [ho _ (by decide),scalarFourier_apply_mul,scalarFourier_apply_mul,cubicSine_apply_other _ _ (by norm_num) (by norm_num),cubicSine_apply_other _ _ (by norm_num) (by norm_num),cubicHigh_apply];norm_num

noncomputable def cubicX (m : ℕ) : ℝ := sineCoordinate (cubicW m) 3
noncomputable def cubicC (m : ℕ) : ℝ := sineCoordinate (cubicW m) 1
noncomputable def cubicG (m : ℕ) : ℝ := fourierL1 (cubicHigh (cubicW m))
noncomputable def cubicR (m : ℕ) : ℝ := fourierL1 (cubicRemainder m)

theorem cubicW_norm_bound (m : ℕ) :
    fourierL1 (cubicW m)≤KGStokes.vol cubicX cubicC cubicG m := by
  have h := cubic_sine_decompose (cubicW m) (cubicW_imag m) (cubicW_reflection m) (cubicW_odd_modes m)
  conv_lhs => rw [h]
  refine ((fourierL1_add_le _ _).trans (add_le_add_right (fourierL1_add_le _ _) _)).trans ?_
  have h1 := fourierL1_scalar_mul_le (sineCoordinate (cubicW m) 1:ℂ) (cubicSine 1)
  have h3 := fourierL1_scalar_mul_le (sineCoordinate (cubicW m) 3:ℂ) (cubicSine 3)
  rw [cubicSine_norm 1 (by norm_num),mul_one,Complex.norm_real,Real.norm_eq_abs] at h1
  rw [cubicSine_norm 3 (by norm_num),mul_one,Complex.norm_real,Real.norm_eq_abs] at h3
  unfold KGStokes.vol cubicX cubicC cubicG
  linarith

end KGActual
#print axioms KGActual.cubicW0_norm
#print axioms KGActual.cubicW_norm_bound
