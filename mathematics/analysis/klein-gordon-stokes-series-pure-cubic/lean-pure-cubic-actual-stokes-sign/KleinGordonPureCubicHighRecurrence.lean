import KleinGordonPureCubicSignedRecurrences

open Finset
open scoped BigOperators
namespace KGActual
set_option maxHeartbeats 2100000

noncomputable def cubicDInv (n : ℤ) : ℂ :=
  if 5≤n.natAbs then 8/((n:ℂ)^2-1) else 0

theorem cubicDInv_norm (n : ℤ) : ‖cubicDInv n‖≤1/3 := by
  unfold cubicDInv
  split_ifs with hn
  · have hn' : n≤ -5 ∨ 5≤n := by omega
    have hLam : 24≤(n:ℝ)^2-1 := by
      rcases hn' with h|h
      · have h' : (n:ℝ)≤ -5 := by exact_mod_cast h
        nlinarith
      · have h' : (5:ℝ)≤n := by exact_mod_cast h
        nlinarith
    have he : (8/((n:ℂ)^2-1))=(((8:ℝ)/((n:ℝ)^2-1)):ℝ) := by push_cast;rfl
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ (by linarith [hLam])).2
    linarith
  · norm_num

theorem cubic_high_exact (m : ℕ) :
    cubicHigh (cubicW (m+1))=
      diagonal cubicDInv (cubicHigh (cubicW m-
        scalarFourier (8/(3*((2*m+2:ℕ):ℂ)*((2*m+1:ℕ):ℂ)))*cubicWeighted m)) := by
  ext n
  rw [diagonal_apply,cubicHigh_apply,cubicHigh_apply]
  unfold cubicDInv
  by_cases hn : 5≤n.natAbs
  · have h : n≠1 := by intro hh;rw [hh] at hn;norm_num at hn
    have h' : n≠ -1 := by intro hh;rw [hh] at hn;norm_num at hn
    have hd : ((n:ℂ)^2-1)≠0 := by
      have he : ((n:ℂ)^2-1)=((n:ℂ)-1)*((n:ℂ)+1) := by ring
      rw [he]
      apply mul_ne_zero
      · intro hh;apply h;exact_mod_cast (sub_eq_zero.mp hh)
      · intro hh;apply h';have he := eq_neg_of_add_eq_zero_left hh;exact_mod_cast he
    simp only [if_pos hn,one_mul]
    change cubicW (m+1) n=8/((n:ℂ)^2-1)*(cubicW m n-
      (scalarFourier (8/(3*((2*m+2:ℕ):ℂ)*((2*m+1:ℕ):ℂ)))*cubicWeighted m) n)
    rw [scalarFourier_apply_mul]
    have he := cubicW_mode_recurrence m n
    have hy : cubicW m n-8/(3*((2*m+2:ℕ):ℂ)*((2*m+1:ℕ):ℂ))*cubicWeighted m n=
      (((n:ℂ)^2-1)/8)*cubicW (m+1) n := by linear_combination he
    rw [hy]
    field_simp [hd] <;> ring
  · simp [hn]

/-- Exact high-mode norm estimate with spectral denominator at most 1/3;
the leading fundamental cannot create a high mode directly and only the
third mode creates the ±5 contribution with coefficient 1/4. -/
theorem cubic_high_bound (m : ℕ) (hm : 1≤m) :
    cubicG (m+1)≤(1/3+8/(3*KGStokes.D ((m:ℝ)+1)))*cubicG m+
      2/(3*KGStokes.D ((m:ℝ)+1))*|cubicX m|+
      8/(9*KGStokes.D ((m:ℝ)+1))*cubicR m := by
  let D := KGStokes.D ((m:ℝ)+1)
  have hD : 0<D := by
    unfold D KGStokes.D
    have hh : (0:ℝ)≤m := by positivity
    exact mul_pos (by positivity) (by linarith)
  let a := 8/(3*D)
  have ha : 0≤a := by unfold a;positivity
  have hae : (a:ℂ)=8/(3*((2*m+2:ℕ):ℂ)*((2*m+1:ℕ):ℂ)) := by
    unfold a D KGStokes.D
    push_cast
    ring
  unfold cubicG
  rw [cubic_high_exact m,←hae,cubicHigh_sub,cubicHigh_scalar]
  refine (fourierL1_diagonal_le _ _ (1/3) (by norm_num) cubicDInv_norm).trans ?_
  have h1 := fourierL1_add_le (cubicHigh (3*cubicW 0^2*cubicW m)) (cubicHigh (cubicRemainder m))
  have he : (3:Fourier)=scalarFourier 3 := by
    change ((3:ℕ):Fourier)=scalarFourier ((3:ℕ):ℂ)
    rw [AddMonoidAlgebra.natCast_def];rfl
  rw [cubic_weighted_decomposition m hm,cubicHigh_add,he,mul_assoc,cubicHigh_scalar] at ⊢
  have hh := (fourierL1_scalar_mul_le (3:ℂ) (cubicHigh (cubicW 0^2*cubicW m))).trans
    (mul_le_mul_of_nonneg_left (cubicHigh_sine_linear_bound m) (norm_nonneg _))
  have hj := cubicHigh_norm_le (cubicRemainder m)
  rw [show ‖(3:ℂ)‖=3 by norm_num] at hh
  have hsum : fourierL1 (scalarFourier 3*cubicHigh (cubicW 0^2*cubicW m)+cubicHigh (cubicRemainder m))≤
      3*(cubicG m+|cubicX m|/4)+cubicR m :=
    (fourierL1_add_le _ _).trans (add_le_add hh hj)
  have hsub := fourierL1_add_le (cubicHigh (cubicW m)) (-(scalarFourier (a:ℂ)*
    (scalarFourier 3*cubicHigh (cubicW 0^2*cubicW m)+cubicHigh (cubicRemainder m))))
  have hneg (p : Fourier) : fourierL1 (-p)=fourierL1 p := by unfold fourierL1; rw [Finsupp.support_neg];simp
  rw [hneg] at hsub
  have hmul := (fourierL1_scalar_mul_le (a:ℂ) _).trans (mul_le_mul_of_nonneg_left hsum (norm_nonneg _))
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha] at hmul
  have hh' : fourierL1 (cubicHigh (cubicW m)-scalarFourier (a:ℂ)*
    (scalarFourier 3*cubicHigh (cubicW 0^2*cubicW m)+cubicHigh (cubicRemainder m)))≤
      cubicG m+a*(3*(cubicG m+|cubicX m|/4)+cubicR m) :=
    by simpa only [sub_eq_add_neg,cubicG] using hsub.trans (add_le_add_left hmul _)
  refine (mul_le_mul_of_nonneg_left hh' (by norm_num : (0:ℝ)≤1/3)).trans_eq ?_
  unfold a D cubicG
  ring

end KGActual
#print axioms KGActual.cubic_high_exact
#print axioms KGActual.cubic_high_bound
