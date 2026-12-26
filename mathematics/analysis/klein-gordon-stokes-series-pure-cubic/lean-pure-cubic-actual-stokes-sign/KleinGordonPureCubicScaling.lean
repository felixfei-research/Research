import KleinGordonPureCubicTripleConvolution

open Finset
open scoped BigOperators
namespace KGActual
set_option maxHeartbeats 2500000

noncomputable def cubicW (k : ℕ) : Fourier :=
  scalarFourier ((8:ℂ)^k/(firstOddResonance:ℂ))*constructedBorel pureCubicCoefficient (2*k)

noncomputable def cubicSine (n : ℤ) : Fourier :=
  AddMonoidAlgebra.single n ((2*Complex.I)⁻¹) +
  AddMonoidAlgebra.single (-n) (-(2*Complex.I)⁻¹)

noncomputable def cubicWeight (m i j : ℕ) : ℂ :=
  ((2*i).factorial:ℂ)*((2*j).factorial:ℂ)*((2*(m-i-j)).factorial:ℂ)/((2*m).factorial:ℂ)

noncomputable def cubicWeighted (m : ℕ) : Fourier :=
  ∑ i∈Finset.range (m+1),∑ j∈Finset.range (m-i+1),
    scalarFourier (cubicWeight m i j)*cubicW i*cubicW j*cubicW (m-i-j)

theorem cubic_mu_pos : 0<firstOddResonance := by linarith [firstOddResonance_range.1]
theorem cubic_mu_ne : (firstOddResonance:ℂ)≠0 := by exact_mod_cast cubic_mu_pos.ne'
theorem cubic_mu_sq : (firstOddResonance:ℂ)^2=8 := by exact_mod_cast firstOddResonance_sq

theorem cubic_mu_eq : firstOddResonance=2*Real.sqrt 2 := by
  nlinarith [firstOddResonance_sq,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2,cubic_mu_pos]

theorem cubicW_zero : cubicW 0=cubicSine 1 := by
  unfold cubicW cubicSine
  rw [constructedBorel_zero,pow_zero]
  have h : (1/(firstOddResonance:ℂ))*leadAmplitude=(2*Complex.I)⁻¹ := by
    unfold leadAmplitude
    rw [cubic_mu_eq]
    push_cast
    have hs : (Real.sqrt 2:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).ne'
    field_simp [hs,Complex.I_ne_zero] <;> rw [Complex.I_sq] <;> norm_num
  ext n
  rw [scalarFourier_apply_mul]
  by_cases h1 : n=1
  · subst n;change (1/(firstOddResonance:ℂ))*central leadAmplitude 1=_
    rw [central_apply_one,h]
    simp
  by_cases h2 : n= -1
  · subst n;change (1/(firstOddResonance:ℂ))*central leadAmplitude (-1)=_
    rw [central_apply_neg_one,mul_neg,h]
    simp
  · change (1/(firstOddResonance:ℂ))*central leadAmplitude n=_
    rw [central_apply_other _ _ h1 h2,mul_zero]
    simp [Ne.symm h1,Ne.symm h2]

theorem cubicW_imag (m : ℕ) : ImagFourier (cubicW m) := by
  unfold cubicW
  apply imagFourier_scalar _ _ _ (pure_cubic_constructed_imag _)
  have he : (8:ℂ)^m/(firstOddResonance:ℂ)=(((8:ℝ)^m/firstOddResonance):ℝ) := by push_cast;rfl
  rw [he,Complex.ofReal_im]

theorem cubicW_odd_modes (m : ℕ) : ModeParity (cubicW m) 1 :=
  modeParity_scalar_mul _ _ _ (constructedBorel_mode_odd _ _)

theorem cubicW_reflection (m : ℕ) : reflection (cubicW m)= -cubicW m := by
  unfold cubicW
  rw [map_mul,reflection_scalar,constructedBorel_odd,mul_neg]

theorem cubicW_inverse (k : ℕ) :
    constructedBorel pureCubicCoefficient (2*k)=
      scalarFourier ((firstOddResonance:ℂ)/(8:ℂ)^k)*cubicW k := by
  unfold cubicW
  rw [←mul_assoc,scalarFourier_mul]
  have he : ((firstOddResonance:ℂ)/(8:ℂ)^k)*((8:ℂ)^k/(firstOddResonance:ℂ))=1 := by
    field_simp [cubic_mu_ne,pow_ne_zero _ (by norm_num : (8:ℂ)≠0)] <;> exact div_self cubic_mu_ne
  rw [he,scalarFourier_one,one_mul]

/-- Exact scaling of the actual cubic Borel source, including every
triangular pair of nonnegative Taylor indices. -/
theorem cubic_scaled_source (m : ℕ) :
    scalarFourier ((8:ℂ)^m/(firstOddResonance:ℂ))*
      borelSource pureCubicCoefficient (constructedBorel pureCubicCoefficient) (2*m+2)=
      scalarFourier ((8:ℂ)/(3*((2*m+2:ℕ):ℂ)*((2*m+1:ℕ):ℂ)))*cubicWeighted m := by
  rw [pure_cubic_source _ _ (by omega),even_triple_borel_coefficient _ (constructedBorel_taylor_even _) ]
  unfold cubicWeighted
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have him : i≤m := by have := Finset.mem_range.mp hi;omega
  have hjm : j≤m-i := by have := Finset.mem_range.mp hj;omega
  have hs : i+j+(m-i-j)=m := by omega
  rw [cubicW_inverse i,cubicW_inverse j,cubicW_inverse (m-i-j)]
  let a : ℂ := firstOddResonance
  let b : ℂ := 8
  have hb : b≠0 := by unfold b;norm_num
  have ha : a≠0 := cubic_mu_ne
  have he : a^2=8 := cubic_mu_sq
  let f : ℂ := ((2*i).factorial:ℂ)*((2*j).factorial:ℂ)*((2*(m-i-j)).factorial:ℂ)
  let D : ℂ := ((2*m+2).factorial:ℂ)
  have hfact : D=((2*m+2:ℕ):ℂ)*((2*m+1:ℕ):ℂ)*((2*m).factorial:ℂ) := by
    unfold D
    rw [show 2*m+2=(2*m+1)+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
    push_cast;ring
  have hscalar : (b^m/a)*(1/3)*(f/D)*(a/b^i)*(a/b^j)*(a/b^(m-i-j)) =
      (8/(3*((2*m+2:ℕ):ℂ)*((2*m+1:ℕ):ℂ)))*cubicWeight m i j := by
    unfold cubicWeight
    change (b^m/a)*(1/3)*(f/D)*(a/b^i)*(a/b^j)*(a/b^(m-i-j))=
      (8/(3*((2*m+2:ℕ):ℂ)*((2*m+1:ℕ):ℂ)))*(f/((2*m).factorial:ℂ))
    rw [div_mul_div_comm]
    rw [hfact]
    have hpow : b^i*b^j*b^(m-i-j)=b^m := by rw [←pow_add,←pow_add,hs]
    have h0 : ((2*m).factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero _
    have h1 : ((2*m+1:ℕ):ℂ)≠0 := by exact_mod_cast (show 2*m+1≠0 by omega)
    have h2 : ((2*m+2:ℕ):ℂ)≠0 := by exact_mod_cast (show 2*m+2≠0 by omega)
    field_simp [ha,hb,h0,h1,h2] 
    rw [he]
    calc
      _ = f*(b^i*b^j*b^(m-i-j))*8 := by rw [hpow];ring
      _ = _ := by ring
  calc
    _ = scalarFourier ((b^m/a)*(1/3)*(f/D)*(a/b^i)*(a/b^j)*(a/b^(m-i-j)))*
      cubicW i*cubicW j*cubicW (m-i-j) := by
      simp only [←scalarFourier_mul]
      unfold a b f D
      ring
    _ = _ := by rw [hscalar,←scalarFourier_mul];ring

/-- Actual normalized all-mode pure cubic equation at every even
coefficient, in the scale of the manuscript. -/
theorem cubicW_mode_recurrence (m : ℕ) (n : ℤ) :
    cubicW m n-(((n:ℂ)^2-1)/8)*cubicW (m+1) n=
      (8/(3*((2*m+2:ℕ):ℂ)*((2*m+1:ℕ):ℂ)))*cubicWeighted m n := by
  have he := (actual_normalized_borel_exists pureCubicCoefficient pureCubicCoefficient_three).2.2.2
    (2*m+2) (by omega : 2≤2*m+2) n
  rw [show 2*m+2-2=2*m by omega] at he
  have hS := congrArg (fun p : Fourier=>p n) (cubic_scaled_source m)
  change (scalarFourier _*borelSource _ _ _) n=(scalarFourier _*cubicWeighted _) n at hS
  rw [scalarFourier_apply_mul,scalarFourier_apply_mul,←he] at hS
  unfold cubicW
  simp only [scalarFourier_apply_mul,pow_succ,show 2*(m+1)=2*m+2 by omega]
  linear_combination hS

end KGActual
#print axioms KGActual.cubicW_zero
#print axioms KGActual.cubic_scaled_source
#print axioms KGActual.cubicW_mode_recurrence
