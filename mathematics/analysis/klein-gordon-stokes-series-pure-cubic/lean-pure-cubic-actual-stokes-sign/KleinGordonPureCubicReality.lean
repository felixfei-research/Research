import KleinGordonGGSZOriginalCoordinate

open Finset
open scoped BigOperators
namespace KGActual
set_option maxHeartbeats 1800000

noncomputable def pureCubicCoefficient (j : ℕ) : ℂ := if j=3 then 1/3 else 0

theorem pureCubicCoefficient_three : pureCubicCoefficient 3=1/3 := by simp [pureCubicCoefficient]

theorem pure_cubic_source (U : ℕ→Fourier) (m : ℕ) (hm : 2≤m) :
    borelSource pureCubicCoefficient U m=scalarFourier (1/3)*borelFold U 3 m := by
  classical
  unfold borelSource
  rw [Finset.sum_eq_single 3]
  · simp [pureCubicCoefficient_three,show Odd (3:ℕ) by decide]
  · intro j hj hj3
    split_ifs <;> simp [pureCubicCoefficient,hj3,scalarFourier]
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (by omega)))

/-- The sine coefficients of the original normalized pure-cubic Borel
recurrence are genuinely real: bilateral Fourier coordinates are purely
imaginary, and reality is preserved by every cubic convolution and
the actual noncentral and central recurrences. -/
def ImagFourier (p : Fourier) : Prop := ∀ n, (p n).re=0
def RealFourier (p : Fourier) : Prop := ∀ n, (p n).im=0

theorem imagFourier_zero : ImagFourier 0 := fun _=>rfl
theorem realFourier_zero : RealFourier 0 := fun _=>rfl
theorem imagFourier_add (p q : Fourier) (hp : ImagFourier p) (hq : ImagFourier q) : ImagFourier (p+q) := by
  intro n;change (p n+q n).re=0;rw [Complex.add_re,hp,hq,add_zero]
theorem imagFourier_sub (p q : Fourier) (hp : ImagFourier p) (hq : ImagFourier q) : ImagFourier (p-q) := by
  intro n;change (p n-q n).re=0;rw [Complex.sub_re,hp,hq,sub_zero]

theorem imagFourier_scalar (p : Fourier) (a : ℂ) (ha : a.im=0) (hp : ImagFourier p) :
    ImagFourier (scalarFourier a*p) := by
  intro n
  rw [scalarFourier_apply_mul,Complex.mul_re,ha,hp,zero_mul,mul_zero,sub_zero]

theorem realFourier_scalar (p : Fourier) (a : ℂ) (ha : a.im=0) (hp : RealFourier p) :
    RealFourier (scalarFourier a*p) := by
  intro n
  rw [scalarFourier_apply_mul,Complex.mul_im,ha,hp,zero_mul,mul_zero,add_zero]

theorem imagFourier_mul_imag (p q : Fourier) (hp : ImagFourier p) (hq : ImagFourier q) :
    RealFourier (p*q) := by
  intro n
  rw [AddMonoidAlgebra.mul_apply]
  change Complex.imLm (∑ i∈p.support,∑ j∈q.support,if i+j=n then p i*q j else 0)=0
  simp only [map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  change (if i+j=n then p i*q j else 0).im=0
  split_ifs
  · rw [Complex.mul_im,hp,hq,zero_mul,mul_zero,add_zero]
  · rfl

theorem imagFourier_mul_real (p q : Fourier) (hp : ImagFourier p) (hq : RealFourier q) :
    ImagFourier (p*q) := by
  intro n
  rw [AddMonoidAlgebra.mul_apply]
  change Complex.reLm (∑ i∈p.support,∑ j∈q.support,if i+j=n then p i*q j else 0)=0
  simp only [map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  change (if i+j=n then p i*q j else 0).re=0
  split_ifs
  · rw [Complex.mul_re,hp,hq,zero_mul,mul_zero,sub_zero]
  · rfl

theorem imagFourier_sum {ι : Type*} (s : Finset ι) (f : ι→Fourier)
    (h : ∀ i∈s,ImagFourier (f i)) : ImagFourier (∑ i∈s,f i) := by
  intro n
  rw [Finsupp.finset_sum_apply]
  change Complex.reLm (∑ i∈s,(f i) n)=0
  rw [map_sum]
  exact Finset.sum_eq_zero (fun i hi=>h i hi n)

theorem realFourier_sum {ι : Type*} (s : Finset ι) (f : ι→Fourier)
    (h : ∀ i∈s,RealFourier (f i)) : RealFourier (∑ i∈s,f i) := by
  intro n
  rw [Finsupp.finset_sum_apply]
  change Complex.imLm (∑ i∈s,(f i) n)=0
  rw [map_sum]
  exact Finset.sum_eq_zero (fun i hi=>h i hi n)

theorem beta_scalar_real (m i : ℕ) :
    (((i.factorial:ℂ)*((m-1-i).factorial:ℂ))/(m.factorial:ℂ)).im=0 := by
  have he : (((i.factorial:ℂ)*((m-1-i).factorial:ℂ))/(m.factorial:ℂ))=
    (((i.factorial:ℝ)*((m-1-i).factorial:ℝ))/(m.factorial:ℝ):ℝ) := by push_cast;rfl
  rw [he,Complex.ofReal_im]

theorem pure_cubic_source_imag (U : ℕ→Fourier) (hU : ∀ k,ImagFourier (U k)) (m : ℕ) :
    ImagFourier (borelSource pureCubicCoefficient U m) := by
  by_cases hm : 2≤m
  · rw [pure_cubic_source U m hm]
    apply imagFourier_scalar _ _ (by norm_num [Complex.div_im])
    change ImagFourier (borelConvolution U (borelConvolution U U) m)
    unfold borelConvolution
    apply imagFourier_sum
    intro i hi
    apply imagFourier_mul_real
    · exact imagFourier_scalar _ _ (beta_scalar_real _ _) (hU i)
    · apply realFourier_sum
      intro j hj
      exact imagFourier_mul_imag _ _ (imagFourier_scalar _ _ (beta_scalar_real _ _) (hU j)) (hU _)
  · have h := borelSource_initial_zero pureCubicCoefficient U m (by omega)
    rw [h]
    exact imagFourier_zero

theorem imagFourier_central (a : ℂ) (ha : a.re=0) : ImagFourier (central a) := by
  intro n
  by_cases h1 : n=1
  · rw [h1,central_apply_one,ha]
  by_cases h2 : n= -1
  · rw [h2,central_apply_neg_one,Complex.neg_re,ha,neg_zero]
  · rw [central_apply_other _ _ h1 h2,Complex.zero_re]

theorem imagFourier_noncentral (p : Fourier) (hp : ImagFourier p) : ImagFourier (noncentral p) := by
  intro n
  rw [noncentral_apply]
  split_ifs
  · simp
  · have he : (1/((n:ℂ)^2-1))=(((1:ℝ)/((n:ℝ)^2-1)):ℝ) := by push_cast;rfl
    rw [he,Complex.mul_re,Complex.ofReal_im,hp,zero_mul,mul_zero,sub_zero]

theorem pure_cubic_constructed_imag (m : ℕ) :
    ImagFourier (constructedBorel pureCubicCoefficient m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m<2
    · interval_cases m
      · rw [constructedBorel_zero]
        apply imagFourier_central
        unfold leadAmplitude
        simp [Complex.mul_re]
      · rw [constructedBorel_one];exact imagFourier_zero
    · rw [constructedBorel_step pureCubicCoefficient m (by omega)]
      let U := lowerPrefix pureCubicCoefficient m
      have hU (k : ℕ) : ImagFourier (U k) := by
        unfold U lowerPrefix
        split_ifs with h
        · exact ih k h
        · exact imagFourier_zero
      have hH : ImagFourier (highStep pureCubicCoefficient U m) :=
        imagFourier_noncentral _ (imagFourier_sub _ _ (hU _) (pure_cubic_source_imag U hU m))
      have hExt (k : ℕ) : ImagFourier (highExtension pureCubicCoefficient U m k) := by
        unfold highExtension
        split_ifs with h
        · exact hH
        · exact hU _
      apply imagFourier_add _ _ hH
      apply imagFourier_central
      unfold centralStep
      have hdiv : (1-6/(((m:ℂ)+1)*((m:ℂ)+2)))=
        ((1-6/(((m:ℝ)+1)*((m:ℝ)+2))):ℝ) := by push_cast;rfl
      rw [hdiv,div_eq_mul_inv,←Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_im,
        pure_cubic_source_imag _ hExt _ _,zero_mul,mul_zero,sub_zero]

end KGActual
#print axioms KGActual.pure_cubic_source
#print axioms KGActual.pure_cubic_constructed_imag
