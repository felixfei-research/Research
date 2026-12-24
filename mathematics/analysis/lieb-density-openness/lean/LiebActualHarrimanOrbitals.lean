import LiebActualHarrimanCumulative
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Literal centered Harriman orbitals and their exact orthonormality.
The head coordinate is the first real Cartesian variable and the
remaining variables form an arbitrary σ-finite measure space. -/
open Set Filter MeasureTheory Complex
open scoped Topology BigOperators ComplexConjugate
namespace LiebFiniteSpinSewing
noncomputable section

def harrimanPhase (a : ℝ→ℝ) (m b t : ℝ) : ℂ :=
  Complex.exp (((2*Real.pi*b*harrimanCDF a m t : ℝ):ℂ)*Complex.I)

def harrimanOrbital {Y : Type*} (a : ℝ→ℝ) (m : ℝ) (N : ℕ)
    (f : ℝ×Y→ℝ) (k : Fin N) (x : ℝ×Y) : ℂ :=
  ((f x/Real.sqrt m : ℝ):ℂ)*harrimanPhase a m ((k:ℕ)-(N-1:ℝ)/2) x.1

theorem actual_harriman_orbital_norm
    {Y : Type*} (a : ℝ→ℝ) (m : ℝ) (hm : 0<m) (N : ℕ)
    (f : ℝ×Y→ℝ) (k : Fin N) (x : ℝ×Y) :
    ‖harrimanOrbital a m N f k x‖^2=(f x)^2/m := by
  unfold harrimanOrbital harrimanPhase
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow,Real.sq_sqrt hm.le]

theorem actual_harriman_centered_pair
    {Y : Type*} (a : ℝ→ℝ) (m : ℝ) (hm : 0<m) (N : ℕ)
    (f : ℝ×Y→ℝ) (k l : Fin N) (x : ℝ×Y) :
    conj (harrimanOrbital a m N f k x)*harrimanOrbital a m N f l x =
      (((f x)^2/m : ℝ):ℂ)*harrimanPhase a m ((l:ℕ)-(k:ℕ):ℝ) x.1 := by
  unfold harrimanOrbital harrimanPhase
  simp only [map_mul,Complex.conj_ofReal,←Complex.exp_conj,Complex.conj_I]
  have hphase :
      (((2*Real.pi*((k:ℕ)-(N-1:ℝ)/2)*harrimanCDF a m x.1 : ℝ):ℂ)*(-Complex.I))+
      (((2*Real.pi*((l:ℕ)-(N-1:ℝ)/2)*harrimanCDF a m x.1 : ℝ):ℂ)*Complex.I) =
      (((2*Real.pi*((l:ℕ)-(k:ℕ):ℝ)*harrimanCDF a m x.1 : ℝ):ℂ)*Complex.I) := by
    push_cast
    ring
  have hamp : (((f x/Real.sqrt m : ℝ):ℂ))^2=(((f x)^2/m : ℝ):ℂ) := by
    rw [←Complex.ofReal_pow,div_pow,Real.sq_sqrt hm.le]
  calc
    _ = (((f x/Real.sqrt m : ℝ):ℂ))^2*
      (Complex.exp ((((2*Real.pi*((k:ℕ)-(N-1:ℝ)/2)*harrimanCDF a m x.1 : ℝ):ℂ)*(-Complex.I)))*
      Complex.exp ((((2*Real.pi*((l:ℕ)-(N-1:ℝ)/2)*harrimanCDF a m x.1 : ℝ):ℂ)*Complex.I))) := by ring
    _ = _ := by rw [hamp,←Complex.exp_add,hphase]

theorem actual_harriman_complex_moment
    (a : ℝ→ℝ) (m : ℝ) (hm : 0<m) (ha : Continuous a)
    (hI : Integrable (fun t=>(a t)^2)) (hMass : (∫ t,(a t)^2)=m)
    (j : ℤ) :
    (∫ t,(((a t)^2/m : ℝ):ℂ)*harrimanPhase a m (j:ℝ) t)=(if j=0 then 1 else 0) := by
  have hC : Continuous (harrimanCDF a m) := continuous_iff_continuousAt.mpr fun t=>
    (actual_harriman_CDF_derivative a m ha hI t).continuousAt
  let g (t : ℝ) := (((a t)^2/m : ℝ):ℂ)*harrimanPhase a m (j:ℝ) t
  have hP : Continuous (harrimanPhase a m (j:ℝ)) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul hC)).mul continuous_const)
  have hg : Integrable g := by
    apply (hI.div_const m).mono' ((Complex.continuous_ofReal.comp ((ha.pow 2).div_const m)).mul hP).aestronglyMeasurable
    filter_upwards [] with t
    dsimp [g,harrimanPhase]
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (sq_nonneg _) hm.le)]
  by_cases hj : j=0
  · subst j
    simp only [if_pos rfl,harrimanPhase,Int.cast_zero,mul_zero,zero_mul,Complex.ofReal_zero,Complex.exp_zero,mul_one]
    rw [integral_complex_ofReal,integral_div,hMass,div_self hm.ne',Complex.ofReal_one]
    simp
  · rw [if_neg hj]
    have hMom := actual_harriman_CDF_integer_moments a m hm ha hI hMass j hj
    apply Complex.ext
    · change RCLike.re (∫ t,g t) = 0
      rw [←integral_re hg]
      change (∫ t,(g t).re)=0
      have he : (fun t=> (g t).re)=fun t=> (Real.cos ((j:ℝ)*(2*Real.pi)*harrimanCDF a m t)*(a t)^2)/m := by
        funext t
        unfold g harrimanPhase
        rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.exp_ofReal_mul_I_re]
        rw [show 2*Real.pi*(j:ℝ)*harrimanCDF a m t=(j:ℝ)*(2*Real.pi)*harrimanCDF a m t by ring]
        ring
      rw [he,integral_div,hMom.1,zero_div]
    · change RCLike.im (∫ t,g t) = 0
      rw [←integral_im hg]
      change (∫ t,(g t).im)=0
      have he : (fun t=> (g t).im)=fun t=> (Real.sin ((j:ℝ)*(2*Real.pi)*harrimanCDF a m t)*(a t)^2)/m := by
        funext t
        unfold g harrimanPhase
        rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Complex.exp_ofReal_mul_I_im]
        rw [show 2*Real.pi*(j:ℝ)*harrimanCDF a m t=(j:ℝ)*(2*Real.pi)*harrimanCDF a m t by ring]
        ring
      rw [he,integral_div,hMom.2,zero_div]

theorem actual_harriman_orthonormality
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
    (a : ℝ→ℝ) (m : ℝ) (hm : 0<m) (ha : Continuous a)
    (hI : Integrable (fun t=>(a t)^2)) (hMass : (∫ t,(a t)^2)=m)
    (N : ℕ) (f : ℝ×Y→ℝ) (hFm : Measurable f)
    (hf : Integrable (fun x=>(f x)^2) (volume.prod ν))
    (hMarg : ∀ᵐ t ∂volume,(∫ y,(f (t,y))^2 ∂ν)=(a t)^2)
    (k l : Fin N) :
    Integrable (fun x=>conj (harrimanOrbital a m N f k x)*harrimanOrbital a m N f l x) (volume.prod ν) ∧
    (∫ x,conj (harrimanOrbital a m N f k x)*harrimanOrbital a m N f l x ∂(volume.prod ν))=(if k=l then 1 else 0) := by
  let j : ℤ := (l:ℕ)-(k:ℕ)
  let F (x : ℝ×Y) := (((f x)^2/m : ℝ):ℂ)*harrimanPhase a m (j:ℝ) x.1
  have hC : Continuous (harrimanCDF a m) := continuous_iff_continuousAt.mpr fun t=>
    (actual_harriman_CDF_derivative a m ha hI t).continuousAt
  have hFm' : Measurable F := by
    unfold F harrimanPhase
    exact (Complex.continuous_ofReal.measurable.comp ((hFm.pow_const 2).div_const m)).mul
      (Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp
        (measurable_const.mul (hC.measurable.comp measurable_fst))).mul measurable_const))
  have hFI : Integrable F (volume.prod ν) := by
    apply (hf.div_const m).mono' hFm'.aestronglyMeasurable
    filter_upwards [] with x
    dsimp [F,harrimanPhase]
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (sq_nonneg _) hm.le)]
  have hEq : (fun x=>conj (harrimanOrbital a m N f k x)*harrimanOrbital a m N f l x)=F := by
    funext x
    rw [actual_harriman_centered_pair a m hm N f k l x]
    simp only [F,j,Int.cast_sub,Int.cast_natCast]
  rw [hEq]
  refine ⟨hFI,?_⟩
  rw [integral_prod _ hFI]
  have hInner : (∫ t,∫ y,F (t,y) ∂ν)=
      ∫ t,(((a t)^2/m : ℝ):ℂ)*harrimanPhase a m (j:ℝ) t := by
    apply integral_congr_ae
    filter_upwards [hMarg] with t ht
    dsimp [F]
    rw [integral_mul_const,integral_complex_ofReal,integral_div,ht]
  rw [hInner,actual_harriman_complex_moment a m hm ha hI hMass]
  by_cases he : k=l
  · subst l
    simp [j]
  · have hj : j≠0 := by
      intro hz
      have h : (l:ℤ)=(k:ℤ) := sub_eq_zero.mp hz
      exact he (Fin.ext (by exact_mod_cast h.symm))
    rw [if_neg he,if_neg hj]

#print axioms actual_harriman_orbital_norm
#print axioms actual_harriman_centered_pair
#print axioms actual_harriman_complex_moment
#print axioms actual_harriman_orthonormality
end
end LiebFiniteSpinSewing
