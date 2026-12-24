import LiebActualHarrimanMarginalEnergy
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Exact derivative of the centered Harriman orbital along an actual
coordinate path, including real/imaginary cancellation in the squared
norm. The integral estimate is the manuscript's phase energy bound. -/
open Set Filter MeasureTheory Complex
open scoped Topology BigOperators ComplexConjugate
namespace LiebFiniteSpinSewing
noncomputable section

def harrimanOrbitalDerivative {Y : Type*} (a : ℝ→ℝ) (m : ℝ) (N : ℕ)
    (f : ℝ×Y→ℝ) (k : Fin N) (x : ℝ×Y) (df v : ℝ) : ℂ :=
  ((((df/Real.sqrt m : ℝ):ℂ)+
    ((f x/Real.sqrt m * (2*Real.pi*((k:ℕ)-(N-1:ℝ)/2)*((a x.1)^2/m)*v) : ℝ):ℂ)*Complex.I))*
    harrimanPhase a m ((k:ℕ)-(N-1:ℝ)/2) x.1

theorem actual_harriman_orbital_derivative
    {Y : Type*} (a : ℝ→ℝ) (m : ℝ) (ha : Continuous a)
    (hI : Integrable (fun t=>(a t)^2)) (N : ℕ) (f : ℝ×Y→ℝ)
    (k : Fin N) (p : ℝ→ℝ×Y) (t df v : ℝ)
    (hF : HasDerivAt (fun t=>f (p t)) df t)
    (hV : HasDerivAt (fun t=>(p t).1) v t) :
    HasDerivAt (fun t=>harrimanOrbital a m N f k (p t))
      (harrimanOrbitalDerivative a m N f k (p t) df v) t := by
  let b : ℝ := (k:ℕ)-(N-1:ℝ)/2
  let c : ℝ := 2*Real.pi*b
  have hC := (actual_harriman_CDF_derivative a m ha hI (p t).1).comp t hV
  have hPhase := (((hC.const_mul c).ofReal_comp).mul_const Complex.I).cexp
  have h := ((hF.div_const (Real.sqrt m)).ofReal_comp).mul hPhase
  convert h using 1
  unfold harrimanOrbitalDerivative harrimanPhase
  dsimp [c,b,Function.comp_def]
  push_cast
  ring

theorem actual_harriman_orbital_gradient_square
    {Y : Type*} (a : ℝ→ℝ) (m : ℝ) (hm : 0<m) (N : ℕ)
    (f : ℝ×Y→ℝ) (k : Fin N) (x : ℝ×Y) (df v : ℝ) :
    ‖harrimanOrbitalDerivative a m N f k x df v‖^2=
      (df^2+(f x)^2*(2*Real.pi*((k:ℕ)-(N-1:ℝ)/2))^2*((a x.1)^2/m)^2*v^2)/m := by
  let b : ℝ := (k:ℕ)-(N-1:ℝ)/2
  let c : ℝ := 2*Real.pi*b
  let A : ℝ := df/Real.sqrt m
  let B : ℝ := f x/Real.sqrt m*(c*((a x.1)^2/m)*v)
  have hAB : ‖(A:ℂ)+(B:ℂ)*Complex.I‖^2=A^2+B^2 := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp [Complex.mul_re,Complex.mul_im,pow_two]
  change ‖((A:ℂ)+(B:ℂ)*Complex.I)*harrimanPhase a m b x.1‖^2=_
  rw [norm_mul,show ‖harrimanPhase a m b x.1‖=1 by exact Complex.norm_exp_ofReal_mul_I _,mul_one,hAB]
  unfold A B c b
  rw [div_pow, mul_pow, div_pow, Real.sq_sqrt hm.le]
  ring

theorem actual_harriman_onebody_direction_energy
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (a da : ℝ→ℝ) (m : ℝ) (hm : 0<m) (hMass : (∫ t,(a t)^2)=m)
    (ha : MemLp a 2) (hd : MemLp da 2) (hD : ∀ t,HasDerivAt a (da t) t)
    (f df : ℝ×Y→ℝ) (hFm : Measurable f)
    (hf : Integrable (fun x=>(f x)^2) (volume.prod ν))
    (hFMass : (∫ x,(f x)^2 ∂(volume.prod ν))=m)
    (hDf : Integrable (fun x=>(df x)^2) (volume.prod ν))
    (N : ℕ) (k : Fin N) (v : ℝ) :
    Integrable (fun x=>‖harrimanOrbitalDerivative a m N f k x (df x) v‖^2) (volume.prod ν) ∧
    m*(∫ x,‖harrimanOrbitalDerivative a m N f k x (df x) v‖^2 ∂(volume.prod ν))≤
      (∫ x,(df x)^2 ∂(volume.prod ν))+
        4*(2*Real.pi*((k:ℕ)-(N-1:ℝ)/2))^2*v^2*(∫ t,(da t)^2) := by
  let c : ℝ := 2*Real.pi*((k:ℕ)-(N-1:ℝ)/2)
  let g (x : ℝ×Y) := (f x)^2*((a x.1)^2/m)^2
  have hG := actual_harriman_phase_derivative_energy ν a da m hm hMass ha hd hD f hFm hf hFMass
  have hEq : (fun x=>‖harrimanOrbitalDerivative a m N f k x (df x) v‖^2)=
      fun x=>((df x)^2+(c^2*v^2)*g x)/m := by
    funext x
    rw [actual_harriman_orbital_gradient_square a m hm N f k x (df x) v]
    unfold g c
    ring
  rw [hEq]
  have hGI : Integrable (fun x=>(c^2*v^2)*g x) (volume.prod ν) := hG.1.const_mul _
  refine ⟨(hDf.add hGI).div_const m,?_⟩
  rw [integral_div,integral_add hDf hGI,integral_const_mul]
  have hCancel : m*((∫ x,(df x)^2 ∂(volume.prod ν))+c^2*v^2*(∫ x,g x ∂(volume.prod ν)))/m =
      (∫ x,(df x)^2 ∂(volume.prod ν))+c^2*v^2*(∫ x,g x ∂(volume.prod ν)) := by
    field_simp [hm.ne']
  rw [←mul_div_assoc,hCancel]
  have hBound := mul_le_mul_of_nonneg_left hG.2 (by positivity : 0≤c^2*v^2)
  change (∫ x,(df x)^2 ∂(volume.prod ν))+c^2*v^2*(∫ x,g x ∂(volume.prod ν))≤
    (∫ x,(df x)^2 ∂(volume.prod ν))+4*c^2*v^2*(∫ t,(da t)^2)
  linarith only [hBound,show c^2*v^2*(4*(∫ t,(da t)^2))=4*c^2*v^2*(∫ t,(da t)^2) by ring]

#print axioms actual_harriman_orbital_derivative
#print axioms actual_harriman_orbital_gradient_square
#print axioms actual_harriman_onebody_direction_energy
end
end LiebFiniteSpinSewing
