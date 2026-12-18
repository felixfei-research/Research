import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Pi

open Set MeasureTheory Complex
open scoped Real
noncomputable section
namespace MarginalXY

def bonds (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2

def energy {n : ℕ} (K : Fin n → Fin n → ℝ) (θ : Fin n → ℂ) : ℂ :=
  ∑ p ∈ bonds n, (K p.1 p.2 : ℂ) * Complex.cos (θ p.1 - θ p.2)

def boltzmann {n : ℕ} (K : Fin n → Fin n → ℝ) (θ : Fin n → ℂ) : ℂ :=
  Complex.exp (energy K θ)

def numerator {n : ℕ} (K : Fin n → Fin n → ℝ) (x y : Fin n) (θ : Fin n → ℂ) : ℂ :=
  Complex.exp (I * (θ x - θ y)) * boltzmann K θ

def angleMeasure : Measure ℝ := (volume.restrict (Ioc 0 (2*Real.pi))) 
def angleProduct (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => angleMeasure

def partition {n : ℕ} (K : Fin n → Fin n → ℝ) : ℂ :=
  ∫ θ : Fin n → ℝ, boltzmann K (fun i => (θ i : ℂ)) ∂angleProduct n

def correlation {n : ℕ} (K : Fin n → Fin n → ℝ) (x y : Fin n) : ℂ :=
  (∫ θ : Fin n → ℝ, numerator K x y (fun i => (θ i : ℂ)) ∂angleProduct n) / partition K

theorem rect_shift (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hp : ∀ z, f (z + ((2*Real.pi:ℝ):ℂ)) = f z) (b : ℝ) :
    (∫ t : ℝ in 0..(2*Real.pi), f t) =
      ∫ t : ℝ in 0..(2*Real.pi), f (t + (b:ℂ)*I) := by
  let w : ℂ := ((2*Real.pi:ℝ):ℂ) + (b:ℂ)*I
  have hwr : w.re = 2*Real.pi := by simp [w, Complex.mul_re]
  have hwi : w.im = b := by simp [w, Complex.mul_im]
  have h := integral_boundary_rect_eq_zero_of_differentiableOn f 0 w hf.differentiableOn
  rw [hwr,hwi,Complex.zero_re,Complex.zero_im] at h
  simp only [Complex.ofReal_zero,zero_mul,add_zero,zero_add] at h
  have he : (∫ y : ℝ in 0..b, f (((2*Real.pi:ℝ):ℂ) + (y:ℂ)*I)) =
      ∫ y : ℝ in 0..b, f ((y:ℂ)*I) := by
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    rw [add_comm]
    exact hp _
  rw [he] at h
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg, add_assoc] using h)

section Coordinate

variable {n : ℕ} (K : Fin n → Fin n → ℝ) (θ : Fin n → ℂ) (j x y : Fin n)

theorem coordinate_entire : Differentiable ℂ (fun z => numerator K x y (Function.update θ j z)) := by
  unfold numerator boltzmann energy
  have ha (i : Fin n) : Differentiable ℂ (fun z : ℂ => Function.update θ j z i) := by
    by_cases hi : i = j
    · subst i
      simpa [Function.update_self] using (differentiable_id : Differentiable ℂ (fun z : ℂ => z))
    · simpa [Function.update_of_ne hi] using
        (differentiable_const (c := θ i) : Differentiable ℂ (fun _ : ℂ => θ i))
  fun_prop

end Coordinate
#print axioms rect_shift
#print axioms coordinate_entire

lemma periodic_difference {n : ℕ} (θ : Fin n → ℂ) (j u v : Fin n) (z : ℂ)
    (f : ℂ → ℂ) (hp : Function.Periodic f ((2*Real.pi:ℝ):ℂ)) :
    f (Function.update θ j (z+((2*Real.pi:ℝ):ℂ)) u -
      Function.update θ j (z+((2*Real.pi:ℝ):ℂ)) v) =
    f (Function.update θ j z u - Function.update θ j z v) := by
  by_cases hu : u = j <;> by_cases hv : v = j
  · subst u; subst v; simp
  · subst u
    simp only [Function.update_self,Function.update_of_ne hv]
    rw [show z+((2*Real.pi:ℝ):ℂ)-θ v=(z-θ v)+((2*Real.pi:ℝ):ℂ) by ring]
    exact hp _
  · subst v
    simp only [Function.update_self,Function.update_of_ne hu]
    rw [show θ u-(z+((2*Real.pi:ℝ):ℂ))=(θ u-z)-((2*Real.pi:ℝ):ℂ) by ring]
    exact hp.sub_eq _
  · simp [Function.update_of_ne hu, Function.update_of_ne hv]

theorem numerator_coordinate_periodic {n : ℕ} (K : Fin n → Fin n → ℝ) (θ : Fin n → ℂ)
    (j x y : Fin n) :
    Function.Periodic (fun z => numerator K x y (Function.update θ j z)) ((2*Real.pi:ℝ):ℂ) := by
  intro z
  unfold numerator boltzmann energy
  dsimp only
  have he : Function.Periodic (fun w : ℂ => Complex.exp (I*w)) ((2*Real.pi:ℝ):ℂ) := by
    intro w
    dsimp only
    rw [mul_add, Complex.exp_add,
      show I*((2*Real.pi:ℝ):ℂ) = 2*Real.pi*I by push_cast; ring]
    simp [Complex.exp_two_pi_mul_I]
  rw [periodic_difference θ j x y z (fun w => Complex.exp (I*w)) he]
  congr 2
  apply Finset.sum_congr rfl
  intro p _
  rw [periodic_difference θ j p.1 p.2 z Complex.cos (by
    simpa [Complex.ofReal_mul] using Complex.cos_periodic)]

theorem actual_coordinate_shift {n : ℕ} (K : Fin n → Fin n → ℝ) (θ : Fin n → ℂ)
    (j x y : Fin n) (b : ℝ) :
    (∫ t : ℝ in 0..(2*Real.pi), numerator K x y (Function.update θ j t)) =
      ∫ t : ℝ in 0..(2*Real.pi), numerator K x y (Function.update θ j (t+(b:ℂ)*I)) :=
  rect_shift _ (coordinate_entire K θ j x y) (numerator_coordinate_periodic K θ j x y) b

#print axioms actual_coordinate_shift
end MarginalXY
