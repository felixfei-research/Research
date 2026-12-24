import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace ScottTagged

noncomputable section

abbrev Point := Fin 3 → ℝ

def shift (x : Point) (i : Fin 3) (z : ℝ) : Point :=
  fun j => x j + if j=i then z else 0

@[simp] theorem shift_zero (x : Point) (i : Fin 3) : shift x i 0=x := by
  ext j
  simp [shift]

@[simp] theorem shift_self (x : Point) (i : Fin 3) (z : ℝ) :
    shift x i z i=x i+z := by simp [shift]

def sqRad (τ : ℝ) (c x : Point) : ℝ :=
  τ^2+∑ i, (x i-c i)^2

def radius (τ : ℝ) (c x : Point) : ℝ := Real.sqrt (sqRad τ c x)

def potential (s τ : ℝ) (c x : Point) : ℝ := s/radius τ c x

theorem sqRad_nonneg (τ : ℝ) (c x : Point) : 0≤sqRad τ c x := by
  unfold sqRad
  exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)

theorem sqRad_pos {τ : ℝ} (hτ : 0<τ) (c x : Point) : 0<sqRad τ c x := by
  unfold sqRad
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hτ) (Finset.sum_nonneg fun i _ => sq_nonneg _)

theorem radius_pos {τ : ℝ} (hτ : 0<τ) (c x : Point) : 0<radius τ c x :=
  Real.sqrt_pos.mpr (sqRad_pos hτ c x)

theorem radius_sq (τ : ℝ) (c x : Point) : (radius τ c x)^2=sqRad τ c x :=
  Real.sq_sqrt (sqRad_nonneg τ c x)

theorem sqRad_shift (τ : ℝ) (c x : Point) (i : Fin 3) (z : ℝ) :
    sqRad τ c (shift x i z)=sqRad τ c x+2*(x i-c i)*z+z^2 := by
  unfold sqRad
  fin_cases i <;> simp [shift,Fin.sum_univ_succ] <;> ring

theorem radius_shift_hasDerivAt {τ : ℝ} (hτ : 0<τ) (c x : Point) (i : Fin 3) :
    HasDerivAt (fun z => radius τ c (shift x i z)) ((x i-c i)/radius τ c x) 0 := by
  have hsq : HasDerivAt (fun z : ℝ => sqRad τ c (shift x i z)) (2*(x i-c i)) 0 := by
    simp_rw [sqRad_shift]
    convert ((hasDerivAt_const (0:ℝ) (sqRad τ c x)).add
      ((hasDerivAt_id 0).const_mul (2*(x i-c i)))).add
      ((hasDerivAt_id 0).fun_pow 2) using 1 <;> simp
  have hh := hsq.sqrt (by rw [shift_zero]; exact (sqRad_pos hτ c x).ne')
  change HasDerivAt (fun z => radius τ c (shift x i z))
    (2*(x i-c i)/(2*radius τ c (shift x i 0))) 0 at hh
  rw [shift_zero] at hh
  convert hh using 1
  field_simp [(radius_pos hτ c x).ne'] <;> ring

def dPotential (s τ : ℝ) (c x : Point) (i : Fin 3) : ℝ :=
  deriv (fun z => potential s τ c (shift x i z)) 0

def ddPotential (s τ : ℝ) (c x : Point) (i : Fin 3) : ℝ :=
  deriv (fun z => dPotential s τ c (shift x i z) i) 0

theorem potential_shift_derivative {τ : ℝ} (hτ : 0<τ) (s : ℝ)
    (c x : Point) (i : Fin 3) :
    HasDerivAt (fun z => potential s τ c (shift x i z))
      (-s*(x i-c i)/(radius τ c x)^3) 0 := by
  have hr := radius_shift_hasDerivAt hτ c x i
  have hp := (hasDerivAt_const (0:ℝ) s).div hr
    (by rw [shift_zero]; exact (radius_pos hτ c x).ne')
  simp only [shift_zero] at hp
  convert hp using 1
  field_simp [(radius_pos hτ c x).ne'] <;> ring

theorem dPotential_formula {τ : ℝ} (hτ : 0<τ) (s : ℝ)
    (c x : Point) (i : Fin 3) :
    dPotential s τ c x i=-s*(x i-c i)/(radius τ c x)^3 :=
  (potential_shift_derivative hτ s c x i).deriv

theorem ddPotential_formula {τ : ℝ} (hτ : 0<τ) (s : ℝ)
    (c x : Point) (i : Fin 3) :
    ddPotential s τ c x i=
      -s/(radius τ c x)^3+3*s*(x i-c i)^2/(radius τ c x)^5 := by
  unfold ddPotential
  simp_rw [dPotential_formula hτ]
  have hr := radius_shift_hasDerivAt hτ c x i
  have hh : HasDerivAt (fun z : ℝ => shift x i z i-c i) 1 0 := by
    simp_rw [shift_self]
    simpa using ((hasDerivAt_const (0:ℝ) (x i)).add (hasDerivAt_id 0)).sub_const (c i)
  have hd := (hh.const_mul (-s)).div (hr.fun_pow 3)
    (by rw [shift_zero]; exact pow_ne_zero 3 (radius_pos hτ c x).ne')
  simp only [shift_zero] at hd
  have h := hd.deriv
  convert h using 1
  field_simp [(radius_pos hτ c x).ne'] <;> ring

/-- Actual three-coordinate Laplacian of the smoothed pair Coulomb term.
The crucial coefficient −3τ² is derived from two actual line derivatives. -/
theorem smoothed_coulomb_laplacian {τ : ℝ} (hτ : 0<τ) (s : ℝ) (c x : Point) :
    (∑ i, ddPotential s τ c x i)=-3*s*τ^2/(radius τ c x)^5 := by
  have hs : (∑ i : Fin 3, (x i-c i)^2)=(radius τ c x)^2-τ^2 := by
    rw [radius_sq,sqRad]
    ring
  calc
    _ = -3*s/(radius τ c x)^3+
        3*s*(∑ i : Fin 3,(x i-c i)^2)/(radius τ c x)^5 := by
          simp [Fin.sum_univ_succ, ddPotential_formula hτ] <;> ring
    _ = _ := by
      rw [hs]
      field_simp [(radius_pos hτ c x).ne'] <;> ring

theorem smoothed_superharmonic {s τ : ℝ} (hs : 0≤s) (hτ : 0<τ) (c x : Point) :
    (∑ i,ddPotential s τ c x i)≤0 := by
  rw [smoothed_coulomb_laplacian hτ]
  have hr := radius_pos hτ c x
  have hn : -3*s*τ^2≤0 := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hs) (sq_nonneg _)
  exact div_nonpos_of_nonpos_of_nonneg hn (by positivity)

end
end ScottTagged
