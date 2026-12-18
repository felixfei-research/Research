import CDBipMomentBody
import Mathlib.Data.Complex.Exponential
import Mathlib.Tactic.LinearCombination

open Complex
noncomputable section
namespace CDBipartite

def rad : ℝ := Real.sqrt 3

theorem rad_sq : rad^2=3 := Real.sq_sqrt (by norm_num)

theorem rad_pos : 0<rad := Real.sqrt_pos.mpr (by norm_num)

def blochA (z : ℝ) := (1+z/rad)/2
def blochB (z : ℝ) := (1-z/rad)/2
def blochC (x y : ℝ) : ℂ := ((x:ℂ)+ (y:ℂ)*Complex.I)/(2*(rad:ℂ))

theorem bloch_diag_add (z : ℝ) : blochA z+blochB z=1 := by unfold blochA blochB; ring

theorem bloch_diag_nonneg (x y z : ℝ) (h : SphereQuartic x y z) :
    0≤blochA z ∧ 0≤blochB z := by
  have hr : rad≠0 := rad_pos.ne'
  have hz : (z/rad)^2≤1 := by
    rw [div_pow,rad_sq]
    change x^2+y^2+z^2=3 at h
    nlinarith [sq_nonneg x,sq_nonneg y]
  have hk : -1≤z/rad ∧ z/rad≤1 := by constructor <;> by_contra! h <;> nlinarith
  unfold blochA blochB
  constructor <;> linarith [hk.1,hk.2]

theorem bloch_offdiag_parts (x y : ℝ) :
    (blochC x y).re=x/(2*rad) ∧ (blochC x y).im=y/(2*rad) := by
  have hr : rad≠0 := rad_pos.ne'
  unfold blochC
  constructor
  · rw [show ((2:ℂ)*(rad:ℂ))=((2*rad:ℝ):ℂ) by push_cast; rfl, Complex.div_ofReal_re]
    simp
  · rw [show ((2:ℂ)*(rad:ℂ))=((2*rad:ℝ):ℂ) by push_cast; rfl, Complex.div_ofReal_im]
    simp

theorem bloch_offdiag_norm (x y z : ℝ) (h : SphereQuartic x y z) :
    Complex.normSq (blochC x y)=blochA z*blochB z := by
  obtain ⟨h1,h2⟩ := bloch_offdiag_parts x y
  rw [Complex.normSq_apply,h1,h2]
  have hr : rad≠0 := rad_pos.ne'
  have hR := rad_sq
  unfold blochA blochB
  field_simp
  change x^2+y^2+z^2=3 at h
  linear_combination h-hR

def spinA (z : ℝ) : ℂ := (Real.sqrt (blochA z):ℝ)
def spinB (x y z : ℝ) : ℂ :=
  if blochA z=0 then 1 else blochC x y / spinA z

/-- Actual normalized rank-one carrier for every point in the sphere. -/
theorem bloch_spinor (x y z : ℝ) (h : SphereQuartic x y z) :
    Complex.normSq (spinA z)=blochA z ∧ Complex.normSq (spinB x y z)=blochB z ∧
      spinB x y z * star (spinA z)=blochC x y := by
  obtain ⟨ha,hb⟩ := bloch_diag_nonneg x y z h
  have hc := bloch_offdiag_norm x y z h
  have hA : Complex.normSq (spinA z)=blochA z := by
    unfold spinA
    rw [Complex.normSq_ofReal,←pow_two,Real.sq_sqrt ha]
  refine ⟨hA,?_⟩
  by_cases h0 : blochA z=0
  · have hc0 : blochC x y=0 := by
      apply Complex.normSq_eq_zero.mp
      simp [hc,h0]
    have hb1 : blochB z=1 := by have hf := bloch_diag_add z; linarith
    simp [spinA,spinB,h0,hb1,hc0]
  · have hAnz : spinA z≠0 := by
      intro hh
      apply h0
      rw [←hA,hh,map_zero]
    have hAs : star (spinA z)=spinA z := by simp [spinA]
    constructor
    · simp [spinB,h0,Complex.normSq_div,hA,hc,mul_div_cancel_left₀ _ h0]
    · simp [spinB,h0,hAs,div_mul_cancel₀ _ hAnz]

#print axioms bloch_spinor
end CDBipartite
