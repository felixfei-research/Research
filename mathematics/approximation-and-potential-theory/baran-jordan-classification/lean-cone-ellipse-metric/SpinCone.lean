import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

noncomputable section
namespace BaranSpin
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def spinMul (a b : ℝ × E) : ℝ × E :=
  (a.1*b.1 + ⟪a.2,b.2⟫, a.1 • b.2 + b.1 • a.2)

def lorentzCone (a : ℝ × E) : Prop := ‖a.2‖ ≤ a.1

/-- Coordinate evaluation of the spin-factor quadratic representation. -/
def spinQuadratic (a s : ℝ × E) : ℝ × E :=
  ((a.1^2+‖a.2‖^2)*s.1 + 2*a.1*⟪a.2,s.2⟫,
    (a.1^2-‖a.2‖^2) • s.2 + (2*a.1*s.1+2*⟪a.2,s.2⟫) • a.2)

theorem spinQuadratic_det (a s : ℝ × E) :
    (spinQuadratic a s).1^2 - ‖(spinQuadratic a s).2‖^2 =
      (a.1^2-‖a.2‖^2)^2 * (s.1^2-‖s.2‖^2) := by
  unfold spinQuadratic
  let u := (a.1^2-‖a.2‖^2)
  let v := (2*a.1*s.1+2*⟪a.2,s.2⟫)
  change ((a.1^2+‖a.2‖^2)*s.1 + 2*a.1*⟪a.2,s.2⟫)^2 -
    ‖u • s.2 + v • a.2‖^2 = _
  have H : ‖u • s.2 + v • a.2‖^2 =
      u^2*‖s.2‖^2 + v^2*‖a.2‖^2 + 2*u*v*⟪a.2,s.2⟫ := by
    calc
      _ = ⟪u • s.2 + v • a.2,u • s.2 + v • a.2⟫ :=
        (real_inner_self_eq_norm_sq _).symm
      _ = _ := by
        simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
          real_inner_self_eq_norm_sq]
        rw [real_inner_comm s.2 a.2]
        simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
        ring
  rw [H]
  dsimp [u,v]
  ring

theorem spinQuadratic_cone (a s : ℝ × E) (hs : lorentzCone s) :
    lorentzCone (spinQuadratic a s) := by
  have hnorm : 0 ≤ ‖s.2‖ := norm_nonneg _
  have hs' : ‖s.2‖ ≤ s.1 := hs
  have hs₀ : 0 ≤ s.1 := hnorm.trans hs'
  have hdet := spinQuadratic_det a s
  have hsq : 0 ≤ s.1^2 - ‖s.2‖^2 := by nlinarith
  have hb : 0 ≤ (spinQuadratic a s).1 := by
    have hC := abs_real_inner_le_norm a.2 s.2
    have ha : |2*a.1*⟪a.2,s.2⟫| ≤ (a.1^2+‖a.2‖^2)*s.1 := by
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      calc
        _ ≤ (2*|a.1|) * (‖a.2‖*‖s.2‖) := mul_le_mul_of_nonneg_left hC (by positivity)
        _ = (2*|a.1| * ‖a.2‖)*‖s.2‖ := by ring
        _ ≤ (2*|a.1| * ‖a.2‖)*s.1 := mul_le_mul_of_nonneg_left hs' (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by
          nlinarith [sq_nonneg (|a.1| - ‖a.2‖), sq_abs a.1]) hs₀
    have hh := (neg_le_abs (2*a.1*⟪a.2,s.2⟫)).trans ha
    unfold spinQuadratic
    dsimp only
    linarith
  change ‖(spinQuadratic a s).2‖ ≤ (spinQuadratic a s).1
  have h := mul_nonneg (sq_nonneg (a.1^2-‖a.2‖^2)) hsq
  nlinarith [norm_nonneg (spinQuadratic a s).2]

#print axioms spinQuadratic_cone
end BaranSpin
end

noncomputable section
namespace BaranSpin
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem spinQuadratic_binomial (a ρ : ℝ × E) (c d : ℝ) :
    spinQuadratic (c+d*a.1,d • a.2) ρ =
      c^2 • ρ + (2*c*d) • spinMul a ρ + d^2 • spinQuadratic a ρ := by
  have hN : ‖d • a.2‖^2 = d^2 * ‖a.2‖^2 := by
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  apply Prod.ext
  · simp only [spinQuadratic,spinMul,Prod.fst_add,Prod.smul_fst,smul_eq_mul,hN,
      real_inner_smul_left]
    ring
  · simp only [spinQuadratic,spinMul,Prod.snd_add,Prod.smul_snd,hN,
      real_inner_smul_left]
    module

theorem lorentzCone_add {a b : ℝ × E} (ha : lorentzCone a) (hb : lorentzCone b) :
    lorentzCone (a+b) := (norm_add_le _ _).trans (add_le_add ha hb)

theorem lorentzCone_smul {a : ℝ × E} {t : ℝ} (ht : 0 ≤ t) (ha : lorentzCone a) :
    lorentzCone (t • a) := by
  change ‖t • a.2‖ ≤ t * a.1
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left ha ht
#print axioms spinQuadratic_binomial
end BaranSpin
end
