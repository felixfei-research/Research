import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! The literal Hilbert-space div–curl envelope, manuscript (3.1)–(3.2).
The optional point is exactly X, and the other candidates lie on the full sphere. -/
noncomputable section
open scoped RealInnerProductSpace
namespace IwaniecMartin
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def s (X Y : E) : ℝ := ‖X+Y‖
def t (X Y : E) : ℝ := ‖X-Y‖
def u (X Y : E) : ℝ := (s X Y + t X Y)/2
def D (X Y : E) : ℝ := ⟪X,Y⟫
def F (R : ℝ) (X Y : E) : ℝ := R*s X Y-R^2
def L (R : ℝ) (X Y : E) : ℝ := if u X Y ≤ R then D X Y else F R X Y
def candidate (R : ℝ) (X Z : E) : Prop := ‖Z‖ = R ∨ (Z = X ∧ ‖X‖ ≤ R)
def payoff (X Y Z : E) : ℝ := ⟪Z,X+Y⟫ - ‖Z‖^2

theorem D_formula (X Y : E) : D X Y = ((s X Y)^2-(t X Y)^2)/4 := by
  unfold D s t
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

theorem norm_bounds (X Y : E) : |(s X Y-t X Y)/2| ≤ ‖X‖ ∧ ‖X‖ ≤ u X Y := by
  unfold s t u
  have hSum : (X+Y)+(X-Y)=(2:ℝ) • X := by module
  have hDiff : (X+Y)-(-(X-Y))=(2:ℝ) • X := by module
  have hnorm : ‖(2:ℝ) • X‖=2*‖X‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hUpper := norm_add_le (X+Y) (X-Y)
  rw [hSum, hnorm] at hUpper
  have h1 : ‖X+Y‖ ≤ 2*‖X‖+‖X-Y‖ := by
    have h := norm_add_le ((2:ℝ) • X) (-(X-Y))
    have he : (2:ℝ) • X + -(X-Y) = X+Y := by module
    rw [he, hnorm, norm_neg] at h
    exact h
  have h2 : ‖X-Y‖ ≤ 2*‖X‖+‖X+Y‖ := by
    have h := norm_add_le ((2:ℝ) • X) (-(X+Y))
    have he : (2:ℝ) • X + -(X+Y) = X-Y := by module
    rw [he, hnorm, norm_neg] at h
    exact h
  constructor
  · rw [abs_le]
    constructor <;> linarith
  · unfold s t
    linarith

theorem factor (R : ℝ) (X Y : E) :
    F R X Y-D X Y = -(R-u X Y)*(R-(s X Y-t X Y)/2) := by
  rw [D_formula]
  unfold F u
  ring

theorem L_ge_F (R : ℝ) (X Y : E) : F R X Y ≤ L R X Y := by
  unfold L
  split_ifs with hu
  · have h := (norm_bounds X Y).1
    have h' : (s X Y-t X Y)/2 ≤ R := le_trans (le_abs_self _) (le_trans h (le_trans (norm_bounds X Y).2 hu))
    have hh := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h')
    have hf := factor R X Y
    linarith
  · exact le_rfl

theorem allowed_payoff_le (R : ℝ) (hR : 0 ≤ R) (X Y Z : E)
    (hZ : candidate R X Z) : payoff X Y Z ≤ L R X Y := by
  rcases hZ with hn | ⟨heq, hn⟩
  · have h := real_inner_le_norm Z (X+Y)
    have hg := L_ge_F R X Y
    unfold payoff F s at *
    rw [hn] at h ⊢
    linarith
  · subst Z
    have he : payoff X Y X = D X Y := by
      unfold payoff D
      rw [inner_add_right, real_inner_self_eq_norm_sq]
      ring
    rw [he]
    unfold L
    split_ifs with hu
    · exact le_rfl
    have h' : (s X Y-t X Y)/2 ≤ R := le_trans (le_abs_self _) (le_trans (norm_bounds X Y).1 hn)
    have h := mul_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hu))) (sub_nonneg.mpr h')
    have hf := factor R X Y
    nlinarith

theorem sphere_payoff_attained [Nontrivial E] (R : ℝ) (hR : 0 ≤ R) (X Y : E) :
    ∃ Z : E, ‖Z‖ = R ∧ payoff X Y Z = F R X Y := by
  by_cases hzero : X+Y=0
  · obtain ⟨e,he⟩ := exists_ne (0:E)
    have hp : 0 < ‖e‖ := norm_pos_iff.mpr he
    let Z : E := (R/‖e‖) • e
    have hn : ‖Z‖=R := by
      dsimp [Z]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR hp.le)]
      field_simp
    refine ⟨Z,hn,?_⟩
    simp [payoff,F,s,hzero,hn]
  · have hp : 0 < ‖X+Y‖ := norm_pos_iff.mpr hzero
    let Z : E := (R/‖X+Y‖) • (X+Y)
    have hn : ‖Z‖=R := by
      dsimp [Z]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR hp.le)]
      field_simp
    refine ⟨Z,hn,?_⟩
    unfold payoff F s
    rw [hn]
    dsimp [Z]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp

theorem envelope_supremum [Nontrivial E] (R : ℝ) (hR : 0 ≤ R) (X Y : E) :
    IsGreatest (payoff X Y '' {Z : E | candidate R X Z}) (L R X Y) := by
  constructor
  · by_cases hu : u X Y ≤ R
    · have h := le_trans (norm_bounds X Y).2 hu
      refine ⟨X, Or.inr ⟨rfl,h⟩,?_⟩
      unfold L payoff D
      rw [if_pos hu, inner_add_right, real_inner_self_eq_norm_sq]
      ring
    · obtain ⟨Z,hz,he⟩ := sphere_payoff_attained R hR X Y
      exact ⟨Z, Or.inl hz, he.trans (by simp [L,hu])⟩
  · rintro w ⟨Z,hZ,rfl⟩
    exact allowed_payoff_le R hR X Y Z hZ

#print axioms IwaniecMartin.D_formula
#print axioms IwaniecMartin.norm_bounds
#print axioms IwaniecMartin.factor
#print axioms IwaniecMartin.L_ge_F
#print axioms IwaniecMartin.allowed_payoff_le
#print axioms IwaniecMartin.sphere_payoff_attained
#print axioms IwaniecMartin.envelope_supremum
end IwaniecMartin
