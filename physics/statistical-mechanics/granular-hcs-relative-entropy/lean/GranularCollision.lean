import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open scoped RealInnerProductSpace
namespace GranularCollision
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def vpost (u n : E) (q : ℝ) := u - (q * ⟪u,n⟫) • n
noncomputable def wpost (u n : E) (q : ℝ) := (q * ⟪u,n⟫) • n
noncomputable def impact (u n : E) : ℝ := ⟪u,n⟫ / ‖u‖
noncomputable def vSpeed (u n : E) (q : ℝ) : ℝ := ‖vpost u n q‖ / ‖u‖
noncomputable def wSpeed (u n : E) (q : ℝ) : ℝ := ‖wpost u n q‖ / ‖u‖

theorem squares (u n : E) (q : ℝ) (hn : ‖n‖ = 1) (hu : u ≠ 0) :
    (vSpeed u n q)^2 = 1-q*(2-q)*(impact u n)^2 ∧
    (wSpeed u n q)^2 = q^2*(impact u n)^2 := by
  have H : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hW : ‖wpost u n q‖^2 = (q*⟪u,n⟫)^2 := by
    rw [wpost,norm_smul,hn,mul_one,Real.norm_eq_abs,sq_abs]
  have hV : ‖vpost u n q‖^2 = ‖u‖^2 - q*(2-q)*⟪u,n⟫^2 := by
    unfold vpost
    rw [norm_sub_sq_real, real_inner_smul_right]
    change ‖u‖^2 - 2*((q*⟪u,n⟫)*⟪u,n⟫) + ‖wpost u n q‖^2 = _
    rw [hW]
    ring
  constructor
  · unfold vSpeed impact
    rw [div_pow,hV,div_pow]
    field_simp
  · unfold wSpeed impact
    rw [div_pow,hW,div_pow]
    ring

theorem speeds (u n : E) (q : ℝ) (hn : ‖n‖ = 1) (hu : u ≠ 0)
    (hq : 0 ≤ q) (ht : 0 ≤ impact u n) :
    vSpeed u n q = Real.sqrt (1-q*(2-q)*(impact u n)^2) ∧
    wSpeed u n q = q*impact u n := by
  have hs := squares u n q hn hu
  have hV : 0 ≤ vSpeed u n q := div_nonneg (norm_nonneg _) (norm_nonneg _)
  constructor
  · rw [← hs.1, Real.sqrt_sq_eq_abs, abs_of_nonneg hV]
  · unfold wSpeed wpost impact at *
    rw [norm_smul,hn,mul_one,Real.norm_eq_abs]
    have hin : 0 ≤ ⟪u,n⟫ := by simpa using (le_div_iff₀ (norm_pos_iff.mpr hu)).mp ht
    rw [abs_of_nonneg (mul_nonneg hq hin),mul_div_assoc]

theorem exact_contrast (u n : E) (q : ℝ) (hn : ‖n‖ = 1) (hu : u ≠ 0)
    (hq : (1/2:ℝ) ≤ q) (hq' : q ≤ 1)
    (ht : 0 < impact u n) (ht' : impact u n < 1) :
    (vSpeed u n q)^2+(wSpeed u n q)^2-1 =
      -2*q*(1-q)*(impact u n)^2 ∧
    (vSpeed u n q)^2+(wSpeed u n q)^2-1 ≤ 0 ∧
    1 < vSpeed u n q+wSpeed u n q := by
  have hq0 : 0 < q := by linarith
  have hs := squares u n q hn hu
  have hV : 0 ≤ vSpeed u n q := div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hW : 0 ≤ wSpeed u n q := div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hqp : 0 < q*impact u n := mul_pos hq0 ht
  have hws : wSpeed u n q = q*impact u n := by
    have hsq : (wSpeed u n q)^2 = (q*impact u n)^2 := by rw [hs.2]; ring
    nlinarith [sq_nonneg (wSpeed u n q - q*impact u n)]
  have henergy : (vSpeed u n q)^2+(wSpeed u n q)^2-1 =
      -2*q*(1-q)*(impact u n)^2 := by rw [hs.1,hs.2]; ring
  refine ⟨henergy,?_,?_⟩
  · rw [henergy]
    have h0 : 0 ≤ (2*q)*(1-q)*(impact u n)^2 :=
      mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hq')) (sq_nonneg _)
    linarith
  · rw [hws]
    have hδ : 0 < 2*q*impact u n*(1-impact u n) :=
      mul_pos (mul_pos (by linarith) ht) (sub_pos.mpr ht')
    have hgap : (vSpeed u n q)^2-(1-q*impact u n)^2 =
        2*q*impact u n*(1-impact u n) := by rw [hs.1]; ring
    by_contra! h
    have hn' := mul_nonneg (show 0 ≤ (1-q*impact u n)-vSpeed u n q by linarith)
      (show 0 ≤ (1-q*impact u n)+vSpeed u n q by linarith)
    nlinarith only [hn',hgap,hδ]

theorem impact_upper (u n : E) (hn : ‖n‖ = 1) (hu : u ≠ 0) :
    impact u n ≤ 1 := by
  unfold impact
  rw [div_le_iff₀ (norm_pos_iff.mpr hu)]
  simpa [hn] using real_inner_le_norm u n

theorem restitution_bounds (e : ℝ) (h0 : 0 ≤ e) (h1 : e ≤ 1) :
    (1/2:ℝ) ≤ (1+e)/2 ∧ (1+e)/2 ≤ 1 := by constructor <;> linarith
#print axioms speeds
#print axioms squares
#print axioms exact_contrast
end GranularCollision
