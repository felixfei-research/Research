import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
open Finset MeasureTheory Set
open scoped BigOperators InnerProductSpace
namespace CaflischStokes

variable {ι H Ω : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [MeasurableSpace Ω]

noncomputable def response (f : ι → ℝ) (S : ι → Bool) (g : ι → H) : H :=
  ∑ i, (if S i then f i else 0) • g i

noncomputable def correctedInfluence (b : ℝ) (S : ι → Bool) (g r : ι → H) (i j : ι) : ℝ :=
  if i≠j ∧ S i ∧ S j then b*⟪g i,g j⟫_ℝ+⟪r j,g i⟫_ℝ else 0

theorem pointwise_reciprocal_expansion (b : ℝ) (f : ι → ℝ) (S : ι → Bool)
    (g r : ι → H) :
    (∑ i, ∑ j, f i * correctedInfluence b S g r i j * f j) =
      b * ‖response f S g‖^2 + ⟪response f S r,response f S g⟫_ℝ -
        (∑ i, if S i then f i^2*(b*‖g i‖^2 + ⟪r i,g i⟫_ℝ) else 0) := by
  classical
  let a (i) := if S i then f i else 0
  let J (i j) := a i*a j*(b*⟪g i,g j⟫_ℝ+⟪r j,g i⟫_ℝ)
  have hj (i j : ι) : f i * correctedInfluence b S g r i j * f j =
      J i j - (if i=j then J i j else 0) := by
    by_cases h : i=j
    · simp [h, correctedInfluence]
    · cases hs : S i <;> cases ht : S j <;>
        simp [h,hs,ht, a,J,correctedInfluence] <;> ring
  simp_rw [hj, sum_sub_distrib]
  simp_rw [sum_ite_eq]
  simp only [if_pos (Finset.mem_univ _)]
  have hs : ∑ i, J i i =
      ∑ i, if S i then f i^2*(b*‖g i‖^2 + ⟪r i,g i⟫_ℝ) else 0 := by
    apply sum_congr rfl
    intro i _
    cases hh : S i <;> simp [hh,J,a,real_inner_self_eq_norm_sq,pow_two]
  rw [hs]
  congr 1
  unfold response
  change (∑ i, ∑ j, J i j) = b*‖∑ i, a i • g i‖^2+
    ⟪∑ i, a i • r i,∑ j, a j • g j⟫_ℝ
  rw [← real_inner_self_eq_norm_sq]
  simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [mul_sum]
  simp_rw [mul_sum,← sum_add_distrib]
  have hh : ∑ i, ∑ j, a i * (a j*⟪r i,g j⟫_ℝ) =
      ∑ i, ∑ j, a j * (a i*⟪r j,g i⟫_ℝ) := sum_comm
  calc
    _ = ∑ i, ∑ j, (b*(a i*(a j*⟪g i,g j⟫_ℝ)) + a j*(a i*⟪r j,g i⟫_ℝ)) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      dsimp [J]
      ring
    _ = _ := by simp only [sum_add_distrib]; rw [← hh]

theorem expected_finite_influence (μ : Measure Ω) (b p : ℝ) (f : ι → ℝ)
    (S : Ω → ι → Bool) (g r : Ω → ι → H) (D : ι → ι → ℝ)
    (hInt : ∀ i j, Integrable (fun x => correctedInfluence b (S x) (g x) (r x) i j) μ)
    (hCampbell : ∀ i j, (∫ x, correctedInfluence b (S x) (g x) (r x) i j ∂μ) = p^2*D i j) :
    p^2*(∑ i,∑ j, f i*D i j*f j) =
      ∫ x, b*‖response f (S x) (g x)‖^2 +
        ⟪response f (S x) (r x),response f (S x) (g x)⟫_ℝ -
        (∑ i, if S x i then f i^2*(b*‖g x i‖^2+⟪r x i,g x i⟫_ℝ) else 0) ∂μ := by
  simp_rw [← pointwise_reciprocal_expansion]
  have hi (i j : ι) : Integrable
      (fun x => f i * correctedInfluence b (S x) (g x) (r x) i j*f j) μ :=
    ((hInt i j).const_mul _).mul_const _
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j))]
  simp_rw [integral_finset_sum _ (fun _ _ => hi _ _), integral_mul_const, integral_const_mul,
    hCampbell, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

end CaflischStokes
