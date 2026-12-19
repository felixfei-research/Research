import LondonMarginal
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral

open MeasureTheory Filter Finset InnerProductSpace
open scoped BigOperators
namespace LondonUniform
noncomputable section
variable {J : Type*} [DecidableEq J]

theorem even_density_coordinate_moment_zero (τ : E3→ℝ)
    (hEven : ∀ x,τ (-x)=τ x) (j : Fin 3) :
    ∫ x,x j*τ x = 0 := by
  letI : (volume : Measure E3).IsNegInvariant :=
    ⟨(LinearIsometryEquiv.neg ℝ (E:=E3)).measurePreserving.map_eq⟩
  have h := integral_neg_eq_self (fun x : E3=>x j*τ x) volume
  have h' : (fun x : E3 => (-x) j*τ (-x)) = fun x=> -(x j*τ x) := by
    funext x
    rw [hEven]
    change -x j * τ x = _
    ring
  rw [h',integral_neg] at h
  linarith

theorem normalized_marginal_moments
    (E : Finset J) (a : J→ℝ) (δ : J→E3→ℝ) (b C : ℝ)
    (hb : 0≤b) (hC : 0≤C)
    (hδ : ∀ e∈E,Integrable (δ e) volume)
    (hδw : ∀ e∈E,Integrable (fun x=> ‖x‖^2*|δ e x|) volume)
    (hEven : ∀ e∈E,∀ x,δ e (-x)=δ e x)
    (hZero : ∀ e∈E,∫ x,δ e x=0)
    (hMom : ∀ e∈E,∫ x,‖x‖^2*|δ e x| ≤ C) :
    let τ : E3→ℝ := fun x => (1+b)⁻¹*(∑ e∈E,a e^2*δ e x)
    Integrable τ volume ∧ (∫ x,τ x)=0 ∧ (∀ x,τ (-x)=τ x) ∧
      (∀ j : Fin 3,(∫ x,x j*τ x)=0) ∧ Integrable (fun x=>‖x‖^2*|τ x|) volume ∧
      (∫ x,‖x‖^2*|τ x|) ≤ C * (∑ e∈E,a e^2) := by
  let τ : E3→ℝ := fun x => (1+b)⁻¹*(∑ e∈E,a e^2*δ e x)
  have hi := (integrable_finset_sum E (fun e he => (hδ e he).const_mul (a e^2))).const_mul ((1+b)⁻¹)
  have hz : (∫ x,τ x)=0 := by
    unfold τ
    rw [integral_const_mul,integral_finset_sum E (fun e he => (hδ e he).const_mul (a e^2))]
    have h0 : ∑ e∈E,(∫ x,a e^2*δ e x)=0 := by
      apply sum_eq_zero
      intro e he
      rw [integral_const_mul,hZero e he,mul_zero]
    rw [h0,mul_zero]
  have heven x : τ (-x)=τ x := by
    unfold τ
    congr 1
    exact sum_congr rfl (fun e he => by rw [hEven e he])
  let B (x : E3) : ℝ := (1+b)⁻¹ * ∑ e∈E,a e^2*(‖x‖^2*|δ e x|)
  have hI : Integrable B volume := (integrable_finset_sum E
    (fun e he => (hδw e he).const_mul (a e^2))).const_mul _
  have hP : 0 < 1+b := by linarith
  have hS x : ‖x‖^2*|τ x| ≤ B x := by
    unfold τ B
    rw [abs_mul,abs_of_nonneg (inv_nonneg.2 hP.le),← mul_assoc,mul_comm (‖x‖^2),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hP.le)
    calc
      _ ≤ ‖x‖^2*∑ e∈E,|a e^2*δ e x| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (sq_nonneg _)
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro e _
        rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
        ring
  have hMeas : AEStronglyMeasurable (fun x=>‖x‖^2*|τ x|) volume :=
    by simpa only [Real.norm_eq_abs] using ((continuous_norm.pow 2).aestronglyMeasurable).mul hi.aestronglyMeasurable.norm
  have hi' : Integrable (fun x=>‖x‖^2*|τ x|) volume := by
    refine hI.mono' hMeas (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
    exact hS x
  refine ⟨hi,hz,heven,even_density_coordinate_moment_zero τ heven,hi',?_⟩
  calc
    _ ≤ ∫ x,B x := integral_mono hi' hI hS
    _ = (1+b)⁻¹*∑ e∈E,a e^2*(∫ x,‖x‖^2*|δ e x|) := by
      unfold B
      rw [integral_const_mul,integral_finset_sum E (fun e he => (hδw e he).const_mul (a e^2))]
      simp_rw [integral_const_mul]
    _ ≤ (1+b)⁻¹*∑ e∈E,a e^2*C := mul_le_mul_of_nonneg_left
      (sum_le_sum (fun e he => mul_le_mul_of_nonneg_left (hMom e he) (sq_nonneg _))) (by positivity)
    _ ≤ ∑ e∈E,a e^2*C := mul_le_of_le_one_left
      (sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) hC))
      (inv_le_one_of_one_le₀ (by linarith))
    _ = _ := by rw [mul_comm,Finset.sum_mul]

#print axioms even_density_coordinate_moment_zero
#print axioms normalized_marginal_moments
end
end LondonUniform
