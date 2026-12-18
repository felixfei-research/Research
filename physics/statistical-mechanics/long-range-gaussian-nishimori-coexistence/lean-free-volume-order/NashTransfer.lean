import NashAveraging
import Mathlib.Tactic

noncomputable section
namespace NishimoriOrder
open Finset MeasureTheory
open scoped BigOperators

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [Nonempty V]
variable (L R : E → V) (m : E → ℝ)

theorem plantedIntBound (s : Spin V) {f : (E → ℝ) → ℝ}
    (hf : Measurable f) {B : ℝ} (H : ∀ y, |f y|≤B) :
    Integrable f (plantedObservationLaw L R m s) := by
  exact (integrable_const B).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using H y)

theorem plantedLinearSum {T : Type*} [Fintype T] (f : T → Spin V → (E → ℝ) → ℝ)
    (h : ∀ i s, Integrable (f i s) (plantedObservationLaw L R m s)) :
    plantedMean L R m (fun s y => ∑ i, f i s y) = ∑ i, plantedMean L R m (f i) := by
  unfold plantedMean
  simp_rw [integral_finset_sum _ (fun i _ => h i _)]
  rw [← Finset.sum_div,Finset.sum_comm]

theorem plantedMono {F G : Spin V → (E → ℝ) → ℝ}
    (hF : ∀ s, Integrable (F s) (plantedObservationLaw L R m s))
    (hG : ∀ s, Integrable (G s) (plantedObservationLaw L R m s))
    (H : ∀ s y, F s y≤G s y) : plantedMean L R m F≤plantedMean L R m G := by
  unfold plantedMean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ =>
    integral_mono (hF s) (hG s) (H s)) (Nat.cast_nonneg _)

theorem planted_const_mul (c : ℝ) (F : Spin V → (E → ℝ) → ℝ) :
    plantedMean L R m (fun s y => c*F s y) = c*plantedMean L R m F := by
  unfold plantedMean
  simp_rw [integral_const_mul,← Finset.mul_sum,mul_div_assoc]

theorem planted_add_const (c : ℝ) (F : Spin V → (E → ℝ) → ℝ)
    (h : ∀ s, Integrable (F s) (plantedObservationLaw L R m s)) :
    plantedMean L R m (fun s y => F s y+c) = plantedMean L R m F+c := by
  unfold plantedMean
  simp_rw [integral_add (h _) (integrable_const _)]
  simp only [integral_const,measureReal_univ_eq_one,one_smul,Finset.sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  have H : (Fintype.card (Spin V):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

def pairExpected (est : (E → ℝ) → Spin V) (i j : V) : ℝ :=
  plantedMean L R m (fun s y => pair s i j * pair (est y) i j)

def averageGibbs : ℝ :=
  (∑ i : V, ∑ j : V, ∫ y, gibbsPair L R m y i j ∂gaussianVector m) / (Fintype.card V:ℝ)^2

def averageOverlapSquare (est : (E → ℝ) → Spin V) : ℝ :=
  plantedMean L R m (fun s y => ((∑ i, sign (est y i)*sign (s i))/(Fintype.card V:ℝ))^2)

theorem actual_overlap_transfer (est : (E → ℝ) → Spin V) (he : Measurable est) :
    (averageOverlapSquare L R m est)^2 ≤ averageGibbs L R m := by
  let A := averageOverlapSquare L R m est
  let N := (Fintype.card V:ℝ)
  have hN : 0<N := by dsimp [N]; exact_mod_cast (Fintype.card_pos (α:=V))
  have hp i j : Measurable (fun y => pair (est y) i j) :=
    (measurable_of_finite (fun a => pair a i j)).comp he
  have Q i j : 2*A*pairExpected L R m est i j ≤
      (∫ y, gibbsPair L R m y i j ∂gaussianVector m) + A^2 := by
    let T := fun y => gibbsPair L R m y i j
    let g := fun y => pair (est y) i j
    have ht : Measurable T := gibbsPair_measurable L R m i j
    have h₁ y : |T y|≤1 := gibbsPair_abs_le_one L R m y i j
    have h₂ y : |g y|=1 := pair_abs _ _ _
    have H₁ s : Integrable (fun y => T y^2) (plantedObservationLaw L R m s) :=
      plantedIntBound L R m s (ht.pow_const _) (B:=1) (fun y => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (h₁ y))
    have p := plantedMono L R m
      (fun s => plantedIntBound L R m s ((ht.mul (hp i j)).const_mul (2*A)) (B:=|2*A|)
        (fun y => by rw [abs_mul (2*A),abs_mul (T y),h₂,mul_one]; exact mul_le_of_le_one_right (abs_nonneg _) (h₁ y)))
      (fun s => (H₁ s).add (integrable_const (A^2)))
      (F:=fun _ y => (2*A)*(T y*g y)) (G:=fun _ y => T y^2+A^2)
      (fun _ y => by
        have hsq : (g y)^2 = 1 := pair_sq (est y) i j
        have H : (T y-A*g y)^2 = T y^2 + A^2*(g y)^2 - (2*A)*(T y*g y) := by ring
        rw [hsq,mul_one] at H
        linarith [sq_nonneg (T y-A*g y)])
    rwa [planted_const_mul,planted_add_const L R m (A^2) _ H₁,
      actual_nishimori_second_moment,← actual_posterior_test L R m i j (hp i j)
        (fun y => (h₂ y).le)] at p
  have G : A = (∑ i : V, ∑ j : V, pairExpected L R m est i j)/N^2 := by
    have P : ∀ s y, ((∑ i : V, sign (est y i)*sign (s i))/N)^2 =
        (N^2)⁻¹ * (∑ i : V, ∑ j : V, pair s i j * pair (est y) i j) := by
      intro s y
      rw [div_pow,div_eq_mul_inv,mul_comm]
      congr 1
      rw [pow_two,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      unfold pair
      ring
    have B (i j : V) (s : Spin V) : Integrable (fun y => pair s i j * pair (est y) i j)
        (plantedObservationLaw L R m s) :=
      plantedIntBound L R m s (measurable_const.mul (hp i j)) (B:=1)
        (fun y => by rw [abs_mul,pair_abs,pair_abs,one_mul])
    change plantedMean L R m (fun s y => ((∑ i : V, sign (est y i)*sign (s i))/N)^2) = _
    simp_rw [P]
    rw [planted_const_mul,plantedLinearSum L R m _ (fun i s => integrable_finset_sum _ (fun j _ => B i j s))]
    simp_rw [plantedLinearSum L R m _ (B _),pairExpected]
    rw [div_eq_mul_inv,mul_comm]
  have H := Finset.sum_le_sum (s:=(univ : Finset V)) (fun i _ =>
    Finset.sum_le_sum (s:=(univ : Finset V)) (fun j _ => Q i j))
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at H
  change 2*A*(∑ i : V, ∑ j : V, pairExpected L R m est i j) ≤
    (∑ i : V, ∑ j : V, ∫ y, gibbsPair L R m y i j ∂gaussianVector m) + N*(N*A^2) at H
  have H' := (eq_div_iff (pow_ne_zero _ hN.ne')).mp G
  rw [← H'] at H
  unfold averageGibbs
  change A^2 ≤ _ / N^2
  apply (le_div_iff₀ (sq_pos_of_pos hN)).mpr
  nlinarith

#print axioms actual_overlap_transfer
end NishimoriOrder
