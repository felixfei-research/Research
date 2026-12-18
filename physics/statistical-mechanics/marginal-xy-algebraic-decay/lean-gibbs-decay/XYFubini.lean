import XYCosh
import Mathlib.MeasureTheory.Integral.Prod
open Set MeasureTheory Complex
open scoped Real
noncomputable section
namespace MarginalXY

instance : IsFiniteMeasure angleMeasure := by unfold angleMeasure; infer_instance
instance (n : ℕ) : IsFiniteMeasure (angleProduct n) := by unfold angleProduct; infer_instance

lemma continuous_integrable_angle {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : (Fin n → ℝ) → E} (hf : Continuous f) : Integrable f (angleProduct n) := by
  unfold angleProduct angleMeasure
  rw [← Measure.restrict_pi_pi (fun _ : Fin n => (volume : Measure ℝ)) (fun _ : Fin n => Ioc (0:ℝ) (2*Real.pi))]
  apply (hf.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set
  intro θ hθ
  exact mem_univ_pi.mpr fun j => Ioc_subset_Icc_self ((mem_univ_pi.mp hθ) j)

def shiftedNumerator {n : ℕ} (K : Fin n → Fin n → ℝ) (x y : Fin n)
    (a : Fin n → ℝ) (θ : Fin n → ℝ) :=
  numerator K x y (fun j => (θ j : ℂ)+(a j : ℂ)*I)

lemma shiftedNumerator_integrable {n : ℕ} (K : Fin n → Fin n → ℝ) (x y : Fin n)
    (a : Fin n → ℝ) : Integrable (shiftedNumerator K x y a) (angleProduct n) := by
  apply continuous_integrable_angle
  unfold shiftedNumerator numerator boltzmann energy
  fun_prop

lemma integral_coordinate_eq {n : ℕ} (j : Fin (n+1))
    (f : (Fin (n+1) → ℝ) → ℂ) (hf : Integrable f (angleProduct (n+1))) :
    (∫ θ, f θ ∂angleProduct (n+1)) =
      ∫ φ : Fin n → ℝ, (∫ t : ℝ, f (j.insertNth t φ) ∂angleMeasure) ∂angleProduct n := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j).symm
  have hm : MeasurePreserving e (angleMeasure.prod (angleProduct n)) (angleProduct (n+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => angleMeasure) j).symm
  rw [← hm.integral_comp']
  exact integral_prod_symm (fun p => f (e p)) ((hm.integrable_comp_emb e.measurableEmbedding).2 hf)

theorem change_one_shift {n : ℕ} (K : Fin (n+1) → Fin (n+1) → ℝ) (x y j : Fin (n+1))
    (a : Fin (n+1) → ℝ) (b : ℝ) :
    (∫ θ, shiftedNumerator K x y (Function.update a j 0) θ ∂angleProduct (n+1)) =
      ∫ θ, shiftedNumerator K x y (Function.update a j b) θ ∂angleProduct (n+1) := by
  rw [integral_coordinate_eq j _ (shiftedNumerator_integrable K x y _),
      integral_coordinate_eq j _ (shiftedNumerator_integrable K x y _)]
  apply integral_congr_ae
  filter_upwards with φ
  let ω : Fin (n+1) → ℂ := fun i => ((j.insertNth (α := fun _ => ℝ) (0:ℝ) φ i:ℝ):ℂ)+(a i:ℂ)*I
  have he (u t : ℝ) :
      shiftedNumerator K x y (Function.update a j u) (j.insertNth t φ) =
        numerator K x y (Function.update ω j ((t:ℂ)+(u:ℂ)*I)) := by
    unfold shiftedNumerator
    congr 1
    funext i
    by_cases h : i=j
    · subst i
      simp
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq h
      simp [ω, Function.update_of_ne (Fin.succAbove_ne _ _)]
  simp_rw [he, Complex.ofReal_zero, zero_mul, add_zero]
  unfold angleMeasure
  repeat rw [← intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi)]
  exact actual_coordinate_shift K ω j x y b

#print axioms change_one_shift

theorem all_coordinate_shift {n : ℕ} (K : Fin (n+1) → Fin (n+1) → ℝ) (x y : Fin (n+1))
    (a : Fin (n+1) → ℝ) :
    (∫ θ, numerator K x y (fun i => (θ i : ℂ)) ∂angleProduct (n+1)) =
      ∫ θ, shiftedNumerator K x y a θ ∂angleProduct (n+1) := by
  classical
  let H (s : Finset (Fin (n+1))) : Fin (n+1) → ℝ := fun i => if i ∈ s then a i else 0
  have h (s : Finset (Fin (n+1))) :
      (∫ θ, numerator K x y (fun i => (θ i : ℂ)) ∂angleProduct (n+1)) =
        ∫ θ, shiftedNumerator K x y (H s) θ ∂angleProduct (n+1) := by
    induction s using Finset.induction_on with
    | empty => simp [shiftedNumerator, H]
    | @insert j s hj ih =>
      have h0 : Function.update (H s) j 0 = H s := by
        funext i
        by_cases hi : i=j
        · subst i; simp [H,hj]
        · simp [Function.update_of_ne hi]
      have hb : Function.update (H s) j (a j) = H (insert j s) := by
        funext i
        by_cases hi : i=j
        · subst i; simp [H]
        · simp [H,Function.update_of_ne hi,hi]
      rw [ih, ← h0, ← hb]
      exact change_one_shift K x y j (H s) (a j)
  simpa [H] using h Finset.univ

#print axioms all_coordinate_shift
end MarginalXY
