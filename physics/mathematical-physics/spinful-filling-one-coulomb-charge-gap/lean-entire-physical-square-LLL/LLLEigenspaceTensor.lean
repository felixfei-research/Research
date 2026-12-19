import LLLEigenspaceGauge
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace LLLCharge
noncomputable section

open MeasureTheory
open scoped BigOperators

/-- Extract the actual coefficient unitary from a spanning orthonormal family;
neither a coefficient map nor a norm identification is part of the inputs. -/
def wholeEigenspaceCoefficients {A H : Type*} [Fintype A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (v : A → H) (hv : Orthonormal ℂ v)
    (hspan : ⊤ ≤ Submodule.span ℂ (Set.range v)) :
    H ≃ₗᵢ[ℂ] EuclideanSpace ℂ A :=
  (OrthonormalBasis.mk hv hspan).repr

def tensorWave {I A X : Type*} [Fintype I] (v : A → X → ℂ) (u : I → A)
    (x : I → X) : ℂ := ∏ i, v (u i) (x i)

/-- True product-measure compression of separate Fourier multipliers. -/
theorem physical_product_basis_matrix
    {I A X : Type*} [Fintype I] [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (v : A → X → ℂ)
    (W : I → X → ℂ) (u w : I → A) :
    (∫ x, star (tensorWave v u x) * (∏ i, W i (x i)) * tensorWave v w x
         ∂Measure.pi (fun _ : I => μ)) =
      ∏ i, (∫ x, star (v (u i) x) * W i x * v (w i) x ∂μ) := by
  have E (x : I → X) : star (tensorWave v u x) * (∏ i, W i (x i)) * tensorWave v w x =
      ∏ i, star (v (u i) (x i)) * W i (x i) * v (w i) (x i) := by
    unfold tensorWave
    simp only [← starRingEnd_apply, map_prod, Finset.prod_mul_distrib]
  simp_rw [E]
  exact integral_fintype_prod_eq_prod (E := fun _ : I => X) (μ := fun _ => μ)
    (fun i x => star (v (u i) x) * W i x * v (w i) x)

/-- The product synthesis uses all ordered coefficients, with no spin-sector
restriction; alternating states are obtained by physical slot permutation. -/
def tensorSynthesis {I A X : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (v : A → X → ℂ) (c : (I → A) → ℂ) (x : I → X) : ℂ :=
  ∑ u, c u * tensorWave v u x

theorem tensorWave_comp_perm {I A X : Type*} [Fintype I] (v : A → X → ℂ)
    (u : I → A) (x : I → X) (p : Equiv.Perm I) :
    tensorWave v u (x ∘ p) = tensorWave v (u ∘ p.symm) x := by
  unfold tensorWave
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
    (Equiv.prod_comp p (fun i => v (u (p.symm i)) (x i)))

/-- Compression of two opposite one-particle phases uses distinct tensor
slots. Unit overlap in the other slots follows from the original basis. -/
theorem opposite_slot_tensor {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] (C : Matrix A A ℂ) {i j : I} (hij : i ≠ j) :
    (tensorSlot C i).conjTranspose * tensorSlot C j =
      tensorFamily (fun k => if k=i then C.conjTranspose else if k=j then C else 1) := by
  unfold tensorSlot
  rw [tensorFamily_conjTranspose,tensorFamily_mul]
  congr 1
  funext k
  by_cases hi : k=i
  · subst k
    simp [hij]
  · by_cases hj : k=j
    · subst k
      simp [hi]
    · simp [hi,hj]

theorem tensor_scaled_opposite_pair {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] (C : Matrix A A ℂ) (g : ℝ) {i j : I} (hij : i ≠ j) :
    (tensorSlot ((g:ℂ) • C) i).conjTranspose * tensorSlot ((g:ℂ) • C) j =
      ((g^2:ℝ):ℂ) • ((tensorSlot C i).conjTranspose * tensorSlot C j) := by
  classical
  rw [opposite_slot_tensor _ hij,opposite_slot_tensor _ hij]
  ext u v
  simp only [tensorFamily,Matrix.smul_apply,smul_eq_mul]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hj : j ∈ (Finset.univ : Finset I).erase i := by simp [hij.symm]
  rw [← Finset.mul_prod_erase _ _ hj,← Finset.mul_prod_erase _ _ hj]
  simp only [if_neg hij.symm]
  have E : (∏ k ∈ ((Finset.univ : Finset I).erase i).erase j,
      (if k = i then (((g:ℂ) • C).conjTranspose)
       else if k = j then ((g:ℂ) • C) else 1) (u k) (v k)) =
      ∏ k ∈ ((Finset.univ : Finset I).erase i).erase j,
      (if k = i then C.conjTranspose else if k = j then C else 1) (u k) (v k) := by
    apply Finset.prod_congr rfl
    intro k hk
    have H := Finset.mem_erase.mp hk
    have Hi := (Finset.mem_erase.mp H.2).1
    simp [H.1,Hi]
  rw [E,Matrix.conjTranspose_smul]
  simp only [if_true, Matrix.smul_apply, smul_eq_mul, ← starRingEnd_apply,
    Complex.conj_ofReal, Complex.ofReal_pow]
  ring

/-- Actual expectation in a finite synthesized wavefunction is the corresponding
matrix quadratic form.  The integrability premise is entry by entry, not a
relation between expectations; for Fourier-mode tests it comes from L²
basis vectors and the bounded multiplier. -/
theorem tensorSynthesis_expectation {I A X : Type*}
    [Fintype I] [DecidableEq I] [Fintype A] [MeasurableSpace X] (μ : Measure (I → X))
    (v : A → X → ℂ) (W : (I → X) → ℂ) (c : (I → A) → ℂ)
    (h : ∀ u w, Integrable (fun x => star (tensorWave v u x) * W x * tensorWave v w x) μ) :
    (∫ x, star (tensorSynthesis v c x) * W x * tensorSynthesis v c x ∂μ) =
      finitePair c
        (Matrix.mulVec (fun u w => ∫ x, star (tensorWave v u x) * W x * tensorWave v w x ∂μ) c) := by
  classical
  have E (x : I → X) : star (tensorSynthesis v c x) * W x * tensorSynthesis v c x =
    ∑ u, ∑ w, (star (c u)*c w) * (star (tensorWave v u x) * W x * tensorWave v w x) := by
    unfold tensorSynthesis
    simp only [← starRingEnd_apply, map_sum, map_mul]
    rw [Finset.sum_mul,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro w hw
    ring
  simp_rw [E]
  rw [integral_finset_sum _ (fun u _ =>
    integrable_finset_sum _ (fun w _ => (h u w).const_mul _))]
  simp_rw [integral_finset_sum _ (fun w _ => (h _ w).const_mul _),integral_const_mul]
  unfold finitePair Matrix.mulVec dotProduct
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro w hw
  simp only [← starRingEnd_apply]
  ring

theorem tensorSynthesis_comp_perm {I A X : Type*}
    [Fintype I] [DecidableEq I] [Fintype A] (v : A → X → ℂ)
    (c : (I → A) → ℂ) (p : Equiv.Perm I) (x : I → X) :
    tensorSynthesis v c (x ∘ p) = tensorSynthesis v (fun u => c (u ∘ p)) x := by
  classical
  let e : (I → A) ≃ (I → A) :=
    { toFun := fun u => u ∘ p
      invFun := fun u => u ∘ p.symm
      left_inv := fun _ => funext (fun i => by simp)
      right_inv := fun _ => funext (fun i => by simp) }
  unfold tensorSynthesis
  calc
    (∑ u, c u * tensorWave v u (x ∘ p)) =
        ∑ u, c (e u) * tensorWave v (e u) (x ∘ p) :=
      (Equiv.sum_comp e (fun u => c u * tensorWave v u (x ∘ p))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      rw [tensorWave_comp_perm]
      have E : (e u) ∘ p.symm = u := e.left_inv u
      rw [E]
      rfl

theorem tensorSynthesis_smul {I A X : Type*}
    [Fintype I] [DecidableEq I] [Fintype A] (v : A → X → ℂ) (z : ℂ) (c : (I → A) → ℂ) (x : I → X) :
    tensorSynthesis v (fun u => z*c u) x = z*tensorSynthesis v c x := by
  simp only [tensorSynthesis,Finset.mul_sum,mul_assoc]

theorem tensorSynthesis_sub {I A X : Type*}
    [Fintype I] [DecidableEq I] [Fintype A] (v : A → X → ℂ) (c d : (I → A) → ℂ) (x : I → X) :
    tensorSynthesis v (fun u => c u-d u) x = tensorSynthesis v c x-tensorSynthesis v d x := by
  simp only [tensorSynthesis,sub_mul,Finset.sum_sub_distrib]
theorem tensorSynthesis_preserves_antisymmetry {I A X : Type*}
    [Fintype I] [DecidableEq I] [Fintype A] (v : A → X → ℂ)
    (c : (I → A) → ℂ) (hc : Antisymmetric c)
    (p : Equiv.Perm I) (x : I → X) :
    tensorSynthesis v c (x ∘ p) =
      (↑((Equiv.Perm.sign p : ℤˣ) : ℤ) : ℂ) * tensorSynthesis v c x := by
  rw [tensorSynthesis_comp_perm]
  have E : (fun u => c (u ∘ p)) = fun u => (↑((Equiv.Perm.sign p : ℤˣ) : ℤ) : ℂ)*c u := by
    funext u
    exact hc p u
  rw [E,tensorSynthesis_smul]

end
end LLLCharge
