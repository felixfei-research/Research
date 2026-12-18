import LyonsUnitary
noncomputable section
namespace LyonsTransport
open Complex Matrix MeasureTheory Set
open scoped BigOperators
variable {d : ℕ}
local notation "State" => SignatureState d
local notation "Funcs" => State → ℂ

def developmentGenerators (d : ℕ) : Set (SignatureState d→ℂ) :=
  {f | ∃ (k : ℕ) (B : Fin d→Mat k) (a b : Fin (k+1)),
    (∀ i, (B i)ᴴ= -B i) ∧ f = fun q => matrixDev B a b q.val 1}

theorem development_mul_closed {f g : Funcs}
    (hf : f∈developmentGenerators d) (hg : g∈developmentGenerators d) :
    f*g∈developmentGenerators d := by
  obtain ⟨k,B,a,b,hB,rfl⟩ := hf
  obtain ⟨l,C,c,e,hC,rfl⟩ := hg
  exact ⟨_,tensorGenerators B C, tensorIndex k l (a,c), tensorIndex k l (b,e),
    tensorGenerators_skew B C hB hC,funext (fun q => matrixDev_tensor_product B C a b c e q)⟩

theorem development_star_closed {f : Funcs} (hf : f∈developmentGenerators d) :
    star f∈developmentGenerators d := by
  obtain ⟨k,B,a,b,hB,rfl⟩ := hf
  exact ⟨k,conjGenerators B,a,b,conjGenerators_skew B hB,funext (fun q => (matrixDev_conj_one B a b q).symm)⟩

theorem one_development : (1:Funcs)∈developmentGenerators d := by
  refine ⟨0,0,0,0,by simp,?_⟩
  funext q
  rw [wordDev_tsum _ _ _ _ ((entireProjective_iff _).mp q.property.1),tsum_eq_single ([] : List (Fin d))]
  · simp [wordMatrix,q.property.2.1]
  · intro w hw
    cases w with
    | nil => exact False.elim (hw rfl)
    | cons a w => simp [wordMatrix]

def devAlgebra (n : ℕ) : StarSubalgebra ℂ (SignatureState n→ℂ) := by
  let S := Submodule.span ℂ (developmentGenerators n)
  have oneS : (1:(SignatureState n→ℂ))∈S := Submodule.subset_span one_development
  have multS (f g : (SignatureState n → ℂ)) (hf : f∈S) (hg : g∈S) : f*g∈S := by
    induction hf,hg using Submodule.span_induction₂ with
    | mem_mem x y hx hy => exact Submodule.subset_span (development_mul_closed hx hy)
    | zero_left y hy => simpa using S.zero_mem
    | zero_right x hx => simpa using S.zero_mem
    | add_left x x' y hx hx' hy h1 h2 => simpa [add_mul] using S.add_mem h1 h2
    | add_right x y y' hx hy hy' h1 h2 => simpa [mul_add] using S.add_mem h1 h2
    | smul_left c x y hx hy hh => simpa [smul_mul_assoc] using S.smul_mem c hh
    | smul_right c x y hx hy hh => simpa [mul_smul_comm] using S.smul_mem c hh
  have starS (f : (SignatureState n → ℂ)) (hf : f∈S) : star f∈S := by
    induction hf using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (development_star_closed hx)
    | zero => simpa using S.zero_mem
    | add x y hx hy h1 h2 => simpa [star_add] using S.add_mem h1 h2
    | smul c x hx hh => simpa [star_smul] using S.smul_mem (star c) hh

  exact { carrier := (S : Set (SignatureState n → ℂ))
          zero_mem' := S.zero_mem
          add_mem' := S.add_mem
          one_mem' := oneS
          algebraMap_mem' := fun r => by
            rw [Algebra.algebraMap_eq_smul_one]
            exact S.smul_mem r oneS
          mul_mem' := multS _ _
          star_mem' := starS _ }

theorem integrate_development {μ : Measure State} [IsFiniteMeasure μ]
    {f : Funcs} (h : f∈developmentGenerators d) : Integrable f μ := by
  obtain ⟨k,B,a,b,hB,rfl⟩ := h
  exact Integrable.of_bound (measurable_matrixDev B a b 1).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun q => matrixDev_unit_bound B hB q a b)

theorem expectation_agrees_on_devAlgebra {μ ν : Measure State}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f ∈ developmentGenerators d, (∫ q, f q ∂μ) = ∫ q, f q ∂ν) :
    ∀ f ∈ devAlgebra d, Integrable f μ ∧ Integrable f ν ∧ (∫ q, f q ∂μ) = ∫ q, f q ∂ν := by
  intro f hf
  change f∈Submodule.span ℂ (developmentGenerators d) at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact ⟨integrate_development hx,integrate_development hx,h x hx⟩
  | zero => exact ⟨integrable_zero _ _ _,integrable_zero _ _ _,by simp⟩
  | add x y hx hy H H' =>
    exact ⟨H.1.add H'.1,H.2.1.add H'.2.1,by
      change ∫ q, (x q+y q) ∂μ = _
      rw [integral_add H.1 H'.1, show (x+y)=fun q=>x q+y q from rfl,
        integral_add H.2.1 H'.2.1,H.2.2,H'.2.2]⟩
  | smul c x hx H =>
    exact ⟨H.1.smul c,H.2.1.smul c,by
      change (∫ q, c • x q ∂μ) = ∫ q, c • x q ∂ν
      rw [integral_smul,integral_smul,H.2.2]⟩

#print axioms expectation_agrees_on_devAlgebra
end LyonsTransport
