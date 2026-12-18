import NashBoxConditionalError
import NashCutoffCylinder
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

abbrev RealBlockTest (S : Finset LineEdge) (B : Finset ℤ) :=
  BoundedContinuousFunction ((S→ℝ)×(B→Bool)) ℝ

def jointTest (S : Finset LineEdge) (B : Finset ℤ) (g : RealBlockTest S B) (p : Joint) : ℝ :=
  g ((fun e : S=>p.1 e.val), B.restrict p.2)

lemma jointTest_measurable (S : Finset LineEdge) (B : Finset ℤ) (g : RealBlockTest S B) :
    Measurable (jointTest S B g) :=
  g.continuous.measurable.comp
    ((measurable_pi_lambda _ (fun e=>(measurable_pi_apply e.val).comp measurable_fst)).prodMk
      (measurable_pi_lambda _ (fun i=>(measurable_pi_apply i.val).comp measurable_snd)))

def pullExteriorSite {n : ℕ} (A B : Finset ℤ) (t : ℤ)
    (hA : ∀ i ∈ A, 0 ≤ i+t ∧ i+t < n) (hB : ∀ i ∈ B, 0 ≤ i+t ∧ i+t < n)
    (hBA : Disjoint B A) (j : B) : {i : Fin n // i∉chartBlock A t hA} :=
  ⟨internalSite (j.val+t) (hB j j.property),
    fun H=>Finset.disjoint_left.mp hBA j.property
      ((chartBlock_membership A t j.val hA (hB j j.property)).mp H)⟩

def pullExteriorTest {n : ℕ} (A B : Finset ℤ) (S : Finset LineEdge) (t : ℤ)
    (hA : ∀ i ∈ A, 0 ≤ i+t ∧ i+t < n) (hB : ∀ i ∈ B, 0 ≤ i+t ∧ i+t < n) (hBA : Disjoint B A)
    (hS₁ : ∀ e : S,0 ≤ e.val.val.1+t ∧ e.val.val.1+t < n)
    (hS₂ : ∀ e : S,0 ≤ e.val.val.2+t ∧ e.val.val.2+t < n)
    (g : RealBlockTest S B) (J : LocalEdge n→ℝ)
    (u : Spin {i : Fin n // i∉chartBlock A t hA}) : ℝ :=
  g ((fun e : S=>J (internalizedEdge e.val t (hS₁ e) (hS₂ e))),
    fun j : B => u (pullExteriorSite A B t hA hB hBA j))

lemma pullExteriorTest_measurable {n : ℕ} (A B : Finset ℤ) (S : Finset LineEdge) (t : ℤ)
    (hA : ∀ i ∈ A, 0 ≤ i+t ∧ i+t < n) (hB : ∀ i ∈ B, 0 ≤ i+t ∧ i+t < n) (hBA : Disjoint B A)
    (hS₁ : ∀ e : S,0 ≤ e.val.val.1+t ∧ e.val.val.1+t < n)
    (hS₂ : ∀ e : S,0 ≤ e.val.val.2+t ∧ e.val.val.2+t < n)
    (g : RealBlockTest S B) :
    Measurable (Function.uncurry (pullExteriorTest A B S t hA hB hBA hS₁ hS₂ g)) :=
  g.continuous.measurable.comp
    ((measurable_pi_lambda _ (fun e=>(measurable_pi_apply _).comp measurable_fst)).prodMk
      (measurable_pi_lambda _ (fun i=>(measurable_pi_apply _).comp measurable_snd)))

lemma pullExteriorTest_actual {n : ℕ} (A B : Finset ℤ) (S : Finset LineEdge) (t : ℤ)
    (hA : ∀ i ∈ A, 0 ≤ i+t ∧ i+t < n) (hB : ∀ i ∈ B, 0 ≤ i+t ∧ i+t < n) (hBA : Disjoint B A)
    (hS₁ : ∀ e : S,0 ≤ e.val.val.1+t ∧ e.val.val.1+t < n)
    (hS₂ : ∀ e : S,0 ≤ e.val.val.2+t ∧ e.val.val.2+t < n)
    (g : RealBlockTest S B) (p : Joint) :
    pullExteriorTest A B S t hA hB hBA hS₁ hS₂ g (internalDisorder n p.1)
      (outerBoxSpin n (chartBlock A t hA) p)=jointTest S B g (jointMove t p) := by
  unfold pullExteriorTest jointTest
  congr 1
  apply Prod.ext
  · funext e
    exact congrArg p.1 (embedded_internalized_edge e.val t (hS₁ e) (hS₂ e))
  · funext j
    change p.2 (insideSite (internalSite (j.val+t) (hB j j.property))) = p.2 (j.val+t)
    rw [insideSite_internal]

lemma actual_box_spin_chart {n : ℕ} (A : Finset ℤ) (t : ℤ)
    (hA : ∀ i ∈ A, 0 ≤ i+t ∧ i+t < n) (p : Joint) :
    (chartSpinEquiv A t hA).symm ((spinPartition (chartBlock A t hA) (boxSpinProjection n p.2)).1) =
      A.restrict (jointMove t p).2 := by
  funext i
  change p.2 (insideSite (internalSite (i.val+t) (hA i i.property))) = p.2 (i.val+t)
  rw [insideSite_internal]

end NishimoriCoexistence
