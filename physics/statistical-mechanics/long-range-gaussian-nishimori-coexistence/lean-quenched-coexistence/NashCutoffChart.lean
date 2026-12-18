import NashFiniteCutoffError
import NashAdmissibleSpecification
import NashCompactGauge
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

def chartBlock {n : ℕ} (A : Finset ℤ) (t : ℤ)
    (h : ∀ i ∈ A, 0 ≤ i+t ∧ i+t<n) : Finset (Fin n) :=
  A.attach.image (fun (i : {x // x∈A}) => internalSite (i.val+t) (h i i.property))

lemma chartBlock_membership {n : ℕ} (A : Finset ℤ) (t x : ℤ)
    (h : ∀ i ∈ A, 0 ≤ i+t ∧ i+t<n) (hx : 0 ≤ x+t ∧ x+t<n) :
    internalSite (x+t) hx ∈ chartBlock A t h ↔ x∈A := by
  unfold chartBlock
  constructor
  · intro H
    obtain ⟨y,_,hy⟩ := Finset.mem_image.mp H
    have E := congrArg insideSite hy
    simp only [insideSite_internal] at E
    have hxy : y.val=x := by omega
    simpa only [hxy] using y.property
  · intro H
    exact Finset.mem_image.mpr ⟨⟨x,H⟩, Finset.mem_attach _ _, rfl⟩

def chartBlockEquiv {n : ℕ} (A : Finset ℤ) (t : ℤ)
    (h : ∀ i ∈ A, 0 ≤ i+t ∧ i+t<n) : A ≃ chartBlock A t h where
  toFun i := ⟨internalSite (i.val+t) (h i i.property),
    (chartBlock_membership A t i h (h i i.property)).mpr i.property⟩
  invFun j := ⟨insideSite j.val-t,by
    have J := j.property
    unfold chartBlock at J
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp J
    have E := congrArg insideSite hi
    simp only [insideSite_internal] at E
    rw [← E, add_sub_cancel_right]
    exact i.property⟩
  left_inv i := Subtype.ext (by simp)
  right_inv j := Subtype.ext (by
    have J := j.property
    unfold chartBlock at J
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp J
    have E := congrArg insideSite hi
    simp only [insideSite_internal] at E
    have K : insideSite j.val - t = i.val := by omega
    have Q : Function.Injective (@insideSite n) := by
      intro a b H
      apply Fin.ext
      unfold insideSite at H
      exact_mod_cast H
    apply Q
    simp only [insideSite_internal, K, E])

end NishimoriCoexistence
