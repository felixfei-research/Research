import NashInsideTranslation
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

def chartSpinEquiv {n : ℕ} (A : Finset ℤ) (t : ℤ)
    (h : ∀ i ∈ A, 0 ≤ i+t ∧ i+t<n) :
    Spin A ≃ Spin (chartBlock A t h) where
  toFun s := s ∘ (chartBlockEquiv A t h).symm
  invFun s := s ∘ chartBlockEquiv A t h
  left_inv s := by funext i; simp
  right_inv s := by funext i; simp

theorem translated_box_expected_cutoff {n : ℕ} (A : Finset ℤ) (t : ℤ) (p : Joint)
    (h : ∀ i ∈ A, 0 ≤ i+t ∧ i+t<n) (r : ℕ)
    (hpos : ∀ (i : A) (j : Fin (r+1)), 0 ≤ i.val+(j.val:ℤ)+1+t ∧ i.val+(j.val:ℤ)+1+t<n)
    (hneg : ∀ (i : A) (j : Fin (r+1)), 0 ≤ i.val-(j.val:ℤ)-1+t ∧ i.val-(j.val:ℤ)-1+t<n)
    (β : ℝ) (f : Spin A → ℝ) :
    blockExpectation β (boxInnerEnergy (chartBlock A t h) (internalDisorder n p.1))
      (boxCutoffField (chartBlock A t h) p (r+1)) (f ∘ (chartSpinEquiv A t h).symm) =
      cutoffBlockExpected A β f r (jointMove t p) := by
  classical
  let S := chartSpinEquiv A t h
  let I := chartBlockEquiv A t h
  let L (s : Spin (chartBlock A t h)) := β*(boxInnerEnergy (chartBlock A t h)
    (internalDisorder n p.1) s + ∑ j : chartBlock A t h,sign (s j)*boxCutoffField (chartBlock A t h) p (r+1) j)
  let R (s : Spin A) := β*(infiniteInsideEnergy A (jointMove t p).1 s +
    ∑ j : A, sign (s j)*boundaryFieldCutoff A j.val (jointMove t p) r)
  have H (s : Spin A) : L (S s)=R s := by
    unfold L R
    rw [show boxInnerEnergy (chartBlock A t h) (internalDisorder n p.1) (S s) = _ from
      translated_box_inside_exact A t p h s]
    congr 2
    symm
    apply Fintype.sum_equiv I
    intro j
    rw [translated_box_cutoff_exact A t p h j r (hpos j) (hneg j)]
    have HS : S s (I j)=s j := by
      change s (I.symm (I j))=s j
      rw [Equiv.symm_apply_apply]
    rw [HS]
  change probGibbsMean L (f ∘ S.symm) = probGibbsMean R f
  unfold probGibbsMean
  have N : (∑ s, Real.exp (L s)*(f ∘ S.symm) s) = ∑ s, Real.exp (R s)*f s := by
    symm
    apply Fintype.sum_equiv S
    intro s
    simp only [Function.comp_apply,Equiv.symm_apply_apply, H]
  have D : (∑ s, Real.exp (L s)) = ∑ s, Real.exp (R s) := by
    symm
    exact Fintype.sum_equiv S _ _ (fun s=>by rw [H])
  rw [N,D]

#print axioms translated_box_expected_cutoff
end NishimoriCoexistence
