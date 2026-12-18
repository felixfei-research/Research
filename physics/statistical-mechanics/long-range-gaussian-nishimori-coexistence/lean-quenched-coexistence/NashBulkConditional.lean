import NashTestPullback
import NashBulkAverage
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

lemma jointTest_bound {S : Finset LineEdge} {B : Finset ℤ} (g : RealBlockTest S B) (p : Joint) :
    |jointTest S B g p| ≤ ‖g‖ :=
  (Real.norm_eq_abs _).symm ▸ BoundedContinuousFunction.norm_coe_le_norm g _

def observedBlock (A : Finset ℤ) (f : Spin A → ℝ) (p : Joint) : ℝ := f (A.restrict p.2)

set_option maxHeartbeats 700000 in
theorem actual_shifted_box_conditional_error {n : ℕ} (α β : ℝ) (ha : 1<α) (hb : 0≤β)
    (A B : Finset ℤ) (S : Finset LineEdge) (t : ℤ) (g : RealBlockTest S B)
    (f : Spin A→ℝ) (r : ℕ) (hBA : Disjoint B A)
    (hA : ∀ i ∈ A, 0 ≤ i+t ∧ i+t<n) (hB : ∀ i ∈ B, 0 ≤ i+t ∧ i+t<n)
    (hS₁ : ∀ e : S, 0 ≤ e.val.val.1+t ∧ e.val.val.1+t<n)
    (hS₂ : ∀ e : S, 0 ≤ e.val.val.2+t ∧ e.val.val.2+t<n)
    (hpos : ∀ (i : A) (j : Fin (r+1)), 0 ≤ i.val+(j.val:ℤ)+1+t ∧ i.val+(j.val:ℤ)+1+t<n)
    (hneg : ∀ (i : A) (j : Fin (r+1)), 0 ≤ i.val-(j.val:ℤ)-1+t ∧ i.val-(j.val:ℤ)-1+t<n)
    {C δ : ℝ} (hC : 0≤C) (hδ : 0<δ) (hf : ∀ s, |f s|≤C) :
    |(∫ p,jointTest S B g (jointMove t p) * observedBlock A f (jointMove t p) ∂finiteJoint n α β) -
      ∫ p,jointTest S B g (jointMove t p) * cutoffBlockExpected A β f r (jointMove t p)
        ∂finiteJoint n α β| ≤
      ‖g‖*(2*β*C)*(A.card:ℝ)*(δ+2*distanceVarianceTail α (r+1)*((4*δ)⁻¹+|β|)) := by
  let T := chartBlock A t hA
  let f' : Spin T→ℝ := f ∘ (chartSpinEquiv A t hA).symm
  let g' := pullExteriorTest A B S t hA hB hBA hS₁ hS₂ g
  let j' : Joint→ℝ := jointTest S B g ∘ jointMove t
  have hG' (J u) : |g' J u|≤‖g‖ := by
    exact (Real.norm_eq_abs _).symm ▸ BoundedContinuousFunction.norm_coe_le_norm g
      ((fun e : S=>J (internalizedEdge e.val t (hS₁ e) (hS₂ e))),
        fun j : B=>u (pullExteriorSite A B t hA hB hBA j))
  have hf' (s : Spin T) : |f' s|≤C := hf _
  have H := actual_joint_finite_box_conditional n α β T f' g'
    (pullExteriorTest_measurable A B S t hA hB hBA hS₁ hS₂ g) hf' hG'
  have HG (p : Joint) : g' (internalDisorder n p.1) (outerBoxSpin n T p)=j' p :=
    pullExteriorTest_actual A B S t hA hB hBA hS₁ hS₂ g p
  have HF (p : Joint) : f' ((spinPartition T (boxSpinProjection n p.2)).1)=observedBlock A f (jointMove t p) :=
    congrArg f (actual_box_spin_chart A t hA p)
  simp_rw [HG,HF] at H
  change |(∫ p,j' p * observedBlock A f (jointMove t p) ∂finiteJoint n α β) -
    ∫ p,j' p * cutoffBlockExpected A β f r (jointMove t p) ∂finiteJoint n α β| ≤ _
  rw [H]
  have E := actual_box_conditional_cutoff_weighted n α β ha hb T (r+1) f' j'
    ((jointTest_measurable S B g).comp (jointMove_continuous t).measurable)
    hC (norm_nonneg g) hδ hf' (fun p=>jointTest_bound g (jointMove t p))
  dsimp only at E
  have HE (p : Joint) : blockExpectation β (boxInnerEnergy T (internalDisorder n p.1))
      (boxCutoffField T p (r+1)) f'=cutoffBlockExpected A β f r (jointMove t p) :=
    translated_box_expected_cutoff A t p hA r hpos hneg β f
  simp_rw [HE] at E
  have cardT : T.card=A.card := by
    have E := Fintype.card_congr (chartBlockEquiv A t hA)
    simpa only [Fintype.card_coe] using E.symm
  rwa [cardT] at E

#print axioms actual_shifted_box_conditional_error
end NishimoriCoexistence
