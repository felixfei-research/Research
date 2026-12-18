import NashKernelTranslation
import NashFiniteJointTests
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

private lemma finiteSpin_measurable {I : Type*} [Fintype I] {X : Type*} [MeasurableSpace X]
    (f : Spin I → X) : Measurable f := measurable_of_finite f

lemma boxField_measurable {n : ℕ} (A : Finset (Fin n)) (i : A) :
    Measurable (Function.uncurry (fun J u=>boxField A J u i)) := by
  unfold Function.uncurry boxField
  apply Finset.measurable_sum _; intro e _
  apply Measurable.add
  · split
    · rename_i H
      exact ((measurable_pi_apply _).comp measurable_fst).mul
        ((finiteSpin_measurable (fun (u : Spin {i : Fin n // i∉A})=>sign (u ⟨e.val.2,H.2⟩))).comp measurable_snd)
    · exact measurable_const
  · split
    · rename_i H
      exact ((measurable_pi_apply _).comp measurable_fst).mul
        ((finiteSpin_measurable (fun (u : Spin {i : Fin n // i∉A})=>sign (u ⟨e.val.1,H.2⟩))).comp measurable_snd)
    · exact measurable_const

lemma boxInnerEnergy_measurable {n : ℕ} (A : Finset (Fin n)) (s : Spin A) :
    Measurable (fun J => boxInnerEnergy A J s) := by
  unfold boxInnerEnergy
  apply Finset.measurable_sum _; intro e _
  split
  · exact ((measurable_pi_apply _).mul_const _).mul_const _
  · exact measurable_const

def fullBoxExpected {n : ℕ} (A : Finset (Fin n)) (β : ℝ) (J : LocalEdge n → ℝ)
    (u : Spin {i : Fin n // i∉A}) (f : Spin A → ℝ) : ℝ :=
  blockExpectation β (boxInnerEnergy A J) (boxField A J u) f

lemma fullBoxExpected_measurable {n : ℕ} (A : Finset (Fin n)) (β : ℝ) (f : Spin A→ℝ) :
    Measurable (Function.uncurry fun J u => fullBoxExpected A β J u f) := by
  let X := (LocalEdge n→ℝ) × Spin {i : Fin n // i∉A}
  have H (s : Spin A) : Measurable (fun q : X =>
      Real.exp (β*(boxInnerEnergy A q.1 s+∑ i : A,sign (s i)*boxField A q.1 q.2 i))) :=
    (((boxInnerEnergy_measurable A s).comp measurable_fst).add
      (Finset.measurable_sum _ fun i _=>(boxField_measurable A i).const_mul _)).const_mul β |>.exp
  exact (Finset.measurable_sum _ fun s _=>(H s).mul_const (f s)).div (Finset.measurable_sum _ fun s _=>H s)

lemma fullBoxExpected_abs {n : ℕ} (A : Finset (Fin n)) (β : ℝ)
    (J : LocalEdge n→ℝ) (u : Spin {i : Fin n // i∉A}) {f : Spin A→ℝ} {C : ℝ}
    (hf : ∀ s, |f s|≤C) : |fullBoxExpected A β J u f|≤C := by
  unfold fullBoxExpected blockExpectation
  exact probGibbsMean_abs (a:=fun s=>β*(boxInnerEnergy A J s+∑ i : A,sign (s i)*boxField A J u i)) hf

set_option maxHeartbeats 500000 in

theorem actual_joint_finite_box_conditional (n : ℕ) (α β : ℝ)
    (A : Finset (Fin n)) (f : Spin A→ℝ)
    (g : (LocalEdge n→ℝ) → Spin {i : Fin n // i∉A} → ℝ)
    (hm : Measurable (Function.uncurry g)) {C D : ℝ}
    (hf : ∀ s, |f s|≤C) (hg : ∀ J s, |g J s|≤D) :
    (∫ p,g (internalDisorder n p.1) (outerBoxSpin n A p) *
        f ((spinPartition A (boxSpinProjection n p.2)).1) ∂finiteJoint n α β) =
      ∫ p,g (internalDisorder n p.1) (outerBoxSpin n A p) *
        fullBoxExpected A β (internalDisorder n p.1) (outerBoxSpin n A p) f ∂finiteJoint n α β := by
  let P := spinPartition (V:=Fin n) A
  let F (J : LocalEdge n→ℝ) (s : Spin (Fin n)) := g J (P s).2 * f (P s).1
  let G (J : LocalEdge n→ℝ) (s : Spin (Fin n)) := g J (P s).2 * fullBoxExpected A β J (P s).2 f
  let Q : ((LocalEdge n→ℝ)×Spin (Fin n)) → ((LocalEdge n→ℝ) × Spin {i : Fin n // i∉A})
    := fun x=>(x.1,(P x.2).2)
  have hQ : Measurable Q := measurable_fst.prodMk ((finiteSpin_measurable (fun s=>(P s).2)).comp measurable_snd)
  have hF : Measurable (Function.uncurry F) :=
    (hm.comp hQ).mul ((finiteSpin_measurable (fun s=>f (P s).1)).comp measurable_snd)
  have hG : Measurable (Function.uncurry G) := by
    change Measurable (fun x => (Function.uncurry g) (Q x) *
      (Function.uncurry (fun J u=>fullBoxExpected A β J u f)) (Q x))
    exact (hm.comp hQ).mul ((fullBoxExpected_measurable A β f).comp hQ)
  have hD : 0≤D := (abs_nonneg _).trans (hg (fun _=>0) (fun _=>false))
  have hFB (J s) : ‖F J s‖≤D*C := by
    simp only [F,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hg _ _) (hf _) (abs_nonneg _) hD
  have hGB (J s) : ‖G J s‖≤D*C := by
    simp only [G,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hg J (P s).2) (fullBoxExpected_abs A β J (P s).2 hf) (abs_nonneg _) hD
  have FH := finiteJoint_boxTest n α β F hF hFB
  have GH := finiteJoint_boxTest n α β G hG hGB
  have EQ (J : LocalEdge n→ℝ) :
      (∑ s : Spin (Fin n),posteriorWeight edgeLeft edgeRight (fun _=>β) J s * F J s) =
        ∑ s : Spin (Fin n),posteriorWeight edgeLeft edgeRight (fun _=>β) J s * G J s := by
    have H := finite_exterior_gibbs_conditional A β J f (g J)
    simp_rw [finite_conditional_block_formula] at H
    exact H
  have EI : (∫ J, ∑ s : Spin (Fin n),posteriorWeight edgeLeft edgeRight (fun _=>β) J s * F J s
      ∂physicalLaw n α β) =
      ∫ J, ∑ s : Spin (Fin n),posteriorWeight edgeLeft edgeRight (fun _=>β) J s * G J s
      ∂physicalLaw n α β := integral_congr_ae (Eventually.of_forall EQ)
  have E := FH.trans (EI.trans GH.symm)
  exact E

#print axioms actual_joint_finite_box_conditional
end NishimoriCoexistence
