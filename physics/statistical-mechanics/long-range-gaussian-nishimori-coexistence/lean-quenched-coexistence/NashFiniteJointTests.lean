import NashFiniteJoint
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal NNReal BigOperators ProbabilityTheory
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

def jointKernel (n : ℕ) (β : ℝ) : Kernel Disorder Joint :=
  ⟨jointGiven n β,jointGiven_measurable n β⟩

instance (n : ℕ) (β : ℝ) : IsMarkovKernel (jointKernel n β) :=
  ⟨fun J=>inferInstanceAs (IsProbabilityMeasure (jointGiven n β J))⟩

lemma finiteJoint_integral (n : ℕ) (α β : ℝ) {f : Joint→ℝ}
    (hi : Integrable f (finiteJoint n α β)) :
    (∫ p,f p ∂finiteJoint n α β) = ∫ J,(∫ p,f p ∂jointGiven n β J) ∂disorderLaw α β := by
  have he : finiteJoint n α β = (jointKernel n β ∘ₖ Kernel.const Unit (disorderLaw α β)) () := by
    rw [Kernel.comp_apply,Kernel.const_apply]
    rfl
  rw [he] at hi ⊢
  rw [Kernel.integral_comp hi,Kernel.const_apply]
  rfl

def boxSpinProjection (n : ℕ) (s : InfiniteSpin) : Spin (Fin n) := fun i=>s (insideSite i)

lemma boxSpinProjection_measurable (n : ℕ) : Measurable (boxSpinProjection n) :=
  measurable_pi_lambda _ fun _=>measurable_pi_apply _

@[simp] lemma boxSpinProjection_padded {n : ℕ} (s : Spin (Fin n)) (x : InfiniteSpin) :
    boxSpinProjection n (embedBoxSpin s x) = s := by
  funext i; exact embedBoxSpin_internal s x i

lemma finiteJoint_boxTest (n : ℕ) (α β : ℝ) (F : (LocalEdge n→ℝ)→Spin (Fin n)→ℝ)
    (hF : Measurable (Function.uncurry F)) {C : ℝ}
    (hB : ∀ J s, ‖F J s‖≤C) :
    (∫ p,F (internalDisorder n p.1) (boxSpinProjection n p.2) ∂finiteJoint n α β) =
      ∫ J, ∑ s : Spin (Fin n), posteriorWeight edgeLeft edgeRight (fun _=>β) J s * F J s
        ∂physicalLaw n α β := by
  let f (p : Joint) := F (internalDisorder n p.1) (boxSpinProjection n p.2)
  have hM := (internalDisorder_actual n α β).measurable
  have hf : Measurable f :=
    hF.comp ((hM.comp measurable_fst).prodMk ((boxSpinProjection_measurable n).comp measurable_snd))
  have hfB : ∀ p, ‖f p‖≤C := fun p=>hB _ _
  have hi : Integrable f (finiteJoint n α β) :=
    Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hfB)
  change (∫ p,f p ∂finiteJoint n α β) = _
  rw [finiteJoint_integral n α β hi]
  have H (J : Disorder) : (∫ p,f p ∂jointGiven n β J) =
      ∑ s : Spin (Fin n), posteriorWeight edgeLeft edgeRight (fun _=>β) (internalDisorder n J) s * F (internalDisorder n J) s := by
    have hpair : Measurable (fun x : InfiniteSpin=>(J,x)) := measurable_const.prodMk measurable_id
    have I (s : Spin (Fin n)) : Integrable f ((paddedLaw s).map (fun x=>(J,x))) := by
      letI := Measure.isProbabilityMeasure_map (μ:=paddedLaw s) hpair.aemeasurable
      exact Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hfB)
    have II (s : Spin (Fin n)) :
        Integrable f (ENNReal.ofReal (posteriorWeight edgeLeft edgeRight (fun _=>β)
          (internalDisorder n J) s) • (paddedLaw s).map (fun x=>(J,x))) :=
      (I s).smul_measure ENNReal.ofReal_ne_top
    rw [jointGiven,integral_finset_sum_measure (fun s _=>II s)]
    apply Finset.sum_congr rfl
    intro s _
    rw [integral_smul_measure,ENNReal.toReal_ofReal (posteriorWeight_nonneg ..),smul_eq_mul]
    rw [integral_map hpair.aemeasurable hf.aestronglyMeasurable,paddedLaw]
    change _ * (∫ x,(f ∘ (fun x=> (J,x))) x ∂fairSpinLaw.map (embedBoxSpin s)) = _
    rw [integral_map (embedBoxSpin_measurable s).aemeasurable (hf.comp hpair).aestronglyMeasurable]
    simp [f]
  simp_rw [H]
  have T := internalDisorder_actual n α β
  have mf : Measurable (fun J=>∑ s : Spin (Fin n),
      posteriorWeight edgeLeft edgeRight (fun _=>β) J s * F J s) :=
    Finset.measurable_sum _ fun s _ =>
      (posteriorWeight_measurable edgeLeft edgeRight (fun _=>β) s).mul
        (hF.comp (measurable_id.prodMk measurable_const))
  rw [← T.map_eq,integral_map T.measurable.aemeasurable mf.aestronglyMeasurable]

lemma finiteJoint_actual_pair (n : ℕ) (α β : ℝ) (i j : Fin n) :
    (∫ p,sign (p.2 (insideSite i))*sign (p.2 (insideSite j)) ∂finiteJoint n α β) =
       ∫ J,physicalGibbs β J i j ∂physicalLaw n α β := by
  let F : (LocalEdge n→ℝ)→Spin (Fin n)→ℝ := fun _ s=>pair s i j
  have hF : Measurable (Function.uncurry F) :=
    (measurable_of_finite (fun s : Spin (Fin n)=>pair s i j)).comp measurable_snd
  have hB (J : LocalEdge n→ℝ) (s : Spin (Fin n)) : ‖F J s‖≤1 := by
    simpa [F,Real.norm_eq_abs] using (pair_abs s i j).le
  have H := finiteJoint_boxTest n α β F hF hB
  change _ = _ at H
  simp only [F,posteriorWeight,mul_comm (_ / _),← mul_div_assoc,← Finset.sum_div] at H
  simpa only [physicalGibbs,gibbsPair,pair,boxSpinProjection,mul_comm] using H

lemma finiteJoint_actual_gauge (n : ℕ) (α β : ℝ) {F : (LocalEdge n→ℝ)→ℝ}
    (hF : Measurable F) (hB : ∀ J,|F J|≤1) :
    (∫ p,F (observationsGauge edgeLeft edgeRight (boxSpinProjection n p.2)
       (internalDisorder n p.1)) ∂finiteJoint n α β) = ∫ J,F J ∂physicalLaw n α β := by
  let G (J : LocalEdge n→ℝ) (s : Spin (Fin n)) := F (observationsGauge edgeLeft edgeRight s J)
  have hg' (e : LocalEdge n) : Measurable (fun p : (LocalEdge n→ℝ)×Spin (Fin n) =>
      observationsGauge edgeLeft edgeRight p.2 p.1 e) :=
    ((measurable_of_finite (fun s : Spin (Fin n)=>pair s e.val.1 e.val.2)).comp measurable_snd).mul
      ((measurable_pi_apply e).comp measurable_fst)
  have hg : Measurable (Function.uncurry G) := hF.comp (measurable_pi_lambda _ hg')
  have hb (J : LocalEdge n→ℝ) (s : Spin (Fin n)) : ‖G J s‖≤1 := by simpa [G,Real.norm_eq_abs] using hB _
  exact (finiteJoint_boxTest n α β G hg hb).trans (finite_physical_product_gauge n α β hF hB)

#print axioms finiteJoint_actual_pair
#print axioms finiteJoint_actual_gauge
end NishimoriCoexistence
