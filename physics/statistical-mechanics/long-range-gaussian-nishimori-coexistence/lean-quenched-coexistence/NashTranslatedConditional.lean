import NashResidualCylinder
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

def conditionalMargin (A B : Finset ℤ) (S : Finset LineEdge) (r : ℕ) : ℕ :=
  (A∪B).sup Int.natAbs + r+1 + S.sup (fun e=>e.val.1.natAbs+e.val.2.natAbs)

set_option maxHeartbeats 700000 in
theorem actual_shifted_average_conditional_error (n : ℕ) (α β : ℝ) (ha : 1<α) (hb : 0≤β)
    (A B : Finset ℤ) (S : Finset LineEdge) (g : RealBlockTest S B) (f : Spin A→ℝ)
    (r : ℕ) (hBA : Disjoint B A) (hn : 0<n)
    (hd : 2*conditionalMargin A B S r≤n) {C δ : ℝ}
    (hC : 0≤C) (hδ : 0<δ) (hf : ∀ s, |f s|≤C) :
    |∫ p,continuousResidual A B S β g f r (realJoint p)
      ∂shiftedAverage (compactNishimoriJoint n α β) n| ≤
      ‖g‖*(2*β*C)*(A.card:ℝ)*(δ+2*distanceVarianceTail α (r+1)*((4*δ)⁻¹+|β|)) +
      2*(conditionalMargin A B S r:ℝ)*(2*‖g‖*C)*(n:ℝ)⁻¹ := by
  let d := conditionalMargin A B S r
  let ε := ‖g‖*(2*β*C)*(A.card:ℝ)*(δ+2*distanceVarianceTail α (r+1)*((4*δ)⁻¹+|β|))
  let b : CompactJoint→ℝ := fun p=>continuousResidual A B S β g f r (realJoint p)
  let w : Joint→ℝ := continuousResidual A B S β g f r
  have bw (p : Joint) : |w p|≤2*‖g‖*C := continuousResidual_bound A B S β g f r hf p
  have mw : Measurable w := (continuousResidual_continuous A B S β g f r).measurable
  have mb : Measurable b := mw.comp realJoint_measurable
  let u (t : ℕ) := ∫ p,b (compactMove t p) ∂compactNishimoriJoint n α β
  have Eshift (t : ℕ) : u t = ∫ p,w (jointMove (t:ℤ) p) ∂finiteJoint n α β := by
    change (∫ p,(b ∘ compactMove (t:ℤ)) p ∂(finiteJoint n α β).map compactJoint)=_
    rw [integral_map compactJoint_continuous.measurable.aemeasurable
      (mb.comp (compactMove_cont t).measurable).aestronglyMeasurable]
    change (∫ p,w (realJoint (jointMove (t:ℤ) (compactJoint p))) ∂finiteJoint n α β) = _
    simp only [realJoint_move,realJoint_compactJoint]
  have hu (t : ℕ) : |u t|≤2*‖g‖*C := by
    rw [← Real.norm_eq_abs]
    simpa only [u,Measure.real_def,measure_univ,ENNReal.toReal_one,mul_one] using
      norm_integral_le_of_norm_le_const (μ:=compactNishimoriJoint n α β)
      (f:=fun p=>b (compactMove t p)) (Eventually.of_forall fun p=>by
        exact (Real.norm_eq_abs _).trans_le (bw (realJoint (compactMove (t:ℤ) p))))
  have HT : 0≤distanceVarianceTail α (r+1) := by
    simpa only [Finset.sum_empty] using distanceVarianceTail_bounds ha (r+1) ∅ (by simp)
  have Eε : 0≤ε := by unfold ε; positivity
  have Hgood (t : ℕ) (ht : d≤t) (ht' : t<n-d) : |u t|≤ε := by
    rw [Eshift]
    have siteBound (x : ℤ) (hx : x∈A∪B) : x.natAbs ≤ (A∪B).sup Int.natAbs :=
      Finset.le_sup (f:=Int.natAbs) hx
    have edgeBound (e : S) : e.val.val.1.natAbs+e.val.val.2.natAbs ≤
        S.sup (fun e=>e.val.1.natAbs+e.val.2.natAbs) := Finset.le_sup (f:=fun e : LineEdge=>e.val.1.natAbs+e.val.2.natAbs) e.property
    have hAb x (hx : x∈A) := siteBound x (Finset.mem_union_left _ hx)
    have hBb x (hx : x∈B) := siteBound x (Finset.mem_union_right _ hx)
    have ha' : ∀ i ∈ A, 0 ≤ i+(t:ℤ) ∧ i+(t:ℤ)<n := by
      intro i hi
      have H := hAb i hi
      unfold d conditionalMargin at ht ht'
      omega
    have hb' : ∀ i ∈ B, 0 ≤ i+(t:ℤ) ∧ i+(t:ℤ)<n := by
      intro i hi
      have H := hBb i hi
      unfold d conditionalMargin at ht ht'
      omega
    have hs₁ : ∀ e : S, 0≤e.val.val.1+(t:ℤ) ∧ e.val.val.1+(t:ℤ)<n := by
      intro e
      have H := edgeBound e
      unfold d conditionalMargin at ht ht'
      omega
    have hs₂ : ∀ e : S, 0≤e.val.val.2+(t:ℤ) ∧ e.val.val.2+(t:ℤ)<n := by
      intro e
      have H := edgeBound e
      unfold d conditionalMargin at ht ht'
      omega
    have hp : ∀ (i : A) (j : Fin (r+1)), 0 ≤ i.val+(j.val:ℤ)+1+t ∧ i.val+(j.val:ℤ)+1+t<n := by
      intro i j
      have H := hAb i i.property
      have K := j.isLt
      unfold d conditionalMargin at ht ht'
      omega
    have hm : ∀ (i : A) (j : Fin (r+1)), 0 ≤ i.val-(j.val:ℤ)-1+t ∧ i.val-(j.val:ℤ)-1+t<n := by
      intro i j
      have H := hAb i i.property
      have K := j.isLt
      unfold d conditionalMargin at ht ht'
      omega
    let z₁ (p : Joint) := jointTest S B g (jointMove (t:ℤ) p) * observedBlock A f (jointMove (t:ℤ) p)
    let z₂ (p : Joint) := jointTest S B g (jointMove (t:ℤ) p) * cutoffBlockExpected A β f r (jointMove (t:ℤ) p)
    have mG : Measurable (jointTest S B g ∘ jointMove (t:ℤ)) :=
      (jointTest_measurable S B g).comp (jointMove_continuous _).measurable
    have mF : Measurable (observedBlock A f ∘ jointMove (t:ℤ)) :=
      ((measurable_of_finite f).comp ((measurable_pi_lambda (A.restrict : InfiniteSpin → Spin A) fun i=>(measurable_pi_apply i.val)).comp
        measurable_snd)).comp (jointMove_continuous _).measurable
    have mC : Measurable (cutoffBlockExpected A β f r ∘ jointMove (t:ℤ)) :=
      (cutoffBlockExpected_measurable A β f r).comp (jointMove_continuous _).measurable
    have Ih₁ : Integrable z₁ (finiteJoint n α β) :=
      Integrable.of_bound (mG.mul mF).aestronglyMeasurable (‖g‖*C)
        (Eventually.of_forall fun p=>by
          simp only [z₁,Real.norm_eq_abs,abs_mul]
          exact mul_le_mul (jointTest_bound g _) (hf _) (abs_nonneg _) (norm_nonneg g))
    have Ih₂ : Integrable z₂ (finiteJoint n α β) :=
      Integrable.of_bound (mG.mul mC).aestronglyMeasurable (‖g‖*C)
        (Eventually.of_forall fun p=>by
          simp only [z₂,Real.norm_eq_abs,abs_mul]
          exact mul_le_mul (jointTest_bound g _)
            (blockExpected_abs β (infiniteInsideEnergy A (jointMove (t:ℤ) p).1)
              (fun i=>boundaryFieldCutoff A i.val (jointMove (t:ℤ) p) r) hf)
            (abs_nonneg _) (norm_nonneg g))
    change |∫ p,w (jointMove (t:ℤ) p) ∂finiteJoint n α β|≤_
    have H : (fun p : Joint=>w (jointMove (t:ℤ) p)) = z₁-z₂ := by
      funext p
      simp only [w,continuousResidual,z₁,z₂,Pi.sub_apply,mul_sub]
    rw [H]
    change |∫ p,z₁ p-z₂ p ∂finiteJoint n α β|≤_
    rw [integral_sub Ih₁ Ih₂]
    exact actual_shifted_box_conditional_error α β ha hb A B S t g f r hBA ha' hb' hs₁ hs₂ hp hm hC hδ hf
  have I (j : ℕ) : Integrable b ((compactNishimoriJoint n α β).map (compactMove j)) := by
    letI := Measure.isProbabilityMeasure_map (μ:=compactNishimoriJoint n α β) (compactMove_cont j).measurable.aemeasurable
    exact Integrable.of_bound mb.aestronglyMeasurable (2*‖g‖*C)
      (Eventually.of_forall fun p=>by exact (Real.norm_eq_abs _).trans_le (bw (realJoint p)))
  change |∫ p,b p ∂shiftedAverage (compactNishimoriJoint n α β) n|≤_
  rw [shiftedAverage,if_neg hn.ne',integral_smul_measure,
    integral_finset_sum_measure (fun j _=>I j),ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul]
  simp_rw [integral_map (compactMove_cont _).measurable.aemeasurable mb.aestronglyMeasurable]
  exact bulk_average_error hn hd Eε hu Hgood

#print axioms actual_shifted_average_conditional_error
end NishimoriCoexistence
