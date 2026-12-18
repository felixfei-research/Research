import NashTranslatedConditional
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

lemma residual_weak (α β : ℝ) {P : Measure CompactJoint} [IsProbabilityMeasure P] {F : Ultrafilter ℕ}
    (hD : P.map Prod.fst=(disorderLaw α β).map compactDisorder)
    (h : ∀ f : CTest, Tendsto (fun k=>∫ p,f p
        ∂shiftedAverage (compactNishimoriJoint (length k) α β) (length k))
          (F:Filter ℕ) (𝓝 (∫ p,f p ∂P)))
    (A B : Finset ℤ) (S : Finset LineEdge) (g : RealBlockTest S B) (f : Spin A→ℝ)
    (r : ℕ) {C : ℝ} (hf : ∀ s, |f s|≤C) :
    Tendsto (fun k=>∫ p,continuousResidual A B S β g f r (realJoint p)
        ∂shiftedAverage (compactNishimoriJoint (length k) α β) (length k))
      (F:Filter ℕ) (𝓝 (∫ p,continuousResidual A B S β g f r (realJoint p) ∂P)) := by
  obtain ⟨U,V,q,Q⟩ := continuousResidual_as_real_cylinder A B S β g f r hf
  have H (p : CompactJoint) :
      continuousResidual A B S β g f r (realJoint p) = finiteRealTest U V q p :=
    Q (realJoint p)
  simp_rw [H]
  exact actual_translated_weak_real_cylinders α β hD h U V q

set_option maxHeartbeats 850000 in
theorem actual_joint_conditional_cylinders (α β : ℝ) (ha : 1<α) (hb : 0≤β)
    {P : Measure CompactJoint} [IsProbabilityMeasure P] {F : Ultrafilter ℕ} (hF : (F:Filter ℕ)≤atTop)
    (hD : P.map Prod.fst=(disorderLaw α β).map compactDisorder)
    (h : ∀ f : CTest, Tendsto (fun k=>∫ p,f p
        ∂shiftedAverage (compactNishimoriJoint (length k) α β) (length k))
          (F:Filter ℕ) (𝓝 (∫ p,f p ∂P)))
    (hG : (P.map realJoint).map realGauge=disorderLaw α β)
    (A B : Finset ℤ) (S : Finset LineEdge) (g : RealBlockTest S B) (f : Spin A→ℝ)
    (hBA : Disjoint B A) {C : ℝ} (hC : 0≤C) (hf : ∀ s, |f s|≤C) :
    (∫ p,jointTest S B g p * observedBlock A f p ∂P.map realJoint) =
      ∫ p,jointTest S B g p * infiniteBlockExpected A β f p ∂P.map realJoint := by
  let Q := P.map realJoint
  letI : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map realJoint_measurable.aemeasurable
  let ψ := jointTest S B g
  let I := ∫ p,ψ p * observedBlock A f p ∂Q
  let J (r : ℕ) := ∫ p,ψ p * cutoffBlockExpected A β f r p ∂Q
  let Jinf := ∫ p,ψ p * infiniteBlockExpected A β f p ∂Q
  let K := ‖g‖*(2*β*C)*(A.card:ℝ)
  have hm := jointTest_measurable S B g
  have mO : Measurable (observedBlock A f) :=
    ((measurable_of_finite f).comp (measurable_pi_lambda (A.restrict : InfiniteSpin→Spin A)
      fun i=>measurable_pi_apply i.val)).comp measurable_snd
  have Ii : Integrable (fun p=>ψ p*observedBlock A f p) Q :=
    Integrable.of_bound (hm.mul mO).aestronglyMeasurable (‖g‖*C)
      (Eventually.of_forall fun p=>by
        rw [Real.norm_eq_abs,abs_mul]
        exact mul_le_mul (jointTest_bound g p) (hf _) (abs_nonneg _) (norm_nonneg g))
  have Ji (r : ℕ) : Integrable (fun p=>ψ p*cutoffBlockExpected A β f r p) Q :=
    Integrable.of_bound (hm.mul (cutoffBlockExpected_measurable A β f r)).aestronglyMeasurable (‖g‖*C)
      (Eventually.of_forall fun p=>by
        rw [Real.norm_eq_abs,abs_mul]
        exact mul_le_mul (jointTest_bound g p)
          (blockExpected_abs β (infiniteInsideEnergy A p.1) (fun i=>boundaryFieldCutoff A i.val p r) hf)
          (abs_nonneg _) (norm_nonneg g))
  have E (r : ℕ) :
      (∫ p,continuousResidual A B S β g f r (realJoint p) ∂P)=I-J r := by
    rw [← integral_map realJoint_measurable.aemeasurable
      (continuousResidual_continuous A B S β g f r).measurable.aestronglyMeasurable]
    change (∫ p,continuousResidual A B S β g f r p ∂Q)=_
    simp only [continuousResidual,mul_sub]
    exact integral_sub Ii (Ji r)
  have HV (r : ℕ) (δ : ℝ) (hδ : 0<δ) :
      |I-J r|≤K*(δ+2*distanceVarianceTail α (r+1)*((4*δ)⁻¹+|β|)) := by
    let d := conditionalMargin A B S r
    let Δ := K*(δ+2*distanceVarianceTail α (r+1)*((4*δ)⁻¹+|β|))
    let b (k : ℕ) := ∫ p,continuousResidual A B S β g f r (realJoint p)
      ∂shiftedAverage (compactNishimoriJoint (length k) α β) (length k)
    have ht : Tendsto b (F:Filter ℕ) (𝓝 (I-J r)) := E r ▸ residual_weak α β hD h A B S g f r hf
    have tl : Tendsto (fun k => ((length k:ℕ):ℝ)⁻¹) (F:Filter ℕ) (𝓝 0) :=
      (tendsto_inverse_atTop_nhds_zero_nat.comp full_length_atTop).mono_left hF
    have tc : Tendsto (fun k => Δ+2*(d:ℝ)*(2*‖g‖*C)*(length k:ℝ)⁻¹)
        (F:Filter ℕ) (𝓝 Δ) := by simpa using (tl.const_mul (2*(d:ℝ)*(2*‖g‖*C))).const_add Δ
    apply le_of_tendsto_of_tendsto ht.abs tc
    filter_upwards [hF ((tendsto_atTop.mp full_length_atTop) (2*d))] with k hk
    exact actual_shifted_average_conditional_error (length k) α β ha hb A B S g f r hBA
      (length_pos k) hk hC hδ hf
  have TJ : Tendsto J atTop (𝓝 Jinf) :=
    actual_boundary_expected_weak α β ha hb hG A f hm (jointTest_bound g) (norm_nonneg g) hf
  have Hδ (δ : ℝ) (hδ : 0<δ) : |I-Jinf|≤K*δ := by
    have Ta : Tendsto (fun r=>|I-J r|) atTop (𝓝 |I-Jinf|) := (TJ.const_sub I).abs
    have Tb : Tendsto (fun r=>distanceVarianceTail α (r+1)) atTop (𝓝 0) :=
      (distanceVarianceTail_tendsto ha).comp (tendsto_add_atTop_nat 1)
    have Tδ : Tendsto (fun r=>K*(δ+2*distanceVarianceTail α (r+1)*((4*δ)⁻¹+|β|)))
        atTop (𝓝 (K*δ)) := by
      simpa using (((Tb.const_mul (2:ℝ)).mul_const ((4*δ)⁻¹+|β|)).const_add δ).const_mul K
    exact le_of_tendsto_of_tendsto' Ta Tδ (fun r=>HV r δ hδ)
  have HZ : |I-Jinf|≤0 := by
    apply le_of_tendsto_of_tendsto' (show Tendsto (fun _ : ℕ=>|I-Jinf|) atTop (𝓝 |I-Jinf|) from tendsto_const_nhds)
      (show Tendsto (fun k : ℕ=>K*((k+1:ℕ):ℝ)⁻¹) atTop (𝓝 0) from by
        simpa using (tendsto_inverse_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).const_mul K)
    intro k
    exact Hδ _ (by positivity)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm HZ (abs_nonneg _)))

#print axioms actual_joint_conditional_cylinders
end NishimoriCoexistence
