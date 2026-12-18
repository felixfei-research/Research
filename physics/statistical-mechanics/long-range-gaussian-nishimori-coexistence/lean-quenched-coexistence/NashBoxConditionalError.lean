import NashBoxConditionalIntegral
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

lemma outerBoxSpin_measurable {n : ℕ} (A : Finset (Fin n)) :
    Measurable (outerBoxSpin n A) :=
  measurable_pi_lambda _ fun j => (measurable_pi_apply (insideSite j.val)).comp measurable_snd

lemma actual_box_gap_integrable (n : ℕ) (α β : ℝ) (A : Finset (Fin n)) (i : A) (R : ℕ) :
    Integrable (fun p=>|boxField A (internalDisorder n p.1) (outerBoxSpin n A p) i -
      boxCutoffField A p R i|) (finiteJoint n α β) := by
  let S := boxFarIncident A i R
  let F : (LocalEdge n→ℝ)→ℝ := fun J=>|∑ e ∈ S,J e|
  have HM := finite_gauged_measure_actual n α β
  have HD := internalDisorder_actual n α β
  have E (e : LineEdge) : Integrable (fun J : Disorder=>J e) (disorderLaw α β) := by
    have I := (centeredEdge_memLp α β e).integrable (by norm_num)
    have Eq (J : Disorder) : J e = centeredEdge α β e J + β*lineVariance α e := by simp [centeredEdge]
    simp_rw [Eq]
    exact I.add (integrable_const _)
  have I : Integrable F (physicalLaw n α β) := by
    rw [← HD.map_eq]
    have hf : Measurable F := (Finset.measurable_sum S fun e _=>measurable_pi_apply e).abs
    apply (integrable_map_measure hf.aestronglyMeasurable HD.measurable.aemeasurable).2
    exact (integrable_finset_sum S fun e _=> E (internalEdge e)).abs
  rw [← HM.map_eq] at I
  have H := I.comp_measurable HM.measurable
  simp_rw [box_cutoff_gap_exact]
  change Integrable (fun p=>|∑ e ∈ S,gaugeBondTerm p e|) (finiteJoint n α β)
  simpa only [F,Function.comp_apply,boxGauge,observationsGauge,boxSpinProjection,internalDisorder,
    pair,edgeLeft,edgeRight,gaugeBondTerm,mul_comm] using H

lemma boxCutoffField_measurable {n : ℕ} (A : Finset (Fin n)) (R : ℕ) (i : A) :
    Measurable (fun p=>boxCutoffField A p R i) := by
  unfold boxCutoffField boxCrossTerm
  apply Finset.measurable_sum _; intro e _
  split
  · apply Measurable.add
    · split
      · exact ((measurable_pi_apply _).comp measurable_fst).mul
          ((measurable_of_finite sign).comp ((measurable_pi_apply _).comp measurable_snd))
      · exact measurable_const
    · split
      · exact ((measurable_pi_apply _).comp measurable_fst).mul
          ((measurable_of_finite sign).comp ((measurable_pi_apply _).comp measurable_snd))
      · exact measurable_const
  · exact measurable_const

set_option maxHeartbeats 400000 in
theorem actual_box_conditional_cutoff_weighted (n : ℕ) (α β : ℝ) (ha : 1<α) (hb : 0≤β)
    (A : Finset (Fin n)) (R : ℕ) (f : Spin A → ℝ) (g : Joint→ℝ)
    (hm : Measurable g) {C D δ : ℝ} (hC : 0≤C) (hD : 0≤D) (hδ : 0<δ)
    (hf : ∀ s, |f s|≤C) (hg : ∀ p, |g p|≤D) :
    let full (p : Joint) := fullBoxExpected A β (internalDisorder n p.1) (outerBoxSpin n A p) f
    let cut (p : Joint) := blockExpectation β (boxInnerEnergy A (internalDisorder n p.1))
      (boxCutoffField A p R) f
    |(∫ p,g p*full p ∂finiteJoint n α β) - ∫ p,g p*cut p ∂finiteJoint n α β| ≤
      D*(2*β*C)*(A.card : ℝ)*(δ+2*distanceVarianceTail α R*((4*δ)⁻¹+|β|)) := by
  dsimp only
  let M := finiteJoint n α β
  let u (p : Joint) := fullBoxExpected A β (internalDisorder n p.1) (outerBoxSpin n A p) f
  let v (p : Joint) := blockExpectation β (boxInnerEnergy A (internalDisorder n p.1))
    (boxCutoffField A p R) f
  let w (i : A) (p : Joint) := |boxField A (internalDisorder n p.1) (outerBoxSpin n A p) i -
      boxCutoffField A p R i|
  have MJ : Measurable (fun p : Joint=>internalDisorder n p.1) :=
    (internalDisorder_actual n α β).measurable.comp measurable_fst
  have hu : Measurable u := by
    let z (p : Joint) := (internalDisorder n p.1,outerBoxSpin n A p)
    change Measurable ((Function.uncurry (fun J w=>fullBoxExpected A β J w f)) ∘ z)
    exact (fullBoxExpected_measurable A β f).comp (MJ.prodMk (outerBoxSpin_measurable A))
  have Hv (s : Spin A) : Measurable (fun p : Joint =>
        Real.exp (β*(boxInnerEnergy A (internalDisorder n p.1) s+
          ∑ i : A, sign (s i)*boxCutoffField A p R i))) :=
    (((boxInnerEnergy_measurable A s).comp MJ).add
      (Finset.measurable_sum _ fun i _=>(boxCutoffField_measurable A R i).const_mul _)).const_mul β |>.exp
  have hv : Measurable v :=
    (Finset.measurable_sum _ fun s _=>(Hv s).mul_const (f s)).div (Finset.measurable_sum _ fun s _=>Hv s)
  have bu (p : Joint) : |u p|≤C := fullBoxExpected_abs A β _ _ hf
  have bv (p : Joint) : |v p|≤C := by
    unfold v blockExpectation
    exact probGibbsMean_abs (a:=fun s=>β*(boxInnerEnergy A (internalDisorder n p.1) s+
      ∑ i : A,sign (s i)*boxCutoffField A p R i)) hf
  have Ui : Integrable (fun p=>g p*u p) M :=
    Integrable.of_bound (hm.mul hu).aestronglyMeasurable (D*C)
      (Eventually.of_forall fun p=>by
        rw [Real.norm_eq_abs,abs_mul]
        exact mul_le_mul (hg p) (bu p) (abs_nonneg _) hD)
  have Vi : Integrable (fun p=>g p*v p) M :=
    Integrable.of_bound (hm.mul hv).aestronglyMeasurable (D*C)
      (Eventually.of_forall fun p=>by
        rw [Real.norm_eq_abs,abs_mul]
        exact mul_le_mul (hg p) (bv p) (abs_nonneg _) hD)
  have Wi (i : A) : Integrable (w i) M := actual_box_gap_integrable n α β A i R
  let K := D*(2*β*C)
  have hK : 0≤K := by dsimp [K]; positivity
  change |(∫ p,g p*u p ∂M) - ∫ p,g p*v p ∂M| ≤ _
  rw [← integral_sub Ui Vi]
  apply abs_integral_le_integral_abs.trans
  have HW : Integrable (fun p=>K*(∑ i : A,w i p)) M :=
    (integrable_finset_sum _ fun i _=>Wi i).const_mul K
  apply (integral_mono (Ui.sub Vi).abs HW (fun p=>?_)).trans
  · have HH := integral_finset_sum Finset.univ (fun i _=>Wi i)
    rw [integral_const_mul,HH]
    have HE := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>
      actual_finite_box_field_cutoff_error n α β ha A i R hδ)
    simpa only [K,M,w,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,← mul_assoc] using
      mul_le_mul_of_nonneg_left HE hK
  · change |g p * u p - g p * v p| ≤ _
    rw [← mul_sub,abs_mul]
    have H := actual_finite_field_lipschitz hb hC (boxInnerEnergy A (internalDisorder n p.1))
      f hf (boxField A (internalDisorder n p.1) (outerBoxSpin n A p)) (boxCutoffField A p R)
    exact (mul_le_mul (hg p) H (abs_nonneg _) hD).trans_eq (by dsimp [K]; ring)

#print axioms actual_box_conditional_cutoff_weighted
end NishimoriCoexistence
