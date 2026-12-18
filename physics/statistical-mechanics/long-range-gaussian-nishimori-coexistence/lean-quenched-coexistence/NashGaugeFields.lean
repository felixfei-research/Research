import NashCompactGauge
import NashExteriorFields
open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped ENNReal Topology BigOperators ProbabilityTheory
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

def realDisorder (K : LineEdge→EReal) : Disorder := fun e=>EReal.toReal (K e)

lemma realDisorder_measurable : Measurable realDisorder :=
  measurable_pi_lambda _ fun e=>(measurable_pi_apply e).ereal_toReal

lemma realGauge_measurable : Measurable realGauge := by
  apply measurable_pi_lambda; intro e
  have h₁ : Measurable (fun p : Joint=>sign (p.2 e.val.1)) :=
    (measurable_of_finite sign).comp ((measurable_pi_apply _).comp measurable_snd)
  have h₂ : Measurable (fun p : Joint=>sign (p.2 e.val.2)) :=
    (measurable_of_finite sign).comp ((measurable_pi_apply _).comp measurable_snd)
  have h₃ : Measurable (fun p : Joint=>p.1 e) := (measurable_pi_apply _).comp measurable_fst
  exact (h₁.mul h₂).mul h₃

@[simp] lemma realDisorder_unembed : realDisorder ∘ compactDisorder = id := by
  funext a e; simp [realDisorder,compactDisorder]

lemma realGauge_realJoint : realGauge ∘ realJoint = realDisorder ∘ compactGauge := by
  funext p e
  change pair p.2 e.val.1 e.val.2 * EReal.toReal (p.1 e) =
    EReal.toReal (if p.2 e.val.1=p.2 e.val.2 then p.1 e else -p.1 e)
  cases h₁ : p.2 e.val.1 <;> cases h₂ : p.2 e.val.2 <;>
    simp [h₁,h₂,pair,sign,EReal.toReal_neg]

def spinExteriorCutoff (i : ℤ) (p : Joint) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), (sign (p.2 (i+(j:ℤ)+1))*p.1 (positiveRay i j)+
     sign (p.2 (i-(j:ℤ)-1))*p.1 (negativeRay i j))

lemma spinExterior_gauge (i : ℤ) (p : Joint) (R : ℕ) :
    spinExteriorCutoff i p R = sign (p.2 i)*distanceCutoffSum i (realGauge p) R := by
  unfold spinExteriorCutoff distanceCutoffSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hs : sign (p.2 i)*sign (p.2 i)=1 := by rw [← pow_two,sign_sq]
  change sign (p.2 (i+(j:ℤ)+1))*p.1 (positiveRay i j) +
    sign (p.2 (i-(j:ℤ)-1))*p.1 (negativeRay i j) =
    sign (p.2 i)*(pair p.2 i (i+(j:ℤ)+1)*p.1 (positiveRay i j)+
      pair p.2 (i-(j:ℤ)-1) i *p.1 (negativeRay i j))
  unfold pair
  rw [mul_add]
  have a (u z : ℝ) : sign (p.2 i)*(sign (p.2 i)*u*z)=u*z := by
    calc
      _ = (sign (p.2 i)*sign (p.2 i))*(u*z) := by ring
      _ = _ := by rw [hs,one_mul]
  have b (u z : ℝ) : sign (p.2 i)*(u*sign (p.2 i)*z)=u*z := by
    rw [mul_comm u (sign (p.2 i)),a]
  rw [a,b]

lemma spinExterior_ae {P : Measure Joint} (α β : ℝ) (ha : 1<α)
    (hG : P.map realGauge=disorderLaw α β) :
    ∀ᵐ p ∂P, ∀ i : ℤ, ∃ x : ℝ,Tendsto (spinExteriorCutoff i p) atTop (𝓝 x) := by
  have H := gaussian_symmetric_fields_converge α β ha
  rw [← hG] at H
  have E := ae_of_ae_map realGauge_measurable.aemeasurable H
  filter_upwards [E] with p hp
  intro i
  obtain ⟨v,hv⟩ := hp i
  refine ⟨sign (p.2 i)*v,?_⟩
  change Tendsto (fun n=>spinExteriorCutoff i p n) atTop _
  simp_rw [spinExterior_gauge]
  exact hv.const_mul _

/-- The actual translated Gibbs-box limit has all Gaussian product gauge marginals,
strictly positive pair correlations and convergent symmetric-distance exterior fields. -/
theorem actual_stationary_limit_with_admissible_fields (α β : ℝ) (ha : 1<α) (hb : 0≤β)
    (ht : ∀ k,neededTailLog k≤β^2*edgeScale α k) :
    ∃ (P : Measure CompactJoint) (F : Ultrafilter ℕ), IsProbabilityMeasure P ∧ (F:Filter ℕ)≤atTop ∧
      (∀ f : CTest, Tendsto (fun k=>∫ p,f p
        ∂shiftedAverage (compactNishimoriJoint (length k) α β) (length k))
          (F:Filter ℕ) (𝓝 (∫ p,f p ∂P))) ∧
      let Q := P.map realJoint
      IsProbabilityMeasure Q ∧ MeasurePreserving (jointMove 1) Q Q ∧
      Q.map Prod.fst=disorderLaw α β ∧ Q.map realGauge=disorderLaw α β ∧
      (∀ i j : ℤ,(1/4:ℝ)≤∫ p,sign (p.2 i)*sign (p.2 j) ∂Q) ∧
      ∀ᵐ p ∂Q, ∀ i : ℤ, ∃ x : ℝ,Tendsto (spinExteriorCutoff i p) atTop (𝓝 x) := by
  obtain ⟨P,hP,hS,hD,F,hF,h⟩ := exists_actual_translated_limit α β
  letI := hP
  let Q := P.map realJoint
  have hQ : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map realJoint_measurable.aemeasurable
  have hmove : Measurable (jointMove 1 : Joint→Joint) := (jointMove_continuous 1).measurable
  have hQm : MeasurePreserving (jointMove 1) Q Q := by
    refine ⟨hmove,?_⟩
    change (P.map realJoint).map (jointMove 1) = P.map realJoint
    rw [Measure.map_map hmove realJoint_measurable]
    have E : (jointMove 1 : Joint→Joint) ∘ realJoint = realJoint ∘ compactMove 1 := rfl
    rw [E,← Measure.map_map realJoint_measurable (compactMove_cont _).measurable,hS.map_eq]
  have hQD : Q.map Prod.fst=disorderLaw α β := by
    change (P.map realJoint).map Prod.fst=_
    rw [Measure.map_map measurable_fst realJoint_measurable]
    have E : Prod.fst ∘ realJoint = realDisorder ∘ Prod.fst := rfl
    rw [E,← Measure.map_map realDisorder_measurable measurable_fst,hD,
      Measure.map_map realDisorder_measurable compactDisorder_continuous.measurable,realDisorder_unembed, Measure.map_id]
  have hQG : Q.map realGauge=disorderLaw α β := by
    change (P.map realJoint).map realGauge=_
    rw [Measure.map_map realGauge_measurable realJoint_measurable,realGauge_realJoint,
      ← Measure.map_map realDisorder_measurable compactGauge_continuous.measurable,
      actual_compact_limit_gauge_law α β hF h,
      Measure.map_map realDisorder_measurable compactDisorder_continuous.measurable,realDisorder_unembed, Measure.map_id]
  refine ⟨P,F,hP,hF,h,hQ,hQm,hQD,hQG,?_,spinExterior_ae α β ha hQG⟩
  intro i j
  have HH : Measurable (fun p : Joint=>sign (p.2 i)*sign (p.2 j)) :=
    ((measurable_of_finite sign).comp ((measurable_pi_apply i).comp measurable_snd)).mul
      ((measurable_of_finite sign).comp ((measurable_pi_apply j).comp measurable_snd))
  change _ ≤ ∫ p,sign (p.2 i)*sign (p.2 j) ∂P.map realJoint
  rw [integral_map realJoint_measurable.aemeasurable HH.aestronglyMeasurable]
  exact limit_all_pairs_positive α β (by linarith) hb ht hF h i j

#print axioms actual_stationary_limit_with_admissible_fields
end NishimoriCoexistence
