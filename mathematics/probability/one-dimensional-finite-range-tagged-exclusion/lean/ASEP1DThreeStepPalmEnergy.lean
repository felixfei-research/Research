import ASEP1DTaggedArrowPalmPermutation
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem linePermutation_measurable (e:ℤ≃ℤ):Measurable (fun η:ℤ→Bool=>η∘e):=measurable_pi_lambda _ fun _=>measurable_pi_apply _
theorem linePermutation_restrictIntegral_le (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (E:Set (ℤ→Bool)) (e:ℤ≃ℤ)
    (d:(ℤ→Bool)→ℝ) (hd:Measurable d) (h0:∀η,0≤d η) (C:ℝ) (hC:∀η,d η≤C):
    (∫η in E,d (η∘e) ∂palmMeasure ρ hρ hρ1)≤∫η,d η ∂palmMeasure ρ hρ hρ1:=by
  let μ:=palmMeasure ρ hρ hρ1
  haveI:IsProbabilityMeasure μ:=by unfold μ;infer_instance
  have he:=linePermutation_measurable e
  have hI:Integrable (fun η=>d (η∘e)) μ:=Integrable.of_bound (hd.comp he).stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall fun η=>by rw [Real.norm_eq_abs,abs_of_nonneg (h0 _)];exact hC _)
  have H:=integral_mono_measure (μ:=μ.restrict E) (ν:=μ) Measure.restrict_le_self (Eventually.of_forall fun η=>h0 (η∘e)) hI
  have hE:(∫η,d (η∘e) ∂μ)=∫η,d η ∂μ:=by
    rw [←integral_map he.aemeasurable hd.aestronglyMeasurable,linePermutation_preservesPalm ρ hρ hρ1 e]
  exact H.trans_eq hE
theorem threeStepPalmEnergy_bound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (E:Set (ℤ→Bool)) (hE:MeasurableSet E) (e1 e2:ℤ≃ℤ)
    (f d1 d2 d3:(ℤ→Bool)→ℝ) (hf:Measurable f) (hd1:Measurable d1) (hd2:Measurable d2) (hd3:Measurable d3)
    (h0f:∀η,0≤f η) (h01:∀η,0≤d1 η) (h02:∀η,0≤d2 η) (h03:∀η,0≤d3 η)
    (C:ℝ) (hCf:∀η,f η≤C) (hC1:∀η,d1 η≤C) (hC2:∀η,d2 η≤C) (hC3:∀η,d3 η≤C)
    (h:∀η∈E,f η≤3*(d1 η+d2 (η∘e1)+d3 (η∘e2))):
    (∫η in E,f η ∂palmMeasure ρ hρ hρ1)≤
      3*((∫η,d1 η ∂palmMeasure ρ hρ hρ1)+(∫η,d2 η ∂palmMeasure ρ hρ hρ1)+(∫η,d3 η ∂palmMeasure ρ hρ hρ1)):=by
  let μ:=palmMeasure ρ hρ hρ1
  haveI:IsProbabilityMeasure μ:=by unfold μ;infer_instance
  have hI(d:(ℤ→Bool)→ℝ)(hd:Measurable d)(h0:∀η,0≤d η)(hC:∀η,d η≤C):Integrable d μ:=
    Integrable.of_bound hd.stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall fun η=>by rw [Real.norm_eq_abs,abs_of_nonneg (h0 η)];exact hC η)
  have hIf:=hI f hf h0f hCf
  have hi1:=hI d1 hd1 h01 hC1
  have hi2:=hI (fun η=>d2 (η∘e1)) (hd2.comp (linePermutation_measurable e1)) (fun η=>h02 _) (fun η=>hC2 _)
  have hi3:=hI (fun η=>d3 (η∘e2)) (hd3.comp (linePermutation_measurable e2)) (fun η=>h03 _) (fun η=>hC3 _)
  have H:(∫η in E,f η ∂μ)≤∫η in E,3*(d1 η+d2 (η∘e1)+d3 (η∘e2)) ∂μ:=by
    apply integral_mono_ae hIf.integrableOn (((hi1.add hi2).add hi3).const_mul 3).integrableOn
    exact (ae_restrict_iff' hE).mpr (Eventually.of_forall h)
  rw [integral_const_mul] at H
  change (∫η in E,f η ∂μ)≤3*(∫η in E,(d1+(fun η=>d2 (η∘e1))) η+d3 (η∘e2) ∂μ) at H
  rw [integral_add (hi1.add hi2).integrableOn hi3.integrableOn] at H
  simp only [Pi.add_apply] at H
  rw [integral_add hi1.integrableOn hi2.integrableOn] at H
  have H1:=integral_mono_measure (μ:=μ.restrict E) (ν:=μ) Measure.restrict_le_self (Eventually.of_forall h01) hi1
  have H2:=linePermutation_restrictIntegral_le ρ hρ hρ1 E e1 d2 hd2 h02 C hC2
  have H3:=linePermutation_restrictIntegral_le ρ hρ hρ1 E e2 d3 hd3 h03 C hC3
  linarith
#print axioms linePermutation_measurable
#print axioms linePermutation_restrictIntegral_le
#print axioms threeStepPalmEnergy_bound
end
end ASEP1D
