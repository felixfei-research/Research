import FermionicReservoir.WeakAxisTranslation
import FermionicCompactness.WeakEnergyClosedUnderActualL2
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Local reflection cost from a genuine first-coordinate weak derivative

This proof gives the reflection estimate on the same interval on which the
gradient is charged. It does not assume oddness of individual coordinate
slices. The later full pair reflection uses finite coordinate telescoping,
then uses the actual antisymmetry of the physical pair.
-/
open MeasureTheory Filter Set
namespace FermionicRecovery
set_option maxHeartbeats 850000

theorem actual_real_volume_reflect :
    MeasurePreserving (fun t : ℝ => -t) (volume : Measure ℝ) volume := by
  refine ⟨measurable_neg, ?_⟩
  simpa only [neg_mul,one_mul,inv_neg,inv_one,abs_neg,abs_one,ENNReal.ofReal_one,one_smul] using
    Real.map_volume_mul_left (a := (-1:ℝ)) (by norm_num)

private theorem interval_derivative_cs {a : ℝ → ℝ} (ha : LocallyIntegrable a volume)
    (ha₂ : Integrable (fun t => a t^2) volume) {u v : ℝ} (huv : u < v) :
    (∫ t in u..v, a t)^2 ≤ (v-u) * ∫ t in u..v, a t^2 := by
  let I := Ioc u v
  let μ := (volume : Measure ℝ).restrict I
  have hI : Integrable a μ := (ha.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hA := (memLp_two_iff_integrable_sq hI.aestronglyMeasurable).mpr
    (ha₂.integrableOn : Integrable (fun t => a t^2) μ)
  have hC : Integrable (fun _ : ℝ => (1 : ℝ)^2) μ := by
    simp only [one_pow]
    exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hOne : MemLp (fun _ : ℝ => (1 : ℝ)) 2 μ :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_const).mpr hC
  have hLen₀ : 0 ≤ v-u := sub_nonneg.mpr huv.le
  have hLen : (∫ _ : ℝ, (1 : ℝ)^2 ∂μ) = v-u := by
    change (∫ _ : ℝ in I, (1 : ℝ)^2) = v-u
    rw [setIntegral_const, measureReal_def]
    simp [I, Real.volume_Ioc, ENNReal.toReal_ofReal hLen₀, smul_eq_mul]
  have hEnergy₀ : 0 ≤ ∫ t, a t^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hPair := FermionicCompactness.actual_realLp_pairing_abs_le a (fun _ => (1 : ℝ)) hA hOne
  simp only [one_mul, hLen] at hPair
  have hSq := (sq_le_sq₀ (abs_nonneg (∫ t, a t ∂μ))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr hPair
  rw [sq_abs, mul_pow, Real.sq_sqrt hEnergy₀, Real.sq_sqrt hLen₀] at hSq
  rw [intervalIntegral.integral_of_le huv.le, intervalIntegral.integral_of_le huv.le]
  exact hSq.trans_eq (mul_comm _ _)

private theorem local_sq_implies_locallyIntegrable {a : ℝ → ℝ}
    (haM : Measurable a) (ha₂ : Integrable (fun t => a t^2) volume) :
    LocallyIntegrable a volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  have hOne : IntegrableOn (fun _ : ℝ => (1 : ℝ)) K volume :=
    integrableOn_const hK.measure_lt_top.ne
  apply (hOne.add ha₂.integrableOn).mono' haM.aestronglyMeasurable
  exact Eventually.of_forall fun t => by
    change |a t| ≤ 1+a t^2
    nlinarith only [sq_nonneg (|a t|-(1/2:ℝ)), sq_abs (a t)]

private theorem reflection_bound_of_actual_line_primitive
    (b a : ℝ → ℝ) (hb : Measurable b) (ha : Measurable a)
    (hb₂ : Integrable (fun t => b t^2) volume)
    (ha₂ : Integrable (fun t => a t^2) volume) (C : ℝ)
    (hRep : b =ᵐ[volume] fun t => FermionicReservoir.weakLocalPrimitive a t + C)
    {s : ℝ} (hs : 0 ≤ s) :
    (∫ t in Icc (-s) s, (b t-b (-t))^2) ≤
      4*s^2 * ∫ t in Icc (-s) s, a t^2 := by
  let I := Icc (-s) s
  let E : ℝ := ∫ t in I, a t^2
  have hE : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
  have haL := local_sq_implies_locallyIntegrable ha ha₂
  have intA (x y : ℝ) : IntervalIntegrable a volume x y := by
    rw [intervalIntegrable_iff]
    exact (haL.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc
  have hPatch (u v : ℝ) (hu : -s ≤ u) (hv : v ≤ s) (huv : u ≤ v) :
      (∫ t in u..v, a t)^2 ≤ (2*s)*E := by
    by_cases heq : u = v
    · subst v
      simpa only [intervalIntegral.integral_same, zero_pow (by decide : 2 ≠ 0)] using
        mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hs) hE
    have hlt := lt_of_le_of_ne huv heq
    have hSmall₀ : 0 ≤ ∫ t in u..v, a t^2 :=
      intervalIntegral.integral_nonneg huv (fun _ _ => sq_nonneg _)
    have hSmall : (∫ t in u..v, a t^2) ≤ E := by
      rw [intervalIntegral.integral_of_le huv]
      refine setIntegral_mono_set ha₂.integrableOn (Eventually.of_forall fun _ => sq_nonneg _) ?_
      exact Eventually.of_forall fun x hx => ⟨hu.trans hx.1.le,hx.2.trans hv⟩
    exact (interval_derivative_cs haL ha₂ hlt).trans
      (mul_le_mul (by linarith only [hu,hv]) hSmall hSmall₀
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hs))
  have hMinus : MeasurePreserving (fun t : ℝ => -t) (volume : Measure ℝ) volume :=
    actual_real_volume_reflect
  have hRep' := hMinus.quasiMeasurePreserving.ae_eq hRep
  have hPoint : ∀ᵐ t ∂(volume : Measure ℝ).restrict I, (b t-b (-t))^2 ≤ (2*s)*E := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hRep, ae_restrict_of_ae hRep'] with t ht hT hR
    have hStart : -s ≤ t := ht.1
    have hStop : t ≤ s := ht.2
    have hShift : b t-b (-t) = ∫ x in (-t)..t, a x := by
      change b t = FermionicReservoir.weakLocalPrimitive a t+C at hT
      change b (-t) = FermionicReservoir.weakLocalPrimitive a (-t)+C at hR
      rw [hT,hR]
      unfold FermionicReservoir.weakLocalPrimitive
      linarith only [intervalIntegral.integral_add_adjacent_intervals (intA 0 (-t)) (intA (-t) t)]
    rw [hShift]
    by_cases ht0 : 0 ≤ t
    · exact hPatch (-t) t (by linarith only [hStop]) hStop (by linarith only [ht0])
    · have htNeg : t < 0 := lt_of_not_ge ht0
      rw [intervalIntegral.integral_symm t (-t), neg_sq]
      exact hPatch t (-t) hStart (by linarith only [hStart]) (by linarith only [htNeg])
  have hm : Measurable (fun t : ℝ => (b t-b (-t))^2) :=
    (hb.sub (hb.comp hMinus.measurable)).pow_const 2
  have hR₂ := hMinus.integrable_comp_of_integrable hb₂
  have hDiff : Integrable (fun t : ℝ => (b t-b (-t))^2) volume := by
    apply ((hb₂.add hR₂).const_mul (2:ℝ)).mono' hm.aestronglyMeasurable
    exact Eventually.of_forall fun t => by
      change ‖(b t-b (-t))^2‖ ≤ 2*(b t^2+b (-t)^2)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith only [sq_nonneg (b t+b (-t))]
  have hConst : IntegrableOn (fun _ : ℝ => (2*s)*E) I volume :=
    integrableOn_const (by unfold I; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  calc
    _ ≤ ∫ _t in I, (2*s)*E := integral_mono_ae hDiff.integrableOn hConst hPoint
    _ = _ := by
      change (∫ _t in Icc (-s) s, (2*s)*E) = 4*s^2*E
      rw [setIntegral_const, measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith only [hs]), smul_eq_mul]
      ring

/-- The actual weak-coordinate input itself supplies the a.e. reflection
estimate on each transverse fiber; the derivative is charged on the same
interval. -/
theorem genuine_weak_first_axis_local_reflection
    {ι : Type*} [Fintype ι]
    (b a : ℝ × (ι → ℝ) → ℝ) (hb : Measurable b) (ha : Measurable a)
    (hb₂ : Integrable (fun z => b z^2) (FermionicReservoir.AxisTensorVol ι))
    (ha₂ : Integrable (fun z => a z^2) (FermionicReservoir.AxisTensorVol ι))
    (hW : FermionicReservoir.IsFirstAxisWeakDerivative b a) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ y : (ι → ℝ) ∂volume,
      (∫ t in Icc (-s) s, (b (t,y)-b (-t,y))^2) ≤
        4*s^2 * ∫ t in Icc (-s) s, a (t,y)^2 := by
  have hLine := FermionicReservoir.weakFirstAxis_has_ae_fiber_primitive b a hb ha hb₂ ha₂ hW
  filter_upwards [hLine,hb₂.prod_left_ae,ha₂.prod_left_ae] with y hR hB hA
  obtain ⟨C,hC⟩ := hR
  exact reflection_bound_of_actual_line_primitive (fun t => b (t,y)) (fun t => a (t,y))
    (hb.comp (measurable_id.prodMk measurable_const)) (ha.comp (measurable_id.prodMk measurable_const))
    hB hA C hC hs

end FermionicRecovery
