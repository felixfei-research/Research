import FermionicReservoir.WeakAxisFiber
import Mathlib.MeasureTheory.Group.Prod

/-!
# A genuine positive coordinate increment bound from literal weak H¹

The recovered almost-everywhere line primitive is used to bound each
positive real shift by integration of its actual weak derivative along the
segment. An elementary variance calculation and a measure-preserving
product shear integrate the squared increment. No Sobolev extension or
strong approximant is assumed, and the endpoint is the exact square
difference for the real state. Positive shifts already suffice for
recovering a weak derivative from uniformly bounded quotients.
-/

open Set MeasureTheory Filter
namespace FermionicReservoir

private theorem interval_integral_sq_le {u v : ℝ} (huv : u < v)
    (a : ℝ → ℝ) (hI : IntervalIntegrable a volume u v)
    (hII : IntervalIntegrable (fun t => a t^2) volume u v) :
    (∫ t in u..v, a t)^2 ≤ (v-u) * ∫ t in u..v, a t^2 := by
  let J := ∫ t in u..v, a t
  let c := J/(v-u)
  have hL : 0 < v-u := sub_pos.mpr huv
  have hc : (v-u)*c = J := by
    unfold c
    field_simp [hL.ne'] <;> ring
  have hVar : 0 ≤ ∫ t in u..v, (a t-c)^2 :=
    intervalIntegral.integral_nonneg huv.le (fun t _ => sq_nonneg _)
  have hSq (t : ℝ) : (a t-c)^2 = (a t^2-(2*c)*a t)+c^2 := by ring
  simp_rw [hSq] at hVar
  rw [intervalIntegral.integral_add (hII.sub (hI.const_mul _))
      (intervalIntegrable_const (c := c^2)),
    intervalIntegral.integral_sub hII (hI.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hVar
  change 0 ≤ ((∫ t in u..v, a t^2)-(2*c)*J)+(v-u)*c^2 at hVar
  have he : (v-u)*(((∫ t in u..v, a t^2)-(2*c)*J)+(v-u)*c^2) =
      (v-u)*(∫ t in u..v, a t^2) - J^2 := by
    calc
      _ = (v-u)*(∫ t in u..v, a t^2) - 2*((v-u)*c)*J + ((v-u)*c)^2 := by ring
      _ = _ := by rw [hc]; ring
  exact sub_nonneg.mp (he ▸ mul_nonneg hL.le hVar)

private theorem sq_shift_integrability (u : ℝ → ℝ) (huM : Measurable u)
    (hu : Integrable (fun t => u t^2) volume) (h : ℝ) :
    Integrable (fun t => (u (t+h)-u t)^2) volume := by
  have hT : Integrable (fun t => u (t+h)^2) volume :=
    (measurePreserving_add_right (volume : Measure ℝ) h).integrable_comp_of_integrable hu
  have hM : Measurable (fun t => (u (t+h)-u t)^2) :=
    ((huM.comp (measurable_id.add_const h)).sub huM).pow_const 2
  apply ((hT.add hu).const_mul (2 : ℝ)).mono' hM.aestronglyMeasurable
  exact Eventually.of_forall fun t => by
    change ‖(u (t+h)-u t)^2‖ ≤ 2*(u (t+h)^2+u t^2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (u (t+h)+u t)]

private theorem shift_derivative_integral_equivalence (a : ℝ → ℝ)
    (ha : Integrable (fun t => a t^2) volume) (h : ℝ) (hh : 0 ≤ h) :
    Integrable (fun t => ∫ s in Ioc 0 h, a (t+s)^2) volume ∧
    (∫ t, ∫ s in Ioc 0 h, a (t+s)^2) = h * ∫ t, a t^2 := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 h)
  have hone : Integrable (fun _ : ℝ => (1 : ℝ)) μ := by
    refine integrableOn_const ?_ (by finiteness)
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hProdAux : Integrable (fun p : ℝ × ℝ => a p.1^2)
      ((volume : Measure ℝ).prod μ) := by
    simpa only [mul_one] using ha.mul_prod hone
  have hProd : Integrable (fun p : ℝ × ℝ => a (p.1+p.2)^2)
      ((volume : Measure ℝ).prod μ) :=
    (measurePreserving_add_prod (volume : Measure ℝ) μ).integrable_comp_of_integrable hProdAux
  refine ⟨hProd.integral_prod_left, ?_⟩
  calc
    _ = ∫ s, ∫ t, a (t+s)^2 ∂volume ∂μ :=
      (integral_prod _ hProd).symm.trans (integral_prod_symm _ hProd)
    _ = ∫ _s, (∫ t, a t^2 ∂volume) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun s =>
        (measurePreserving_add_right (volume : Measure ℝ) s).integral_comp
          (MeasurableEquiv.addRight s).measurableEmbedding (fun t => a t^2)
    _ = _ := by
      change (∫ _s in Ioc 0 h, (∫ t, a t^2 ∂volume)) = _
      rw [setIntegral_const, measureReal_def, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal hh, smul_eq_mul]

theorem localPrimitive_positive_shift_sq_le
    (u a : ℝ → ℝ) (huM : Measurable u)
    (huI : Integrable (fun t => u t^2) volume)
    (haI : Integrable (fun t => a t^2) volume) (haLoc : LocallyIntegrable a volume)
    (C : ℝ) (hu : u =ᵐ[volume] fun t => weakLocalPrimitive a t + C)
    {h : ℝ} (hh : 0 < h) :
    (∫ t, (u (t+h)-u t)^2) ≤ h^2 * ∫ t, a t^2 := by
  have hI (s t : ℝ) : IntervalIntegrable a volume s t := by
    rw [intervalIntegrable_iff]
    exact (haLoc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc
  have hShift := (measurePreserving_add_right (volume : Measure ℝ) h).quasiMeasurePreserving.ae_eq hu
  have hPt : ∀ᵐ t : ℝ ∂volume,
      (u (t+h)-u t)^2 ≤ h * ∫ s in Ioc 0 h, a (t+s)^2 := by
    filter_upwards [hu, hShift] with t ht hth
    have hInc : u (t+h)-u t = ∫ s in t..t+h, a s := by
      change u (t+h) = weakLocalPrimitive a (t+h) + C at hth
      change u t = weakLocalPrimitive a t+C at ht
      rw [hth, ht]
      unfold weakLocalPrimitive
      linarith [intervalIntegral.integral_add_adjacent_intervals (hI 0 t) (hI t (t+h))]
    have hLen : t < t+h := lt_add_of_pos_right t hh
    have hBt : (∫ s in t..t+h, a s)^2 ≤ ((t+h)-t)*∫ s in t..t+h, a s^2 :=
      interval_integral_sq_le hLen a (hI t (t+h)) haI.intervalIntegrable
    have hCh : (∫ s in t..t+h, a s^2) = ∫ s in Ioc 0 h, a (t+s)^2 := by
      calc
        _ = ∫ s in 0..h, a (s+t)^2 := by
          simpa only [zero_add, add_comm h t] using
            (intervalIntegral.integral_comp_add_right (a := 0) (b := h)
              (fun x => a x^2) t).symm
        _ = _ := by rw [intervalIntegral.integral_of_le hh.le]; simp only [add_comm]
    rw [hInc]
    rw [hCh, add_sub_cancel_left] at hBt
    exact hBt
  obtain ⟨hOuter, hOuterEq⟩ := shift_derivative_integral_equivalence a haI h hh.le
  calc
    _ ≤ ∫ t, h * ∫ s in Ioc 0 h, a (t+s)^2 :=
      integral_mono_ae (sq_shift_integrability u huM huI h) (hOuter.const_mul h) hPt
    _ = _ := by rw [integral_const_mul, hOuterEq, pow_two, mul_assoc]

variable {ι : Type*} [Fintype ι]

private theorem shift_firstAxis_sq_integrable (b : ℝ × (ι → ℝ) → ℝ)
    (hb : Measurable b) (hbI : Integrable (fun z => b z^2) (AxisTensorVol ι)) (h : ℝ) :
    Integrable (fun z => (b (z.1+h,z.2)-b z)^2) (AxisTensorVol ι) := by
  have hT := (measurePreserving_add_right (volume : Measure ℝ) h).prod
    (MeasurePreserving.id (volume : Measure (ι → ℝ)))
  have hBI : Integrable (fun z : ℝ × (ι → ℝ) => b (z.1+h,z.2)^2) (AxisTensorVol ι) :=
    hT.integrable_comp_of_integrable hbI
  have hM : Measurable (fun z : ℝ × (ι → ℝ) => (b (z.1+h,z.2)-b z)^2) :=
    ((hb.comp hT.measurable).sub hb).pow_const 2
  apply ((hBI.add hbI).const_mul (2:ℝ)).mono' hM.aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    change ‖(b (z.1+h,z.2)-b z)^2‖ ≤ 2*(b (z.1+h,z.2)^2+b z^2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (b (z.1+h,z.2)+b z)]

private theorem locIntegrable_of_sq_on_line {a : ℝ → ℝ} (ha : Measurable a)
    (haI : Integrable (fun t => a t ^ 2) volume) : LocallyIntegrable a volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  have hC : IntegrableOn (fun _ : ℝ => (1 : ℝ)) K volume :=
    integrableOn_const hK.measure_lt_top.ne
  apply (hC.add haI.integrableOn).mono' ha.aestronglyMeasurable
  exact Eventually.of_forall fun t => by
    simp only [Pi.add_apply, Real.norm_eq_abs]
    nlinarith [sq_nonneg (|a t| - (1/2:ℝ)), sq_abs (a t)]

/-- The actual coordinate-shift L² bound integrated over all transverse fibers. -/
theorem weakFirstAxis_positive_shift_sq_le (b a : ℝ × (ι → ℝ) → ℝ)
    (hb : Measurable b) (ha : Measurable a)
    (hbI : Integrable (fun z => b z^2) (AxisTensorVol ι))
    (haI : Integrable (fun z => a z^2) (AxisTensorVol ι))
    (hWeak : IsFirstAxisWeakDerivative b a) {h : ℝ} (hh : 0 < h) :
    (∫ z, (b (z.1+h,z.2)-b z)^2 ∂(AxisTensorVol ι)) ≤ h^2 * ∫ z, a z^2 ∂(AxisTensorVol ι) := by
  have hRep := weakFirstAxis_has_ae_fiber_primitive b a hb ha hbI haI hWeak
  have hFib : ∀ᵐ y : (ι → ℝ) ∂volume,
      (∫ t, (b (t+h,y)-b (t,y))^2) ≤ h^2 * ∫ t, a (t,y)^2 := by
    filter_upwards [hRep, hbI.prod_left_ae, haI.prod_left_ae] with y hy hb₂ ha₂
    obtain ⟨C, hC⟩ := hy
    exact localPrimitive_positive_shift_sq_le
      (fun t => b (t,y)) (fun t => a (t,y))
      (hb.comp (measurable_id.prodMk measurable_const)) hb₂ ha₂
      (locIntegrable_of_sq_on_line (ha.comp (measurable_id.prodMk measurable_const)) ha₂)
      C hC hh
  have hv := shift_firstAxis_sq_integrable b hb hbI h
  calc
    _ = ∫ y : (ι → ℝ), ∫ t, (b (t+h,y)-b (t,y))^2 := integral_prod_symm _ hv
    _ ≤ ∫ y : (ι → ℝ), h^2 * ∫ t, a (t,y)^2 :=
      integral_mono_ae hv.integral_prod_right (haI.integral_prod_right.const_mul _) hFib
    _ = h^2 * (∫ y : (ι → ℝ), ∫ t, a (t,y)^2) := integral_const_mul _ _
    _ = _ := congrArg (fun q : ℝ => h^2*q) (integral_prod_symm _ haI).symm

end FermionicReservoir
