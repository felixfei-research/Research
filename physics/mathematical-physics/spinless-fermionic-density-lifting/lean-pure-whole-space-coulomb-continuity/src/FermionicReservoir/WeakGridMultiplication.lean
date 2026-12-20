import FermionicReservoir.GridLinePrimitive
import FermionicReservoir.ScalarPrimitiveProduct
import FermionicReservoir.WeakAxisFromPrimitives

/-!
# Actual weak multiplication by the cosine lattice cutoffs

Use the real measure-preserving coordinate chart, the true piecewise
cosine primitive and the polarized product rule for actual weak fibers.
The output is a literal smooth-compact weak derivative of the concrete
grid-multiplied amplitude. Neither grid differentiability at the corners
nor a supplied multiplier theorem is assumed.
-/

open Filter Set MeasureTheory
open scoped ContDiff

namespace FermionicReservoir

variable {d : ℕ}

noncomputable def actualGridAxisWeight (s : ℝ) (k : Fin (d+1) → ℤ) (i : Fin (d+1))
    (z : ℝ × (Fin d → ℝ)) : ℝ := gridWeight s k ((euclidAxisMeasurable i).symm z)

noncomputable def actualGridAxisDerivative (s : ℝ) (k : Fin (d+1) → ℤ) (i : Fin (d+1))
    (z : ℝ × (Fin d → ℝ)) : ℝ := gridPartial s k ((euclidAxisMeasurable i).symm z) i

private theorem axisChart_inverse_coordinate_line (i : Fin (d+1)) (y : Fin d → ℝ) (t : ℝ) :
    (euclidAxisMeasurable i).symm (t,y) =
      (euclidAxisMeasurable i).symm (0,y) + EuclideanSpace.single i t := by
  let E := euclidAxisMeasurable i
  let x := E.symm (0,y)
  have hx : E x = (0,y) := E.apply_symm_apply _
  apply E.injective
  change E (E.symm (t,y)) = E (x + EuclideanSpace.single i t)
  rw [E.apply_symm_apply]
  apply Prod.ext
  · have h0 : x i = 0 := by rw [← euclidAxisMeasurable_fst i x]; exact congrArg Prod.fst hx
    change t = (euclidAxisMeasurable i (x + EuclideanSpace.single i t)).1
    simp [euclidAxisMeasurable_fst, PiLp.add_apply, EuclideanSpace.single_apply, h0]
  · funext j
    have hy : x (i.succAbove j) = y j := by
      rw [← euclidAxisMeasurable_snd i x j]
      exact congrArg (fun p : ℝ × (Fin d → ℝ) => p.2 j) hx
    change y j = (euclidAxisMeasurable i (x + EuclideanSpace.single i t)).2 j
    simp [euclidAxisMeasurable_snd, PiLp.add_apply, EuclideanSpace.single_apply, Fin.succAbove_ne, hy]

theorem actualGridAxis_primitive {s : ℝ} (hs : 0 < s) (k : Fin (d+1) → ℤ)
    (i : Fin (d+1)) (y : Fin d → ℝ) (t : ℝ) :
    actualGridAxisWeight s k i (t,y) =
      actualGridAxisWeight s k i (0,y) +
        weakLocalPrimitive (fun r => actualGridAxisDerivative s k i (r,y)) t := by
  let x := (euclidAxisMeasurable i).symm (0,y)
  simp only [actualGridAxisWeight, axisChart_inverse_coordinate_line i y t]
  have hDer : (fun r => actualGridAxisDerivative s k i (r,y)) =
      actualGridLineSlope s k x i := by
    funext r
    simp only [actualGridAxisDerivative, axisChart_inverse_coordinate_line i y r,
      gridPartial_eq_actualGridLineSlope, x]
  rw [hDer]
  exact gridWeight_coordinate_line_primitive hs k x i t

private theorem norm_gridAxisWeight_le (s : ℝ) (k : Fin (d+1) → ℤ) (i : Fin (d+1))
    (z : ℝ × (Fin d → ℝ)) : |actualGridAxisWeight s k i z| ≤ 1 := by
  rw [actualGridAxisWeight, abs_of_nonneg (gridWeight_nonneg _ _ _)]
  unfold gridWeight
  exact Finset.prod_le_one (fun _ _ => cosineWindow_nonneg _) (fun _ _ => cosineWindow_le_one _)

private theorem integrable_sq_mul_bounded_real {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f a : X → ℝ} (hf : Measurable f) (ha : Measurable a)
    (hI : Integrable (fun x => a x^2) μ) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    Integrable (fun x => (f x*a x)^2) μ := by
  refine (hI.const_mul (B^2)).mono' ((hf.mul ha).pow_const 2).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by
    change ‖(f x*a x)^2‖ ≤ B^2*a x^2
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hB x) 2

private theorem integrable_sq_add_real {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f a : X → ℝ} (hf : Measurable f) (ha : Measurable a)
    (hfI : Integrable (fun x => f x^2) μ) (haI : Integrable (fun x => a x^2) μ) :
    Integrable (fun x => (f x+a x)^2) μ := by
  refine ((hfI.add haI).const_mul (2:ℝ)).mono' ((hf.add ha).pow_const 2).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by
    change ‖(f x+a x)^2‖ ≤ 2*(f x^2+a x^2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (f x-a x)]

private theorem locallyIntegrable_sq_real {a : ℝ → ℝ} (ha : Measurable a)
    (haI : Integrable (fun t => a t^2) volume) : LocallyIntegrable a volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  have hOne : IntegrableOn (fun _ : ℝ => (1:ℝ)) K volume :=
    integrableOn_const hK.measure_lt_top.ne
  apply (hOne.add haI.integrableOn).mono' ha.aestronglyMeasurable
  exact Eventually.of_forall fun t => by
    simp only [Pi.add_apply, Real.norm_eq_abs]
    nlinarith [sq_nonneg (|a t|-(1/2:ℝ)), sq_abs (a t)]

private theorem locallyIntegrable_bounded_real {f : ℝ → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ t, |f t| ≤ C) : LocallyIntegrable f volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  have hConst : IntegrableOn (fun _ : ℝ => C) K volume :=
    integrableOn_const hK.measure_lt_top.ne
  apply hConst.mono' hf.aestronglyMeasurable
  exact Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using hC t

/-- Genuine weak product rule with the exact actual lattice cutoff. -/
theorem actualGridAxis_weak_product {s : ℝ} (hs : 0 < s) (k : Fin (d+1) → ℤ)
    (i : Fin (d+1)) (u a : ℝ × (Fin d → ℝ) → ℝ)
    (huM : Measurable u) (haM : Measurable a)
    (huI : Integrable (fun z => u z^2) (AxisTensorVol (Fin d)))
    (haI : Integrable (fun z => a z^2) (AxisTensorVol (Fin d)))
    (hWeak : IsFirstAxisWeakDerivative u a) :
    Measurable (fun z => actualGridAxisWeight s k i z*a z+actualGridAxisDerivative s k i z*u z) ∧
    Integrable (fun z => (actualGridAxisWeight s k i z*a z+actualGridAxisDerivative s k i z*u z)^2)
      (AxisTensorVol (Fin d)) ∧
    IsFirstAxisWeakDerivative (fun z => actualGridAxisWeight s k i z*u z)
      (fun z => actualGridAxisWeight s k i z*a z+actualGridAxisDerivative s k i z*u z) := by
  let W := actualGridAxisWeight s k i
  let X := actualGridAxisDerivative s k i
  let U (z : ℝ × (Fin d → ℝ)) := W z*u z
  let A (z : ℝ × (Fin d → ℝ)) := W z*a z+X z*u z
  have hWM : Measurable W :=
    (gridWeight_continuous s k).measurable.comp (euclidAxisMeasurable i).symm.measurable
  have hXM : Measurable X :=
    (gridPartial_measurable s k i).comp (euclidAxisMeasurable i).symm.measurable
  have hWB (z : ℝ × (Fin d → ℝ)) : |W z| ≤ 1 := norm_gridAxisWeight_le s k i z
  have hXB (z : ℝ × (Fin d → ℝ)) : |X z| ≤ (Real.pi/2)/s :=
    gridPartial_abs_le hs k ((euclidAxisMeasurable i).symm z) i
  have hUI : Integrable (fun z => U z^2) (AxisTensorVol (Fin d)) :=
    integrable_sq_mul_bounded_real hWM huM huI hWB
  have hAI : Integrable (fun z => A z^2) (AxisTensorVol (Fin d)) :=
    integrable_sq_add_real (hWM.mul haM) (hXM.mul huM)
      (integrable_sq_mul_bounded_real hWM haM haI hWB)
      (integrable_sq_mul_bounded_real hXM huM huI hXB)
  have hAM : Measurable A := (hWM.mul haM).add (hXM.mul huM)
  refine ⟨hAM, hAI, firstAxisWeakDerivative_of_ae_localPrimitives U A (hWM.mul huM)
    hAM hUI hAI ?_⟩
  have hRep := weakFirstAxis_has_ae_fiber_primitive u a huM haM huI haI hWeak
  filter_upwards [hRep, haI.prod_left_ae] with y hy haya
  obtain ⟨C, hC⟩ := hy
  let q (t : ℝ) := a (t,y)
  let r (t : ℝ) := X (t,y)
  let B (t : ℝ) := weakLocalPrimitive q t+C
  let V (t : ℝ) := weakLocalPrimitive r t+W (0,y)
  let j (t : ℝ) := B t*r t+V t*q t
  have hq : LocallyIntegrable q volume :=
    locallyIntegrable_sq_real (haM.comp (measurable_id.prodMk measurable_const)) haya
  have hr : LocallyIntegrable r volume :=
    locallyIntegrable_bounded_real (hXM.comp (measurable_id.prodMk measurable_const))
      (fun t => hXB (t,y))
  have hV (t : ℝ) : V t = W (t,y) := by
    simpa only [V, r, W, X, add_comm] using (actualGridAxis_primitive hs k i y t).symm
  have hJ : j =ᵐ[volume] fun t => A (t,y) := by
    filter_upwards [hC] with t hBt
    change B t*r t+V t*q t = W (t,y)*a (t,y)+X (t,y)*u (t,y)
    have hBt' : u (t,y)=B t := hBt
    rw [hV t, hBt']
    change B t*X (t,y)+W (t,y)*a (t,y) = _
    ring
  have hJP (t : ℝ) : weakLocalPrimitive j t = weakLocalPrimitive (fun r => A (r,y)) t :=
    intervalIntegral.integral_congr_ae (hJ.mono (fun r hr _ => hr))
  refine ⟨C*W (0,y), ?_⟩
  filter_upwards [hC] with t hBt
  change W (t,y)*u (t,y) = weakLocalPrimitive (fun r => A (r,y)) t + C*W (0,y)
  have hBt' : u (t,y)=B t := hBt
  have hPV : B t*V t = C*W (0,y)+weakLocalPrimitive j t :=
    shiftedPrimitive_product_is_localPrimitive q r hq hr C (W (0,y)) t
  rw [hBt', ← hV t, ← hJP t, mul_comm (V t) (B t), hPV, add_comm]

end FermionicReservoir
