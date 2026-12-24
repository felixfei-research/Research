import IwaniecActualPeriodicSharpUpper
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! The literal bounded-measurable field version of the periodic estimate:
all scalar integrability and joint Mellin measurability are now derived
from bounded physical fields, rather than separately imposed. -/
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace IwaniecMartin
variable {E Q : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Q]

private theorem field_inner_measurable (X Y : Q→E) (hX : Measurable X) (hY : Measurable Y) :
    Measurable (fun q=>⟪X q,Y q⟫) := continuous_inner.measurable.comp (hX.prod_mk hY)

theorem literal_field_envelope_measurable (X Y : Q→E) (R : Q→ℝ)
    (hX : Measurable X) (hY : Measurable Y) (hR : Measurable R) :
    Measurable (fun q=>L (R q) (X q) (Y q)) := by
  have hs : Measurable (fun q=>s (X q) (Y q)) := (hX.add hY).norm
  have ht : Measurable (fun q=>t (X q) (Y q)) := (hX.sub hY).norm
  have hu : Measurable (fun q=>u (X q) (Y q)) := (hs.add ht).div_const _
  have hd : Measurable (fun q=>D (X q) (Y q)) := field_inner_measurable X Y hX hY
  have hf : Measurable (fun q=>F (R q) (X q) (Y q)) := (hR.mul hs).sub (hR.pow_const _)
  exact hd.ite (measurableSet_le hu hR) hf

theorem literal_field_kernel_measurable (p : ℝ) (X Y : Q→E)
    (hX : Measurable X) (hY : Measurable Y) :
    Measurable (fun z : ℝ×Q=>mellinKernel p z.1 (X z.2) (Y z.2)) := by
  have hx := hX.comp (measurable_snd : Measurable (Prod.snd : ℝ×Q→Q))
  have hy := hY.comp (measurable_snd : Measurable (Prod.snd : ℝ×Q→Q))
  have hR : Measurable (Prod.fst : ℝ×Q→ℝ) := measurable_fst
  have hL := literal_field_envelope_measurable (fun z : ℝ×Q=>X z.2) (fun z=>Y z.2) Prod.fst hx hy hR
  have hD : Measurable (fun z : ℝ×Q=>D (X z.2) (Y z.2)) := field_inner_measurable _ _ hx hy
  have hPow : Measurable (fun z : ℝ×Q=>z.1^(p-3)) := by fun_prop
  exact hPow.mul (hL.sub hD)

theorem bounded_inner_integrable (μ : Measure Q) [IsFiniteMeasure μ] (X Y : Q→E)
    (hX : Measurable X) (hY : Measurable Y) (A B : ℝ) (hA : 0≤A) (hB : 0≤B)
    (hXA : ∀ᵐ q ∂μ,‖X q‖≤A) (hYB : ∀ᵐ q ∂μ,‖Y q‖≤B) :
    Integrable (fun q=>⟪X q,Y q⟫) μ := by
  apply Integrable.of_bound (field_inner_measurable X Y hX hY).aestronglyMeasurable (A*B)
  filter_upwards [hXA,hYB] with q hx hy
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hx hy (norm_nonneg _) hA)

theorem literal_bounded_periodic_sharp_upper (μ : Measure Q) [IsProbabilityMeasure μ]
    (p M : ℝ) (hp : 2<p) (hM : 0≤M) (X Y : Q→E)
    (hX : Measurable X) (hY : Measurable Y)
    (hMean : (∫ q,X q+Y q ∂μ)=0)
    (hCap : ∀ q,u (X q) (Y q)≤M)
    (hD0 : (∫ q,D (X q) (Y q) ∂μ)=0)
    (projection : ∀ R,0<R→∃ Z : Q→E, Measurable Z ∧
      (∀ᵐ q ∂μ,‖Z q‖≤R) ∧ (∀ᵐ q ∂μ,‖Z q‖<R→Z q=X q) ∧
      (0≤∫ q,⟪Z q,X q-Z q⟫ ∂μ) ∧ ((∫ q,⟪Z q,Y q⟫ ∂μ)=0)) :
    (∫ q,‖X q+Y q‖^p ∂μ)^(1/p) ≤
      (p-1)*(∫ q,‖X q-Y q‖^p ∂μ)^(1/p) := by
  have hNX (q : Q) : ‖X q‖≤M := (norm_bounds _ _).2.trans (hCap q)
  have hNY (q : Q) : ‖Y q‖≤M := (norm_Y_le_u _ _).trans (hCap q)
  have hs : Measurable (fun q=>s (X q) (Y q)) := (hX.add hY).norm
  have ht : Measurable (fun q=>t (X q) (Y q)) := (hX.sub hY).norm
  have hsB (q : Q) : s (X q) (Y q)≤2*M := by unfold s; linarith only [norm_add_le (X q) (Y q),hNX q,hNY q]
  have htB (q : Q) : t (X q) (Y q)≤2*M := by unfold t; linarith only [norm_sub_le (X q) (Y q),hNX q,hNY q]
  have hs0 (q : Q) : 0≤s (X q) (Y q) := norm_nonneg _
  have ht0 (q : Q) : 0≤t (X q) (Y q) := norm_nonneg _
  have hNorm : Integrable (fun q=>‖X q+Y q‖) μ := by
    apply Integrable.of_bound hs.aestronglyMeasurable (2*M)
    exact Filter.Eventually.of_forall (fun q=>by rw [Real.norm_eq_abs,abs_of_nonneg (hs0 q)]; exact hsB q)
  have hD : Integrable (fun q=>D (X q) (Y q)) μ :=
    bounded_inner_integrable μ X Y hX hY M M hM hM (Filter.Eventually.of_forall hNX) (Filter.Eventually.of_forall hNY)
  have hL (R : ℝ) (hR : 0<R) : Integrable (fun q=>L R (X q) (Y q)) μ := by
    have hMe := literal_field_envelope_measurable X Y (fun _=>R) hX hY measurable_const
    apply Integrable.of_bound hMe.aestronglyMeasurable (M^2+2*M*R+R^2)
    filter_upwards [] with q
    rw [Real.norm_eq_abs]
    unfold L
    split_ifs
    · have he : |D (X q) (Y q)|≤M^2 := by
        unfold D
        exact (abs_real_inner_le_norm _ _).trans (by nlinarith only [mul_le_mul (hNX q) (hNY q) (norm_nonneg _) hM])
      nlinarith only [he,mul_nonneg hM hR.le,sq_nonneg R]
    · unfold F
      have he : |R*s (X q) (Y q)-R^2| ≤ R*s (X q) (Y q)+R^2 := by
        have h := abs_sub (R*s (X q) (Y q)) (R^2)
        have hR2 : 0≤R^2 := by positivity
        rw [abs_of_nonneg (mul_nonneg hR.le (hs0 q)),abs_of_nonneg hR2] at h
        exact h
      nlinarith only [he,mul_le_mul_of_nonneg_left (hsB q) hR.le,sq_nonneg M]
  have hS : Integrable (fun q=>(s (X q) (Y q))^p) μ := by
    have h : Measurable (fun q=>(s (X q) (Y q))^p) := by fun_prop
    apply Integrable.of_bound h.aestronglyMeasurable ((2*M)^p)
    exact Filter.Eventually.of_forall (fun q=>by rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (hs0 q) _)]; exact Real.rpow_le_rpow (hs0 q) (hsB q) (by linarith))
  have hT : Integrable (fun q=>(t (X q) (Y q))^p) μ := by
    have h : Measurable (fun q=>(t (X q) (Y q))^p) := by fun_prop
    apply Integrable.of_bound h.aestronglyMeasurable ((2*M)^p)
    exact Filter.Eventually.of_forall (fun q=>by rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (ht0 q) _)]; exact Real.rpow_le_rpow (ht0 q) (htB q) (by linarith))
  have hB : Integrable (fun q=>((p-1)*t (X q) (Y q)-s (X q) (Y q))*(s (X q) (Y q)+t (X q) (Y q))^(p-1)) μ := by
    have hA : Measurable (fun q=>(p-1)*t (X q) (Y q)-s (X q) (Y q)) := (measurable_const.mul ht).sub hs
    have hR : Measurable (fun q=>(s (X q) (Y q)+t (X q) (Y q))^(p-1)) := by fun_prop
    apply Integrable.of_bound (hA.mul hR).aestronglyMeasurable (((p-1)*2*M+2*M)*(4*M)^(p-1))
    filter_upwards [] with q
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg (add_nonneg (hs0 q) (ht0 q)) _)]
    have ha := abs_sub ((p-1)*t (X q) (Y q)) (s (X q) (Y q))
    rw [abs_of_nonneg (mul_nonneg (by linarith : 0≤p-1) (ht0 q)),abs_of_nonneg (hs0 q)] at ha
    have ha' : |(p-1)*t (X q) (Y q)-s (X q) (Y q)|≤(p-1)*2*M+2*M := by
      nlinarith only [ha,mul_le_mul_of_nonneg_left (htB q) (by linarith:0≤p-1),hsB q]
    have hr := Real.rpow_le_rpow (add_nonneg (hs0 q) (ht0 q)) (by linarith only [hsB q,htB q] : s (X q) (Y q)+t (X q) (Y q)≤4*M) (by linarith : 0≤p-1)
    exact mul_le_mul ha' hr (Real.rpow_nonneg (add_nonneg (hs0 q) (ht0 q)) _) (by exact add_nonneg (mul_nonneg (mul_nonneg (by linarith : 0≤p-1) (by norm_num)) hM) (mul_nonneg (by norm_num) hM))
  apply literal_periodic_upper_bound_from_contact μ p M hp hM X Y hMean hCap hNorm hD hD0 hL
    (literal_field_kernel_measurable p X Y hX hY).aestronglyMeasurable hS hT hB
  intro R hR
  obtain ⟨Z,hZ,hCapZ,hC,hA,hDZ⟩ := projection R hR
  have hZminus : ∀ᵐ q ∂μ,‖X q-Z q‖≤M+R := by
    filter_upwards [hCapZ] with q hz
    exact (norm_sub_le _ _).trans (add_le_add (hNX q) hz)
  refine ⟨Z,hCapZ,hC,hA,hDZ,?_,?_⟩
  · exact bounded_inner_integrable μ Z Y hZ hY R M hR.le hM hCapZ (Filter.Eventually.of_forall hNY)
  · exact bounded_inner_integrable μ Z (fun q=>X q-Z q) hZ (hX.sub hZ) R (M+R) hR.le (add_nonneg hM hR.le) hCapZ hZminus

#print axioms IwaniecMartin.literal_field_envelope_measurable
#print axioms IwaniecMartin.literal_field_kernel_measurable
#print axioms IwaniecMartin.bounded_inner_integrable
#print axioms IwaniecMartin.literal_bounded_periodic_sharp_upper
end IwaniecMartin
