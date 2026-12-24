import LiebActualHarrimanPositiveMassBounds

/-! The value and each changed-column gradient of the actual normalized
determinant converge strongly at positive mass. The bounded phase/rate,
measurability, and all product integrability conditions are derived,
using the literal marginal CDF and the literal differentiated orbital.
The physical marginal Sobolev representative and its strong convergence
are the remaining analytic input of this statement. -/
open Set Filter MeasureTheory Complex
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

theorem actual_harriman_phase_measurable
    {Y : Type*} [MeasurableSpace Y] (a : ℝ→ℝ) (m b : ℝ)
    (ha : Continuous a) (hI : Integrable (fun t=>(a t)^2)) :
    Measurable (fun x : ℝ×Y=>harrimanPhase a m b x.1) := by
  have hC : Continuous (harrimanCDF a m) := continuous_iff_continuousAt.mpr
    fun t=>(actual_harriman_CDF_derivative a m ha hI t).continuousAt
  have hP : Continuous (harrimanPhase a m b) := by
    unfold harrimanPhase
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul hC)).mul continuous_const)
  exact hP.measurable.comp measurable_fst

theorem actual_harriman_orbital_measurable_integrable
    {Y : Type*} [MeasurableSpace Y] (μ : Measure (ℝ×Y)) (a : ℝ→ℝ) (m : ℝ)
    (hm : 0<m) (ha : Continuous a) (hI : Integrable (fun t=>(a t)^2))
    (N : ℕ) (f : ℝ×Y→ℝ) (hf : Measurable f) (hfI : Integrable (fun x=>(f x)^2) μ)
    (k : Fin N) :
    Measurable (harrimanOrbital a m N f k) ∧
    Integrable (fun x=>‖harrimanOrbital a m N f k x‖^2) μ := by
  refine ⟨?_,?_⟩
  · unfold harrimanOrbital
    exact ((Complex.continuous_ofReal.measurable.comp (hf.div_const _)).mul
      (actual_harriman_phase_measurable a m _ ha hI))
  · simp_rw [actual_harriman_orbital_norm a m hm]
    exact hfI.div_const m

theorem actual_harriman_orbital_derivative_measurable_integrable
    {Y : Type*} [MeasurableSpace Y] (μ : Measure (ℝ×Y)) (a : ℝ→ℝ) (m K : ℝ)
    (hm : 0<m) (hK : 0≤K) (hRate : ∀ t,|(a t)^2/m|≤K)
    (ha : Continuous a) (hI : Integrable (fun t=>(a t)^2))
    (N : ℕ) (f df : ℝ×Y→ℝ) (hf : Measurable f) (hd : Measurable df)
    (hfI : Integrable (fun x=>(f x)^2) μ)
    (hdI : Integrable (fun x=>(df x)^2) μ) (k : Fin N) (v : ℝ) :
    Measurable (fun x=>harrimanOrbitalDerivative a m N f k x (df x) v) ∧
    Integrable (fun x=>‖harrimanOrbitalDerivative a m N f k x (df x) v‖^2) μ := by
  let C : ℝ := 2*Real.pi*((k:ℕ)-(N-1:ℝ)/2)
  have hM : Measurable (fun x=>harrimanOrbitalDerivative a m N f k x (df x) v) := by
    unfold harrimanOrbitalDerivative
    have hA : Measurable (fun x : ℝ×Y=>(a x.1)^2/m) :=
      (((ha.measurable.comp measurable_fst).pow_const 2).div_const m)
    have hB : Measurable (fun x : ℝ×Y=> f x/Real.sqrt m*C*((a x.1)^2/m)*v) :=
      ((((hf.div_const _).mul_const C).mul hA).mul_const v)
    simpa only [C,Function.comp_def,mul_assoc] using (((Complex.continuous_ofReal.measurable.comp (hd.div_const (Real.sqrt m))).add
      ((Complex.continuous_ofReal.measurable.comp hB).mul_const Complex.I)).mul
      (actual_harriman_phase_measurable (Y:=Y) a m ((k:ℕ)-(N-1:ℝ)/2) ha hI))
  refine ⟨hM,?_⟩
  apply (((hdI.add (hfI.const_mul (C^2*K^2*v^2))).div_const m)).mono' (hM.aestronglyMeasurable.norm.pow 2)
  filter_upwards [] with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  change ‖harrimanOrbitalDerivative a m N f k x (df x) v‖^2 ≤ ((df x)^2+C^2*K^2*v^2*(f x)^2)/m
  rw [actual_harriman_orbital_gradient_square a m hm]
  apply div_le_div_of_nonneg_right _ hm.le
  have hr : ((a x.1)^2/m)^2≤K^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hK).mpr (hRate x.1)
  have hx := mul_le_mul_of_nonneg_left hr (show 0≤(f x)^2*C^2*v^2 by positivity)
  change _ ≤ (df x)^2 + (C^2*K^2*v^2)*(f x)^2
  dsimp [C] at hx ⊢
  nlinarith only [hx]

theorem actual_normalized_harriman_positive_mass_strong
    {Y : Type*} [MeasurableSpace Y] (μ : Measure (ℝ×Y)) [SigmaFinite μ] (N : ℕ)
    (a da : ℕ→ℝ→ℝ) (a0 da0 : ℝ→ℝ)
    (ha : ∀ n,MemLp (a n) 2) (ha0 : MemLp a0 2)
    (hd : ∀ n,MemLp (da n) 2) (hd0 : MemLp da0 2)
    (hD : ∀ n t,HasDerivAt (a n) (da n t) t) (hD0 : ∀ t,HasDerivAt a0 (da0 t) t)
    (hS : Tendsto (fun n=>∫ t,(a n t-a0 t)^2) atTop (𝓝 0))
    (hSd : Tendsto (fun n=>∫ t,(da n t-da0 t)^2) atTop (𝓝 0))
    (m : ℕ→ℝ) (m0 : ℝ) (hm : ∀ n,0<m n) (hm0 : 0<m0)
    (hMass : ∀ n,(∫ t,(a n t)^2)=m n) (hMass0 : (∫ t,(a0 t)^2)=m0)
    (f df : ℕ→ℝ×Y→ℝ) (f0 df0 : ℝ×Y→ℝ)
    (hfM : ∀ n,Measurable (f n)) (hf0M : Measurable f0)
    (hdfM : ∀ n,Measurable (df n)) (hdf0M : Measurable df0)
    (hfI : ∀ n,Integrable (fun x=>(f n x)^2) μ) (hf0I : Integrable (fun x=>(f0 x)^2) μ)
    (hdfI : ∀ n,Integrable (fun x=>(df n x)^2) μ) (hdf0I : Integrable (fun x=>(df0 x)^2) μ)
    (hF : Tendsto (fun n=>∫ x,(f n x-f0 x)^2 ∂μ) atTop (𝓝 0))
    (hDF : Tendsto (fun n=>∫ x,(df n x-df0 x)^2 ∂μ) atTop (𝓝 0)) (v : ℝ) :
    Tendsto (fun l=>∫ x : Fin (N+1)→ℝ×Y,‖normalizedHarrimanSlater (a l) (m l) N (f l) x-
      normalizedHarrimanSlater a0 m0 N f0 x‖^2 ∂(Measure.pi (fun _=>μ))) atTop (𝓝 0) ∧
    (∀ i : Fin (N+1), Tendsto (fun l=>∫ x : Fin (N+1)→ℝ×Y,
      ‖normalizedHarrimanColumnDerivative (a l) (m l) N (f l) (df l) v i x-
      normalizedHarrimanColumnDerivative a0 m0 N f0 df0 v i x‖^2 ∂(Measure.pi (fun _=>μ))) atTop (𝓝 0)) := by
  obtain ⟨c,K,hc,hK,hc0,hcn,hR0,hRn,hmT,hCDF,hRateT⟩ :=
    actual_Harriman_positive_mass_bounds_and_limits a da a0 da0 ha ha0 hd hd0 hD hD0 hS hSd m m0 hm hm0 hMass hMass0
  have haC (n) : Continuous (a n) := continuous_iff_continuousAt.mpr fun t=>(hD n t).continuousAt
  have haC0 : Continuous a0 := continuous_iff_continuousAt.mpr fun t=>(hD0 t).continuousAt
  have hA (n) : Integrable (fun t=>(a n t)^2) :=
    (memLp_two_iff_integrable_sq (ha n).aestronglyMeasurable).mp (ha n)
  have hA0 : Integrable (fun t=>(a0 t)^2) :=
    (memLp_two_iff_integrable_sq ha0.aestronglyMeasurable).mp ha0
  have hDiff (n) : Integrable (fun x=>(f n x-f0 x)^2) μ := by
    have h := actual_L2_sq_sub_integrable μ (f n) f0 (hfM n).aestronglyMeasurable hf0M.aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs,sq_abs] using hfI n)
      (by simpa only [Real.norm_eq_abs,sq_abs] using hf0I)
    simpa only [Real.norm_eq_abs,sq_abs] using h
  have hDDiff (n) : Integrable (fun x=>(df n x-df0 x)^2) μ := by
    have h := actual_L2_sq_sub_integrable μ (df n) df0 (hdfM n).aestronglyMeasurable hdf0M.aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs,sq_abs] using hdfI n)
      (by simpa only [Real.norm_eq_abs,sq_abs] using hdf0I)
    simpa only [Real.norm_eq_abs,sq_abs] using h
  have hU (l) (k : Fin (N+1)) := actual_harriman_orbital_measurable_integrable μ (a l) (m l) (hm l)
    (haC l) (hA l) (N+1) (f l) (hfM l) (hfI l) k
  have hU0 (k : Fin (N+1)) := actual_harriman_orbital_measurable_integrable μ a0 m0 hm0
    haC0 hA0 (N+1) f0 hf0M hf0I k
  have hDU (l) (k : Fin (N+1)) := actual_harriman_orbital_derivative_measurable_integrable μ (a l) (m l) K (hm l)
    hK (hRn l) (haC l) (hA l) (N+1) (f l) (df l) (hfM l) (hdfM l) (hfI l) (hdfI l) k v
  have hDU0 (k : Fin (N+1)) := actual_harriman_orbital_derivative_measurable_integrable μ a0 m0 K hm0
    hK hR0 haC0 hA0 (N+1) f0 df0 hf0M hdf0M hf0I hdf0I k v
  have hVal (k : Fin (N+1)) := actual_harriman_orbital_value_continuity μ a a0 m m0 c hc hcn hc0 hmT
    haC haC0 hA hA0 hCDF f f0 (fun n=>(hfM n).aestronglyMeasurable) hf0M.aestronglyMeasurable hf0I hDiff hF (N+1) k
  have hDer (k : Fin (N+1)) := actual_harriman_orbital_derivative_continuity μ a a0 m m0 c K hc hK hcn hc0 hmT
    haC haC0 hA hA0 hCDF hRn hR0 hRateT f df f0 df0
    (fun n=>(hfM n).aestronglyMeasurable) hf0M.aestronglyMeasurable
    (fun n=>(hdfM n).aestronglyMeasurable) hdf0M.aestronglyMeasurable hfI hf0I hdfI hdf0I hDiff hDDiff hF hDF (N+1) k v
  refine ⟨actual_normalized_harriman_slater_strong μ N a a0 m m0 hmT f f0
    (fun l k=>(hU l k).1) (fun k=>(hU0 k).1)
    (fun l k=>(hU l k).2) (fun k=>(hU0 k).2) hVal,fun i=>?_⟩
  exact actual_normalized_harriman_column_strong μ N a a0 m m0 hmT f df f0 df0 v i
    (fun l k=>(hU l k).1) (fun k=>(hU0 k).1)
    (fun l k=>(hDU l k).1) (fun k=>(hDU0 k).1)
    (fun l k=>(hU l k).2) (fun k=>(hU0 k).2)
    (fun l k=>(hDU l k).2) (fun k=>(hDU0 k).2) hVal hDer

#print axioms actual_harriman_phase_measurable
#print axioms actual_harriman_orbital_measurable_integrable
#print axioms actual_harriman_orbital_derivative_measurable_integrable
#print axioms actual_normalized_harriman_positive_mass_strong
end
end LiebFiniteSpinSewing
