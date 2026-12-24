import LiebActualHarrimanACBounds

/-! The actual normalized Harriman determinant and differentiated columns
at positive mass, now under literal AC interval representatives. No
classical everywhere-differentiability requirement remains. The full
weak Sobolev identification of the onebody and determinant gradients
from physical domains is kept as a separate analytic issue. -/
open Set Filter MeasureTheory Complex
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

theorem actual_normalized_harriman_AC_positive_mass_strong
    {Y : Type*} [MeasurableSpace Y] (μ : Measure (ℝ×Y)) [SigmaFinite μ] (N : ℕ)
    (a da : ℕ→ℝ→ℝ) (a0 da0 : ℝ→ℝ)
    (ha : ∀ n,MemLp (a n) 2) (ha0 : MemLp a0 2)
    (hd : ∀ n,MemLp (da n) 2) (hd0 : MemLp da0 2)
    (hRep : ∀ n,HasACIntervalRepresentation (a n) (da n)) (hRep0 : HasACIntervalRepresentation a0 da0)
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
    actual_Harriman_AC_positive_mass_bounds_and_limits a da a0 da0 ha ha0 hd hd0 hRep hRep0 hS hSd m m0 hm hm0 hMass hMass0
  have haC (n) : Continuous (a n) := actual_AC_interval_representation_continuous (a n) (da n) (hd n) (hRep n)
  have haC0 : Continuous a0 := actual_AC_interval_representation_continuous a0 da0 hd0 hRep0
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

#print axioms actual_normalized_harriman_AC_positive_mass_strong
end
end LiebFiniteSpinSewing
