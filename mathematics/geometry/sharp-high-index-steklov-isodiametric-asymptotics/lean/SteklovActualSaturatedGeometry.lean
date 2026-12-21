import SteklovActualNonthinExclusion
import SteklovActualThinGeometryEventual
import SteklovActualHausdorffCollapse

/-!
Actual geometry of every saturated planar convex sequence. No thinness
assumption and no artificial positivity at index zero: an eventual
classical spectral complement along the sequence and the sharp ratio
limit imply all four literal geometric conclusions.
-/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace SharpSteklov
namespace DiameterAlignedBody

theorem actual_saturating_convex_geometry_of_classical_complement
    (K : ℕ → DiameterAlignedBody) (t : ℕ → ℝ)
    (hSpec : ∀ᶠ n : ℕ in atTop,(K n).ActualSteklovLowerComplement (t n) n)
    (hRate : Tendsto (fun n : ℕ => t n/(n:ℝ)) atTop (𝓝 (Real.pi/stripAlpha))) :
    Tendsto (fun n : ℕ => hausdorffDist (K n).carrier actualDiameterSegment) atTop (𝓝 0) ∧
    (∀ e : ℝ,0<e → e<1/2 → ∀ d : ℝ,0<d →
      ∀ᶠ n : ℕ in atTop,∀ x∈Icc e (1-e),|(n:ℝ)*(K n).width x-2*stripAlpha/Real.pi|<d) ∧
    Tendsto (fun n : ℕ => (n:ℝ)*(K n).actualMaximumWidth) atTop (𝓝 (2*stripAlpha/Real.pi)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)*((volume:Measure Plane) (K n).carrier).toReal)
      atTop (𝓝 (2*stripAlpha/Real.pi)) := by
  have hP : 0<Real.pi/stripAlpha := div_pos Real.pi_pos stripAlpha_positive
  have ht : ∀ᶠ n : ℕ in atTop,0<t n := by
    have hE := (tendsto_order.1 hRate).1 0 hP
    filter_upwards [hE,eventually_ge_atTop (1:ℕ)] with n hn hN
    have hnP : (0:ℝ)<n := Nat.cast_pos.mpr (zero_lt_one.trans_le hN)
    have h := (lt_div_iff₀ hnP).mp hn
    rwa [zero_mul] at h
  have hCap : ∀ᶠ n : ℕ in atTop,(K n).ActualTrialIndexCap (t n) n :=
    hSpec.mono fun n hn => (K n).actual_trial_index_cap_of_classical_complement hn
  have hThin := actual_sharp_ratio_limit_forces_thin K t ht hCap hRate
  exact ⟨(actual_convex_thin_iff_hausdorff_collapse K).mp hThin,
    actual_thin_convex_literally_scaled_geometry_of_eventual_index_cap K t ht hCap hThin hRate⟩

#print axioms actual_saturating_convex_geometry_of_classical_complement
end DiameterAlignedBody
end SharpSteklov
