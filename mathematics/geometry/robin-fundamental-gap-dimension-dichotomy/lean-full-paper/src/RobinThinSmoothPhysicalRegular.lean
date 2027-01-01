import RobinThinPhysicalDiameter
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology Pointwise ContDiff
namespace RobinFull
open RobinThin RobinSmoothing
set_option maxHeartbeats 850000
def thinSmoothDefining (k : ℕ) (D ε : ℝ) (n : ℕ) (z : Point (k+3)) : ℝ :=
  normalizedExpDefining k D ε n (thinCoordinates k z)
theorem thin_smooth_physical_regular (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) (n : ℕ) :
    (thinSmoothScale k D ε hD hε n).region.carrier={z | thinSmoothDefining k D ε n z<1} ∧
    ContDiff ℝ ⊤ (thinSmoothDefining k D ε n) ∧
    StrictConvex ℝ {z | thinSmoothDefining k D ε n z≤1} ∧
    (∀ z,thinSmoothDefining k D ε n z=1→ fderiv ℝ (thinSmoothDefining k D ε n) z ≠ 0) := by
  obtain ⟨he,hcd,hsc,hreg⟩:=normalized_smooth_regular_definition k hD hε n
  let s:=D/smoothedDiameter k D ε n
  have hs : 0<s:=div_pos hD (smoothed_diameter_positive k hD hε n)
  let T:=thinCoordinates k
  have hCD : ContDiff ℝ ⊤ (thinSmoothDefining k D ε n) :=
    hcd.comp (T.toContinuousLinearMap.contDiff)
  refine ⟨?_,hCD,hsc.linear_preimage T T.continuous_of_finiteDimensional (thin_coordinates_injective k),?_⟩
  · ext z
    change z∈s•thinRawSmoothSet k D ε n ↔ T z∈{x | normalizedExpDefining k D ε n x<1}
    rw [←he]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨T v,hv,by rw [map_smul]⟩
    · rintro ⟨v,hv,heq⟩
      refine ⟨s⁻¹•z,?_,?_⟩
      · change T (s⁻¹•z)∈approximant k D ε n
        rw [map_smul,←heq,smul_smul,inv_mul_cancel₀ hs.ne',one_smul]
        exact hv
      · change s • (s⁻¹•z)=z
        rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
  · intro z hz H
    have Hpos:=hreg (T z) hz
    have hF := (hCD.differentiable (by simp) z).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ=>t•z) z 1 := by simpa using (hasDerivAt_id (1:ℝ)).smul_const z
    have hzero : deriv (fun t : ℝ=>thinSmoothDefining k D ε n (t•z)) 1=0 := by
      have H' : HasDerivAt (fun t : ℝ=>thinSmoothDefining k D ε n (t•z)) 0 1 := by
        have HC' := hF.comp_hasDerivAt_of_eq (1:ℝ) hline (by simp)
        simpa [H,Function.comp_def] using HC'
      exact H'.deriv
    have heq : (fun t : ℝ=>thinSmoothDefining k D ε n (t•z)) =
        (fun t : ℝ=>normalizedExpDefining k D ε n (t•T z)) := by
      funext t
      unfold thinSmoothDefining
      rw [map_smul]
    rw [heq] at hzero
    linarith
#print axioms thin_smooth_physical_regular
end RobinFull
