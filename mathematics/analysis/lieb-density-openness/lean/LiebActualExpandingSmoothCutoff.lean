import LiebActualWeakMollifierDerivative

/-! The previously verified actual compact spatial cutoff, now
expanded to infinity. Its values converge to one and all Cartesian
jets vanish, using the earlier actual C/R derivative bound. -/
set_option maxHeartbeats 1200000
noncomputable section
open MeasureTheory Filter Set Topology Metric ContinuousLinearMap Function
open scoped ENNReal ContDiff Convolution Pointwise RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {N d:ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

theorem actual_expanding_spatial_cutoff_tendsto (R:ℕ→ℝ)
    (hInv:Tendsto (fun n=>(R n)⁻¹) atTop (𝓝 0)) (x:X) :
    Tendsto (fun n=>actualSpatialCutoff (R n) x) atTop (𝓝 1) := by
  have hS:Tendsto (fun n=>(R n)⁻¹ • x) atTop (𝓝 (0:X)):=by simpa using hInv.smul (tendsto_const_nhds (x:=x))
  have h1:actualSpatialCutoff (N:=N) (d:=d) 1 0=1:=by
    unfold actualSpatialCutoff
    apply Finset.prod_eq_one
    intro i _
    exact actual_lattice_bump_properties.2.1 _ (by simp)
  have h: Tendsto (fun n=>actualSpatialCutoff 1 ((R n)⁻¹ • x)) atTop (𝓝 (actualSpatialCutoff 1 (0:X))) :=
    ((actual_spatial_cutoff_smooth (N:=N) (d:=d) 1).continuous.tendsto (0:X)).comp hS
  rw [h1] at h
  simpa only [←actual_spatial_cutoff_scaled] using h

theorem actual_expanding_spatial_cutoff_jet_tendsto (R:ℕ→ℝ) (hR:∀ n,0<R n)
    (hInv:Tendsto (fun n=>(R n)⁻¹) atTop (𝓝 0)) (i:I) (x:X) :
    Tendsto (fun n=>actualSpatialCutoffJet (R n) i x) atTop (𝓝 0) := by
  obtain ⟨C,hC,hBound⟩:=actual_spatial_cutoff_jet_bound (N:=N) (d:=d)
  have hT:Tendsto (fun n=>C/R n) atTop (𝓝 0):=by simpa only [div_eq_mul_inv,mul_zero] using hInv.const_mul C
  have hn:Tendsto (fun n=>-(C/R n)) atTop (𝓝 0):=by simpa only [neg_zero] using hT.neg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hn hT
    (fun n=>neg_le_of_abs_le (by simpa only [Real.norm_eq_abs] using hBound (R n) (hR n) i x))
    (fun n=>le_of_abs_le (by simpa only [Real.norm_eq_abs] using hBound (R n) (hR n) i x))

#print axioms actual_expanding_spatial_cutoff_tendsto
#print axioms actual_expanding_spatial_cutoff_jet_tendsto
end LiebFiniteSpinSewing
