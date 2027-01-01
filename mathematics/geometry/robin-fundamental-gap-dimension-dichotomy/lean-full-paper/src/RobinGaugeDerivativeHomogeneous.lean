import RobinGaugeSphereDerivative

noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Pointwise Topology
namespace RobinFull
variable {dim : ℕ}

theorem gauge_hasFDerivAt_scale (D : Region dim) (c x : Point dim)
    {r : ℝ} (hr : 0<r) (h : DifferentiableAt ℝ (radialGauge D c) x) :
    HasFDerivAt (radialGauge D c) (fderiv ℝ (radialGauge D c) x) (r • x) := by
  let A := fderiv ℝ (radialGauge D c) x
  have hU : HasFDerivAt (fun z : Point dim => r⁻¹ • z) (r⁻¹ • ContinuousLinearMap.id ℝ (Point dim)) (r • x) :=
    by simpa only [Pi.smul_apply,id_eq] using (hasFDerivAt_id (𝕜:=ℝ) (r • x)).const_smul r⁻¹
  have hx : r⁻¹ • (r • x) = x := by rw [inv_smul_smul₀ hr.ne']
  have hV : HasFDerivAt (radialGauge D c) A (r⁻¹ • (r • x)) := by rw [hx]; exact h.hasFDerivAt
  have H := (hV.comp (r • x) hU).const_smul r
  have he : (fun z : Point dim => r • radialGauge D c (r⁻¹ • z)) = radialGauge D c := by
    funext z
    rw [smul_eq_mul,radial_gauge_smul D c (inv_nonneg.mpr hr.le),←mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]
  have hd : r • (A.comp (r⁻¹ • ContinuousLinearMap.id ℝ (Point dim))) = A := by
    ext z
    simp [A,ContinuousLinearMap.comp_apply,smul_smul,hr.ne']
  change HasFDerivAt (fun z : Point dim => r • radialGauge D c (r⁻¹ • z)) _ (r • x) at H
  rwa [he,hd] at H

theorem gauge_fderiv_scale (D : Region dim) (c x : Point dim)
    {r : ℝ} (hr : 0<r) (h : DifferentiableAt ℝ (radialGauge D c) x) :
    fderiv ℝ (radialGauge D c) (r • x) = fderiv ℝ (radialGauge D c) x :=
  (gauge_hasFDerivAt_scale D c x hr h).fderiv

#print axioms gauge_fderiv_scale
end RobinFull
