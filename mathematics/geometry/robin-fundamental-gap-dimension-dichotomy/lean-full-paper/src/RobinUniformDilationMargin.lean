import RobinInwardDilation
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 600000
theorem uniform_dilation_margin (D : Region dim) {c : Point dim} {r s : ℝ} (hr : 0<r)
    (hball : ball c r⊆D.carrier) (hs : 0≤s) (hs1 : s<1)
    (z : Point dim) (hz : z∈closure D.carrier) :
    closedBall (dilation c s z) ((1-s)*r/2)⊆D.carrier := by
  intro y hy
  have hpos : 0<1-s := by linarith
  let w := c+(1-s)⁻¹ • (y-dilation c s z)
  have hW : w∈ball c r := by
    rw [mem_ball,dist_eq_norm]
    have hY := mem_closedBall.mp hy
    rw [dist_eq_norm] at hY
    have he : w-c=(1-s)⁻¹ • (y-dilation c s z) := by dsimp [w]; abel
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hY (inv_nonneg.mpr hpos.le))
    have H : (1-s)⁻¹*((1-s)*r/2)=r/2 := by field_simp
    rw [H]
    linarith
  have hWi : w∈interior D.carrier := by
    rw [D.open_carrier.interior_eq]
    exact hball hW
  have HE := D.convex.combo_interior_closure_mem_interior hWi hz hpos hs (by ring : 1-s+s=1)
  rw [D.open_carrier.interior_eq] at HE
  have he : (1-s)•w+s•z=y := by
    dsimp [w,dilation]
    rw [smul_add,smul_smul,mul_inv_cancel₀ hpos.ne',one_smul]
    module
  rwa [he] at HE
#print axioms uniform_dilation_margin
end RobinFull
