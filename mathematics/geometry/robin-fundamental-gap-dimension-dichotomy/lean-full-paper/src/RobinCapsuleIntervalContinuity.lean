import RobinCapsuleIntervalForm
import RobinSolidShapeContinuity
import RobinScalePhysicalEigenvalue
import RobinThinSliceScale
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal Pointwise
namespace RobinFull
set_option maxHeartbeats 2000000
theorem cap_region_ext {dim:ℕ} {K D:Region dim} (h:K.carrier=D.carrier):K=D:=by cases K;cases D;cases h;rfl
theorem cap_interval_scaled (a:ℝ) (ha:0<a):
    scaledCentered (capIntervalBody 1 zero_lt_one) a ha=capIntervalBody a ha := by
  apply centered_region_ext
  · apply cap_region_ext
    ext z
    change z∈a•ball (0:Point 1) 1↔z∈ball 0 a
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [mem_ball,dist_zero_right] at hy ⊢
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
      exact mul_lt_of_lt_one_right ha hy
    · intro hz
      refine ⟨a⁻¹•z,?_,by change a•(a⁻¹•z)=z;rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]⟩
      rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)]
      rw [mem_ball,dist_zero_right] at hz
      rwa [inv_mul_eq_div,div_lt_iff₀ ha,one_mul]
  · simp [scaledCentered,capIntervalBody]
theorem cap_interval_eigen_continuity {a:ℝ} (ha:0<a) {r:ℕ→ℝ} (hr:∀ n,0<r n) (ht:Tendsto r atTop (𝓝 a)) {b:ℝ} (hb:0≤b) (k:ℕ):
    Tendsto (fun n=>robinEigenvalue (capIntervalBody (r n) (hr n)) b k) atTop (𝓝 (robinEigenvalue (capIntervalBody a ha) b k)) := by
  let K:=capIntervalBody 1 zero_lt_one
  have H:=robin_solid_shape_eigenvalue_continuity K.region (fun _=>K.region) K.region
    (fun _=>Subset.rfl) Subset.rfl (c:=0) (r:=1) (R:=1) zero_lt_one zero_le_one
    (fun _=>Subset.rfl) Subset.rfl (fun n z hz=>by change z∈ball 0 1 at hz;rw [mem_ball,dist_zero_right] at hz;simpa using hz.le)
    (fun z hz=>by change z∈ball 0 1 at hz;rw [mem_ball,dist_zero_right] at hz;simpa using hz.le)
    (by simp) (ht.mul_const b) (fun n=>mul_nonneg (hr n).le hb) (mul_nonneg ha.le hb) k
  have H':Tendsto (fun n=>(r n)⁻¹^2*robinEigenvalue K (r n*b) k) atTop (𝓝 (a⁻¹^2*robinEigenvalue K (a*b) k)):=
    ((ht.inv₀ ha.ne').pow 2).mul H
  rw [←robin_eigenvalue_scale K a ha (by decide) hb k,cap_interval_scaled a ha] at H'
  apply H'.congr'
  exact Eventually.of_forall fun n=>by dsimp;rw [←cap_interval_scaled (r n) (hr n),robin_eigenvalue_scale K (r n) (hr n) (by decide) hb]
#print axioms cap_interval_scaled
#print axioms cap_interval_eigen_continuity
end RobinFull
