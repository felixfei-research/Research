import RobinThinSmoothRegion
import RobinSolidShapeContinuity
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
open RobinThin RobinSmoothing
set_option maxHeartbeats 850000
theorem thin_raw_smooth_hausdorff (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) :
    Tendsto (fun n=>hausdorffDist (closure (thinRawSmoothSet k D ε n)) (closure (thinPhysicalSet k D ε))) atTop (𝓝 0) := by
  let R:=D+(k+3)*ε
  have hR : 0≤R:=by dsimp [R]; positivity
  have hb : closure (thinPhysicalSet k D ε)⊆closedBall 0 R :=
    closure_minimal (fun z hz=>mem_closedBall_zero_iff.mpr (thin_physical_bound k hD hε z hz)) isClosed_closedBall
  have hU n : hausdorffDist (closure (thinRawSmoothSet k D ε n)) (closure (thinPhysicalSet k D ε))≤(1-shrink n)*R := by
    have hs : 0≤1-shrink n:=sub_nonneg.mpr (shrink_range n).2.le
    apply hausdorffDist_le_of_mem_dist (mul_nonneg hs hR)
    · intro x hx
      exact ⟨x,closure_mono (thin_raw_smooth_subset k hD hε n) hx,by simpa using mul_nonneg hs hR⟩
    · intro x hx
      have hm : MapsTo (fun z : Point (k+3)=>shrink n•z) (thinPhysicalSet k D ε) (thinRawSmoothSet k D ε n) :=
        fun z hz=>thin_raw_smooth_sandwich k hD hε n ⟨z,hz,rfl⟩
      refine ⟨shrink n•x,hm.closure (continuous_const.smul continuous_id) hx,?_⟩
      rw [dist_eq_norm,show x-shrink n•x=(1-shrink n)•x by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs,abs_of_nonneg hs]
      exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hb hx)) hs
  have hL : Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0):=tendsto_const_nhds
  have hT : Tendsto (fun n=>(1-shrink n)*R) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:= (1:ℝ))).sub shrink_tendsto).mul_const R
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hL hT (fun _=>hausdorffDist_nonneg) hU
theorem thin_raw_smooth_common_ball (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) :
    ∃ r : ℝ,0<r ∧ ball (0:Point (k+3)) r⊆thinPhysicalSet k D ε ∧
      ∀ n,ball (0:Point (k+3)) r⊆thinRawSmoothSet k D ε n := by
  obtain ⟨r,hr,hrB⟩:=Metric.isOpen_iff.mp (thin_physical_set_open k D ε) 0 (thin_physical_origin k hD hε)
  refine ⟨r/2,by positivity,ball_subset_ball (by linarith) |>.trans hrB,?_⟩
  intro n z hz
  have hs : 0<shrink n:=(shrink_range n).1
  have hsL : 1/2≤shrink n := by
    unfold shrink
    have H : 1/((n:ℝ)+2)≤1/2 := (div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by norm_num)).2 (by have := Nat.cast_nonneg (α:=ℝ) n; linarith)
    rw [inv_eq_one_div]
    linarith
  apply thin_raw_smooth_sandwich k hD hε n
  refine ⟨(shrink n)⁻¹•z,hrB ?_,?_⟩
  · rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
    have H : ‖z‖<r*shrink n := hz.trans_le (by nlinarith only [mul_le_mul_of_nonneg_left hsL hr.le])
    rw [inv_mul_eq_div]
    exact (div_lt_iff₀ hs).2 H
  · change shrink n • ((shrink n)⁻¹ • z)=z
    rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
#print axioms thin_raw_smooth_hausdorff
#print axioms thin_raw_smooth_common_ball
end RobinFull
