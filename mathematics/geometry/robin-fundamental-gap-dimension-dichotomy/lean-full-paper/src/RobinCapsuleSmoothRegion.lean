import RobinCapsuleSmoothSandwich
import RobinThinPhysicalDiameter
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal Pointwise
namespace RobinFull
open RobinCapsule RobinSmoothing
set_option maxHeartbeats 2400000
theorem cap_raw_smooth_origin (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) (n:ℕ): (0:Ambient d)∈capRawSmoothSet d D ε n := by
  have h0:(0:Ambient d)∈actualCapsule d D ε:=(capsule_ball_in d (t:=0) ⟨by linarith,by linarith⟩) (by simp [onAxis,hε])
  apply (cap_smooth_sandwich d hε hD n).1
  exact ⟨0,h0,smul_zero _⟩
theorem cap_raw_smooth_open (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) (n:ℕ):IsOpen (capRawSmoothSet d D ε n):=
  isOpen_lt (cap_smooth_defining_smooth d D ε (cap_smooth_delta_bounds (by linarith) hε n).1).continuous continuous_const
def capRawSmoothRegion (d:ℕ) (D ε:ℝ) (hε:0<ε) (hD:ε<D/2) (n:ℕ):Region (d+2):=
  ⟨capRawSmoothSet d D ε n,cap_raw_smooth_open d hε hD n,
    (capsuleActualRegion d D ε hε hD).bounded.subset (cap_smooth_sandwich d hε hD n).2,
    (by simpa [capRawSmoothSet] using (cap_smooth_defining_strict_convex d D ε (cap_smooth_delta_bounds (by linarith) hε n).1).convexOn.convex_lt (ε^2)),⟨0,cap_raw_smooth_origin d hε hD n⟩⟩
def capRawSmoothCentered (d:ℕ) (D ε:ℝ) (hε:0<ε) (hD:ε<D/2) (n:ℕ):CenteredRegion (d+2):=
  ⟨capRawSmoothRegion d D ε hε hD n,0,cap_raw_smooth_origin d hε hD n⟩
theorem cap_raw_smooth_hausdorff (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2):
    Tendsto (fun n=>hausdorffDist (closure (capRawSmoothSet d D ε n)) (closure (actualCapsule d D ε))) atTop (𝓝 0) := by
  have hD0:0<D:=by linarith
  have hb:closure (actualCapsule d D ε)⊆closedBall 0 D:=
    closure_minimal (fun z hz=>mem_closedBall_zero_iff.mpr (cap_norm_bound d hε hD hz)) isClosed_closedBall
  have hU (n:ℕ):hausdorffDist (closure (capRawSmoothSet d D ε n)) (closure (actualCapsule d D ε))≤(1-shrink n)*D:=by
    have hs:0≤1-shrink n:=sub_nonneg.mpr (shrink_range n).2.le
    apply hausdorffDist_le_of_mem_dist (mul_nonneg hs hD0.le)
    · intro x hx
      exact ⟨x,closure_mono (cap_smooth_sandwich d hε hD n).2 hx,by simpa using mul_nonneg hs hD0.le⟩
    · intro x hx
      have hm:MapsTo (fun z:Ambient d=>shrink n•z) (actualCapsule d D ε) (capRawSmoothSet d D ε n):=
        fun z hz=>(cap_smooth_sandwich d hε hD n).1 ⟨z,hz,rfl⟩
      refine ⟨shrink n•x,hm.closure (continuous_const.smul continuous_id) hx,?_⟩
      rw [dist_eq_norm,show x-shrink n•x=(1-shrink n)•x by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs,abs_of_nonneg hs]
      exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hb hx)) hs
  have hT:Tendsto (fun n=>(1-shrink n)*D) atTop (𝓝 0):=by simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub shrink_tendsto).mul_const D
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT (fun _=>hausdorffDist_nonneg) hU
theorem cap_raw_smooth_common_ball (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2):
    ball (0:Ambient d) (ε/2)⊆actualCapsule d D ε ∧ ∀ n,ball (0:Ambient d) (ε/2)⊆capRawSmoothSet d D ε n := by
  have hB:ball (0:Ambient d) ε⊆actualCapsule d D ε:=by
    have E:onAxis d 0=0:=by ext i; simp [onAxis,EuclideanSpace.single_apply]
    rw [←E]
    exact (capsule_ball_in d (t:=0) ⟨by linarith,by linarith⟩:ball (onAxis d 0) ε⊆actualCapsule d D ε)
  refine ⟨(ball_subset_ball (by linarith)).trans hB,?_⟩
  intro n z hz
  have hs:0<shrink n:=(shrink_range n).1
  have hsL:1/2≤shrink n:=by
    unfold shrink
    have H:1/((n:ℝ)+2)≤1/2:=(div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by norm_num)).2 (by have := Nat.cast_nonneg (α:=ℝ) n;linarith)
    rw [inv_eq_one_div]
    linarith
  apply (cap_smooth_sandwich d hε hD n).1
  refine ⟨(shrink n)⁻¹•z,hB ?_,?_⟩
  · rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),inv_mul_eq_div]
    apply (div_lt_iff₀ hs).2
    exact hz.trans_le (by nlinarith only [mul_le_mul_of_nonneg_left hsL hε.le])
  · change shrink n•((shrink n)⁻¹•z)=z
    rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
theorem cap_raw_smooth_diam_bounds (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) (n:ℕ):
    shrink n*D≤diam (capRawSmoothRegion d D ε hε hD n).carrier ∧ diam (capRawSmoothRegion d D ε hε hD n).carrier≤D := by
  have hK:=actual_capsule_fixed_diameter d hε hD.le
  have hM:=diam_mono (cap_smooth_sandwich d hε hD n).2 (capsuleActualRegion d D ε hε hD).bounded
  have hS:=diam_mono (cap_smooth_sandwich d hε hD n).1 (capRawSmoothRegion d D ε hε hD n).bounded
  have hScale:=scaled_actual_diam (capsuleActualRegion d D ε hε hD) (shrink n) (shrink_range n).1
  change diam ((fun z:Ambient d=>shrink n•z) '' actualCapsule d D ε)=shrink n*diam (actualCapsule d D ε) at hScale
  rw [hK] at hScale hM
  rw [hScale] at hS
  exact ⟨hS,hM⟩
#print axioms cap_raw_smooth_origin
#print axioms cap_raw_smooth_open
#print axioms cap_raw_smooth_hausdorff
#print axioms cap_raw_smooth_common_ball
#print axioms cap_raw_smooth_diam_bounds
end RobinFull
