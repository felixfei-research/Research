import RobinSmoothLipH1Bound
import RobinMollifierStrong
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace RobinFull
set_option maxHeartbeats 1500000
theorem lipschitz_physical_trace (K : CenteredRegion 2) {f : Point 2→ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (u : H1 K.region) (hu : (H1Mass K.region u:Point 2→ℝ)=ᵐ[BulkMeasure K.region.carrier] f) :
    (H1Trace K u:Point 2→ℝ)=ᵐ[surfaceMeasure K] f := by
  let ε:=robinMollRadius 1
  have hε (n:ℕ):0<ε n:=robin_moll_radius_pos (by norm_num) n
  let g (n:ℕ):=robinMollify 2 (ε n) (hε n) f
  have hg (n:ℕ):ContDiff ℝ 1 (g n):=by
    exact ((robin_moll_kernel_compact 2 (ε n) (hε n)).contDiff_convolution_left _
      (robin_moll_kernel_smooth 2 (ε n) (hε n)) hf.continuous.locallyIntegrable).of_le (by norm_num)
  have hLip (n:ℕ):LipschitzWith L (g n):=(robin_mollify_lip hf (hε n)).1
  have hErr (n:ℕ) (x:Point 2):|g n x-f x| ≤(L:ℝ)*ε n:=(robin_mollify_lip hf (hε n)).2 x
  have hε1 (n:ℕ):ε n≤1:=robin_moll_radius_le (by norm_num) n
  obtain ⟨C,hC⟩:= (K.region.compactClosure.image hf.continuous).isBounded.exists_norm_le
  have hC0 : 0≤C:= (norm_nonneg (f K.center)).trans (hC _ (mem_image_of_mem f (subset_closure K.inside)))
  have hB (n:ℕ) (z:Point 2) (hz:z∈K.region.carrier):|g n z| ≤C+L := by
    have H:=abs_add_le (g n z-f z) (f z)
    rw [sub_add_cancel] at H
    have hF : |f z| ≤C:=by simpa only [Real.norm_eq_abs] using hC _ (mem_image_of_mem f (subset_closure hz))
    linarith [hErr n z,mul_le_mul_of_nonneg_left (hε1 n) L.coe_nonneg]
  obtain ⟨M,hM⟩:=smooth_lipschitz_H1_uniform K.region g hg hLip (add_nonneg hC0 L.coe_nonneg) hB
  let v (n:ℕ):=H1SmoothValue K.region (g n) (hg n)
  have hδ : Tendsto (fun n=>(L:ℝ)*ε n) atTop (𝓝 0):=by
    simpa using (robin_moll_radius_tendsto 1).const_mul (L:ℝ)
  have hMass:Tendsto (fun n=>H1Mass K.region (v n)) atTop (𝓝 (H1Mass K.region u)) := by
    apply Lp_uniform_error_tendsto _ _ (fun n=>(L:ℝ)*ε n) (fun n=>mul_nonneg L.coe_nonneg (hε n).le) hδ
    intro n
    filter_upwards [H1_smooth_mass_ae K.region (g n) (hg n),hu] with z hz hz'
    rw [hz,hz'];exact hErr n z
  have hTrace:=H1_trace_strong_of_mass K v u (max M ‖u‖) (fun n=>(hM n).trans (le_max_left _ _)) (le_max_right _ _) hMass
  let F:TraceL2 K := (surface_cont_memLp K hf.continuous).toLp f
  have hTrace':Tendsto (fun n=>H1Trace K (v n)) atTop (𝓝 F) := by
    apply Lp_uniform_error_tendsto _ _ (fun n=>(L:ℝ)*ε n) (fun n=>mul_nonneg L.coe_nonneg (hε n).le) hδ
    intro n
    filter_upwards [H1_smooth_trace_ae K (g n) (hg n),(surface_cont_memLp K hf.continuous).coeFn_toLp] with z hz hz'
    change H1Trace K (v n) z=g n z at hz
    rw [hz,hz'];exact hErr n z
  rw [tendsto_nhds_unique hTrace hTrace']
  exact (surface_cont_memLp K hf.continuous).coeFn_toLp
#print axioms lipschitz_physical_trace
end RobinFull
