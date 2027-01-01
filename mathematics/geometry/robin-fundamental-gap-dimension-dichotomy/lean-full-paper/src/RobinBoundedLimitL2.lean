import RobinFiniteSupportStrong
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace RobinFull
set_option maxHeartbeats 1300000
variable {X:Type*} [MeasurableSpace X]
theorem bounded_limit_L2 (μ:Measure X) {S:Set X} (hS:MeasurableSet S) (hfin:μ S<∞)
    (u:ℕ→Lp ℝ 2 μ) {f:X→ℝ} (hf:AEStronglyMeasurable f μ) {C:ℝ} (hC:0≤C)
    (hU:∀ n,∀ᵐ z ∂μ,|u n z|≤C ∧ (z∉S→u n z=0))
    (h:∀ᵐ z ∂μ,Tendsto (fun n=>u n z) atTop (𝓝 (f z))) :
    ∃ v:Lp ℝ 2 μ,(v: X→ℝ)=ᵐ[μ] f ∧ Tendsto u atTop (𝓝 v) := by
  have H:=ae_all_iff.mpr hU
  have hB:∀ᵐ z ∂μ,|f z|≤C ∧ (z∉S→f z=0):=by
    filter_upwards [h,H] with z hz hB
    exact ⟨le_of_tendsto hz.abs (Eventually.of_forall fun n=>(hB n).1),fun hZ=>tendsto_nhds_unique hz (tendsto_const_nhds.congr fun n=>(hB n).2 hZ |>.symm)⟩
  have hL:MemLp f 2 μ:=finite_support_weight_memLp μ hS hfin hf (hB.mono fun _ h=>h.1) (hB.mono fun _ h=>h.2)
  let v:=hL.toLp f
  refine ⟨v,hL.coeFn_toLp,?_⟩
  have hV:∀ᵐ z ∂μ,|v z|≤C:=by filter_upwards [hL.coeFn_toLp,hB] with z hz hb;change v z=f z at hz;rw [hz];exact hb.1
  have hVS:∀ᵐ z ∂μ,z∉S→v z=0:=by filter_upwards [hL.coeFn_toLp,hB] with z hz hb hZ;change v z=f z at hz;rw [hz];exact hb.2 hZ
  apply finite_support_strong μ hS hfin u v hC (fun n=>(hU n).mono fun _ h=>h.1) hV (fun n=>(hU n).mono fun _ h=>h.2) hVS
  filter_upwards [h,hL.coeFn_toLp] with z hz hv
  change v z=f z at hv
  rw [hv]
  exact hz
#print axioms bounded_limit_L2
end RobinFull
