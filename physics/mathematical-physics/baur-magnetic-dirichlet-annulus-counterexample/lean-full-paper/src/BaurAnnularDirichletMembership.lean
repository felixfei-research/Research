import BaurAnnularGraphApprox
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal
namespace BaurAnnulus
set_option maxHeartbeats 1800000

theorem baur_annular_approx_lipschitz {l u:ℝ} (hl:0<l) {f:ℂ→ℂ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (hc:HasCompactSupport f) (n:ℕ):
    ∃ L:ℝ≥0,LipschitzWith L (baurAnnularApprox l u n f) := by
  obtain ⟨M,hM,hMb⟩:=baur_transition_deriv_bounded
  let t:=baurPunctureTime n
  have ht:=baur_puncture_time_pos n
  let L:ℝ≥0:=⟨2*M*t,by positivity⟩
  have hd: Differentiable ℝ (baurAnnularCutoff l u t):=
    (baur_annular_cutoff_smooth (u:=u) hl ht).differentiable (WithTop.coe_le_coe.mpr (show (1:ℕ∞)≤⊤ from le_top))
  have hL:LipschitzWith L (baurAnnularCutoff l u t):=lipschitzWith_of_nnnorm_fderiv_le hd (fun z=>by
    change ‖fderiv ℝ (baurAnnularCutoff l u t) z‖≤2*M*t
    exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v=>by
      rw [Real.norm_eq_abs]
      exact baur_annular_cutoff_deriv_bound hl ht hM hMb z v))
  have hLC:LipschitzWith L (fun z:ℂ=>(baurAnnularCutoff l u t z:ℂ)):=by
    simpa using Complex.ofRealLI.lipschitz.comp hL
  obtain ⟨R,hR⟩:=hc.exists_bound_of_continuous hf.continuous
  let R':ℝ≥0:=⟨max R 0,le_max_right _ _⟩
  exact ⟨_,actual_bounded_complex_mul_lipschitz _ _ L K 1 R' hLC hf
    (fun z=>by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (baur_annular_cutoff_bounds l u t z).1];exact (baur_annular_cutoff_bounds l u t z).2)
    (fun z=>(hR z).trans (le_max_left _ _))⟩

theorem baur_annular_approx_graph_mem (B:ℝ) {l u:ℝ} (hl:0<l) {f:ℂ→ℂ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (hc:HasCompactSupport f) (hd:∀ᵐ z:ℂ ∂volume,DifferentiableAt ℝ f z) (n:ℕ):
    baurMagGraph B (baurAnnularApprox l u n f)∈baurMagH10 B (actualAnnulus l u) := by
  obtain ⟨L,hL⟩:=baur_annular_approx_lipschitz hl hf hc n
  have hS:tsupport (baurAnnularApprox l u n f)⊆tsupport (baurAnnularCutoff l u (baurPunctureTime n)) := by
    apply closure_mono
    intro z hz
    by_contra H
    exact hz (by simp [baurAnnularApprox,Function.notMem_support.mp H])
  have hC:HasCompactSupport (baurAnnularApprox l u n f):=
    (baur_annular_cutoff_compact (u:=u) hl (baur_puncture_time_pos n)).isCompact.of_isClosed_subset isClosed_closure hS
  have hD:∀ᵐ z:ℂ ∂volume,DifferentiableAt ℝ (baurAnnularApprox l u n f) z := by
    filter_upwards [hd] with z hz
    exact ((Complex.ofRealCLM.differentiable.comp ((baur_annular_cutoff_smooth (u:=u) hl (baur_puncture_time_pos n)).differentiable
      (WithTop.coe_le_coe.mpr (show (1:ℕ∞)≤⊤ from le_top)))).differentiableAt).mul hz
  exact baur_interior_lipschitz_core B (isOpen_Ioo.preimage continuous_norm) hL hC hD
    (hS.trans (baur_annular_cutoff_support hl (baur_puncture_time_pos n)))

theorem baur_annular_approx_magD_L2 (B:ℝ) {l u:ℝ} (hl:0<l) {f:ℂ→ℂ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (hc:HasCompactSupport f) (hd:∀ᵐ z:ℂ ∂volume,DifferentiableAt ℝ f z)
    (hs:∀ z,z∉actualAnnulus l u→f z=0) (v:ℂ):
    Tendsto (fun n=>baurPlaneToLp (baurMagD B (baurAnnularApprox l u n f) v)) atTop
      (𝓝 (baurPlaneToLp (baurMagD B f v))) := by
  have hG:=baur_magD_lipschitz_memLp B hf hc v
  have hA:=baur_annular_approx_L2 hl hG (baur_annular_magD_zero_ae B hs v)
  have hE:=baur_annular_error_L2 hl hf hc hs v
  have hT:=hA.add hE
  rw [add_zero] at hT
  convert hT using 1
  funext n
  have hm:=baur_annular_approx_memLp (u:=u) hl n hG
  have he:=baur_annular_error_memLp (u:=u) hl hf.continuous hc n v
  have hEq:baurMagD B (baurAnnularApprox l u n f) v =ᵐ[volume]
      (baurAnnularApprox l u n (baurMagD B f v)+baurAnnularCutoffError l u n f v) := by
    filter_upwards [hd] with z hz
    exact baur_annular_approx_magD hl hz B n v
  rw [←baur_plane_ToLp_add hm he]
  apply Lp.ext
  exact (baur_plane_ToLp_ae ((memLp_congr_ae hEq).mpr (hm.add he))).trans (hEq.trans (baur_plane_ToLp_ae (hm.add he)).symm)

theorem baur_annular_lipschitz_dirichlet (B:ℝ) {l u:ℝ} (hl:0<l) {f:ℂ→ℂ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (hc:HasCompactSupport f) (hd:∀ᵐ z:ℂ ∂volume,DifferentiableAt ℝ f z)
    (hs:∀ z,z∉actualAnnulus l u→f z=0):
    baurMagGraph B f∈baurMagH10 B (actualAnnulus l u) := by
  apply isClosed_closure.mem_of_tendsto (b:=atTop) (f:=fun n=>baurMagGraph B (baurAnnularApprox l u n f))
  · exact (baur_annular_approx_L2 hl (hf.continuous.memLp_of_hasCompactSupport hc) (ae_of_all _ hs)).prodMk_nhds
      ((baur_annular_approx_magD_L2 B hl hf hc hd hs 1).prodMk_nhds
        (baur_annular_approx_magD_L2 B hl hf hc hd hs Complex.I))
  · exact Eventually.of_forall (baur_annular_approx_graph_mem B hl hf hc hd)

#print axioms baur_annular_approx_graph_mem
#print axioms baur_annular_approx_magD_L2
#print axioms baur_annular_lipschitz_dirichlet
end BaurAnnulus
