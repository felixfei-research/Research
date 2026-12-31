import BaurMollifierWeakDerivative
noncomputable section
open Real Set Filter MeasureTheory ContinuousLinearMap Metric Function
open scoped Topology ENNReal NNReal Convolution
namespace BaurAnnulus
set_option maxHeartbeats 1800000

def baurPotentialTerm (B:ℝ) (f:ℂ→ℂ) (v:ℂ) (z:ℂ):ℂ:=(baurMagPotential B v z:ℂ)*f z

theorem baur_potential_term_memLp (B:ℝ) {f:ℂ→ℂ} (hf:Continuous f) (hc:HasCompactSupport f) (v:ℂ):
    MemLp (baurPotentialTerm B f v) 2 volume :=
  ((Complex.continuous_ofReal.comp (baur_mag_potential_smooth B v).continuous).mul hf).memLp_of_hasCompactSupport hc.mul_left

theorem baur_mollify_potential_L2 (δ:ℝ) (hδ:0<δ) {f:ℂ→ℂ} (hf:Continuous f) (hc:HasCompactSupport f)
    (B:ℝ) (v:ℂ):
    Tendsto (fun n=>baurPlaneToLp (baurPotentialTerm B (baurMollify δ hδ n f) v)) atTop
      (𝓝 (baurPlaneToLp (baurPotentialTerm B f v))) := by
  have hMem:MemLp f 2 volume:=hf.memLp_of_hasCompactSupport hc
  have hloc:=hMem.locallyIntegrable (by norm_num)
  have hF(n:ℕ):MemLp (baurPotentialTerm B (baurMollify δ hδ n f) v) 2 volume :=
    baur_potential_term_memLp B (baur_mollify_smooth δ hδ n f hloc).continuous (baur_mollify_compact δ hδ n f hc) v
  apply baur_plane_Lp_tendsto_square hF (baur_potential_term_memLp B hf hc v)
  obtain ⟨M,hM⟩:=hc.exists_bound_of_continuous hf
  let K:=cthickening δ (tsupport f)
  have hKc:IsCompact K:=hc.isCompact.cthickening
  have hfK:tsupport f⊆K:=self_subset_cthickening _
  have hmK(n:ℕ):tsupport (baurMollify δ hδ n f)⊆K:=baur_mollify_tsupport δ hδ n f hc.isCompact subset_closure
  let P(z:ℂ):ℝ:=baurMagPotential B v z
  have hPc:Continuous P:=(baur_mag_potential_smooth B v).continuous
  have hb:Integrable (K.indicator (fun z=>(|P z| *(2*M))^2)) :=
    (integrable_indicator_iff hKc.measurableSet).2 (((hPc.abs.mul continuous_const).pow 2).continuousOn.integrableOn_compact hKc)
  have H:=MeasureTheory.tendsto_integral_of_dominated_convergence (K.indicator (fun z=>(|P z| *(2*M))^2))
    (F:=fun n z=>‖baurPotentialTerm B (baurMollify δ hδ n f) v z-baurPotentialTerm B f v z‖^2)
    (f:=fun _=>0)
    (fun n=>((hF n).sub (baur_potential_term_memLp B hf hc v)).aestronglyMeasurable.norm.pow 2) hb ?_ ?_
  · simpa using H
  · intro n
    apply ae_of_all _
    intro z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hz:z∈K
    · rw [indicator_of_mem hz]
      have he:baurPotentialTerm B (baurMollify δ hδ n f) v z-baurPotentialTerm B f v z=
        (P z:ℂ)*(baurMollify δ hδ n f z-f z):=by unfold P baurPotentialTerm;ring
      rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      have H:‖baurMollify δ hδ n f z-f z‖≤2*M:=
        (norm_sub_le _ _).trans (by linarith [baur_mollify_norm_bound δ hδ n f hloc M hM z,hM z])
      exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left H (abs_nonneg _)) 2
    · rw [indicator_of_notMem hz]
      have h1:f z=0:=image_eq_zero_of_notMem_tsupport (fun h=>hz (hfK h))
      have h2:baurMollify δ hδ n f z=0:=image_eq_zero_of_notMem_tsupport (fun h=>hz (hmK n h))
      simp [baurPotentialTerm,h1,h2]
  · filter_upwards [baur_mollify_ae_tendsto δ hδ f hloc] with z hz
    have H:=tendsto_const_nhds (x:=(P z:ℂ)) |>.mul hz
    simpa [baurPotentialTerm,P] using ((H.sub (tendsto_const_nhds (x:=(P z:ℂ)*f z))).norm.pow 2)

theorem baur_magD_lipschitz_memLp (B:ℝ) {f:ℂ→ℂ} {K:ℝ≥0} (hf:LipschitzWith K f) (hc:HasCompactSupport f) (v:ℂ):
    MemLp (baurMagD B f v) 2 volume := by
  have hD:=actual_lipschitz_compact_fderiv_memLp f K hf hc v
  exact (hD.const_smul (-Complex.I)).add (baur_potential_term_memLp B hf.continuous hc v)

theorem baur_magD_ToLp_decomposition (B:ℝ) {f:ℂ→ℂ} {v:ℂ}
    (hD:MemLp (baurPlaneD f v) 2 volume) (hP:MemLp (baurPotentialTerm B f v) 2 volume):
    baurPlaneToLp (baurMagD B f v)=(-Complex.I)•baurPlaneToLp (baurPlaneD f v)+
      baurPlaneToLp (baurPotentialTerm B f v) := by
  change baurPlaneToLp ((-Complex.I)•baurPlaneD f v+baurPotentialTerm B f v)=_
  rw [baur_plane_ToLp_add (hD.const_smul _) hP,baur_plane_ToLp_smul hD]

theorem baur_mollify_magD_L2 (δ:ℝ) (hδ:0<δ) {f:ℂ→ℂ} {K:ℝ≥0} (hf:LipschitzWith K f)
    (hc:HasCompactSupport f) (hd:∀ᵐ z:ℂ ∂volume,DifferentiableAt ℝ f z) (B:ℝ) (v:ℂ):
    Tendsto (fun n=>baurPlaneToLp (baurMagD B (baurMollify δ hδ n f) v)) atTop
      (𝓝 (baurPlaneToLp (baurMagD B f v))) := by
  have hloc:LocallyIntegrable f volume := (hf.continuous.memLp_of_hasCompactSupport hc (p:=2)).locallyIntegrable (by norm_num)
  have hF (n:ℕ):ContDiff ℝ 2 (baurMollify δ hδ n f):=(baur_mollify_smooth δ hδ n f hloc).of_le
    (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))
  have hC(n:ℕ):HasCompactSupport (baurMollify δ hδ n f):=baur_mollify_compact δ hδ n f hc
  have H:=(tendsto_const_nhds (x:=-Complex.I) |>.smul (baur_mollify_derivative_L2 δ hδ hf hc hd v)).add
    (baur_mollify_potential_L2 δ hδ hf.continuous hc B v)
  rw [baur_magD_ToLp_decomposition B (actual_lipschitz_compact_fderiv_memLp f K hf hc v) (baur_potential_term_memLp B hf.continuous hc v)]
  convert H using 1
  funext n
  exact baur_magD_ToLp_decomposition B (baur_plane_D_memLp (hF n) (hC n) v)
    (baur_potential_term_memLp B (hF n).continuous (hC n) v)

theorem baur_interior_lipschitz_core (B:ℝ) {Ω:Set ℂ} (hΩ:IsOpen Ω) {f:ℂ→ℂ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (hc:HasCompactSupport f) (hd:∀ᵐ z:ℂ ∂volume,DifferentiableAt ℝ f z)
    (hs:tsupport f⊆Ω):baurMagGraph B f∈baurMagH10 B Ω := by
  obtain ⟨δ,hδ,hδs⟩ := hc.isCompact.exists_cthickening_subset_open hΩ hs
  have hloc:LocallyIntegrable f volume := (hf.continuous.memLp_of_hasCompactSupport hc (p:=2)).locallyIntegrable (by norm_num)
  obtain ⟨M,hM⟩:=hc.exists_bound_of_continuous hf.continuous
  apply mem_closure_iff_seq_limit.mpr
  refine ⟨fun n=>baurMagGraph B (baurMollify δ hδ n f),?_,?_⟩
  · intro n
    exact ⟨_,⟨baur_mollify_smooth δ hδ n f hloc,baur_mollify_compact δ hδ n f hc,
      (baur_mollify_tsupport δ hδ n f hc.isCompact subset_closure).trans hδs⟩,rfl⟩
  · exact (baur_mollify_L2_bounded_compact δ hδ f (hf.continuous.memLp_of_hasCompactSupport hc) hc M hM).prodMk_nhds
      ((baur_mollify_magD_L2 δ hδ hf hc hd B 1).prodMk_nhds (baur_mollify_magD_L2 δ hδ hf hc hd B Complex.I))

#print axioms baur_magD_lipschitz_memLp
#print axioms baur_interior_lipschitz_core
end BaurAnnulus
