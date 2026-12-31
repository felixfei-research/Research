import SemidiskRigidApproximation
import SemidiskRayleighEquality
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel EndoConnected EndoJordan
open scoped NNReal ENNReal Topology ContDiff InnerProductSpace
namespace SemidiskPhysical
set_option maxHeartbeats 2800000

theorem actual_rigid_ground {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hN:Ω.Nonempty)
    (o n:Point) (hn:n∈UnitNormals) {k j:ℝ} (hk:0<k) (hj:0<j) (hz:j1 j=0)
    (hFirst:∀ r∈Ioo 0 j,0<j1 r) (hΩ:Ω=spatialToLocal o n ⁻¹' domain (j/k)):
    ∃ v:H10 Ω,WeakGround v ∧ (mass Ω v:Point→ℝ)=ᵐ[volume] rigidMode k j o n := by
  let V:PlaneMass:=(rigidMode_memLp hk hj hz hFirst o n hn).toLp (rigidMode k j o n)
  have hVa:(V:Point→ℝ)=ᵐ[volume] rigidMode k j o n:=(rigidMode_memLp hk hj hz hFirst o n hn).coeFn_toLp
  have hVN:‖V‖=1:=by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num :0≤(1:ℝ))).mp
    rw [endo_Lp_norm_sq,one_pow,←rigidMode_mass hk hj hz hFirst o n (spatialToLocal_measurePreserving o n hn)]
    apply integral_congr_ae
    filter_upwards [hVa] with p hp
    rw [hp]
  let A:=fun m=>rigidApprox o n hn hk hz hΩ m
  let N:=normFactor k j
  have hNpos:0<N:=normFactor_pos hk hj (j0_nonzero_at_firstRoot hj hz hFirst)
  have hΛ:k^2=firstLambda Ω:=le_antisymm (actual_rigid_firstLambda_lower ho hb hN o n hn hk hFirst hΩ)
    (actual_rigid_firstLambda_upper ho hN o n hn hk hj hz hFirst hΩ)
  obtain ⟨hM,hG⟩:=rigidApprox_norm_limits o n hn hk hj hz hFirst hΩ
  rw [norm_model_exact hk hj hz] at hM hG
  let P:=‖mass Ω‖
  have hP:0<P:=mass_pos_norm ho hN
  have hPN:1+k^2=P⁻¹^2:=by
    rw [hΛ]
    change 1+((P^2)⁻¹-1)=_
    rw [inv_pow]
    ring
  have hAn:Tendsto (fun m=>‖A m‖^2) atTop (𝓝 ((N/P)^2)):=by
    simp_rw [graph_norm]
    have H:=hM.add hG
    have he:normFactor k j ^2+k^2*normFactor k j^2=(N/P)^2:=by
      change N^2+k^2*N^2=(N/P)^2
      rw [show N^2+k^2*N^2=(1+k^2)*N^2 by ring,hPN,div_pow,div_eq_mul_inv,inv_pow]
      ring
    rw [he] at H
    exact H
  have hAn':Tendsto (fun m=>‖A m‖) atTop (𝓝 (N/P)):=by
    have H:=Real.continuous_sqrt.continuousAt.tendsto.comp hAn
    simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (div_nonneg hNpos.le hP.le)] using H
  let B:=fun m=>max (N/P) ‖A m‖
  have hB:Tendsto B atTop (𝓝 (N/P)):=by simpa [B] using (tendsto_const_nhds (x:=N/P)).max hAn'
  have hBp(m:ℕ):0<B m:=lt_of_lt_of_le (div_pos hNpos hP) (le_max_left _ _)
  let x:=fun m=>(B m)⁻¹•A m
  have hx(m:ℕ):‖x m‖≤1:=by
    dsimp [x]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hBp m)),←div_eq_inv_mul]
    exact (div_le_one (hBp m)).mpr (le_max_right _ _)
  have hAlim:Tendsto (fun m=>mass Ω (A m)) atTop (𝓝 (N•V)):=rigidApprox_mass_tendsto hb o n hn hk hj hz hFirst hΩ
  have hxlim:Tendsto (fun m=>mass Ω (x m)) atTop (𝓝 (P•V)):=by
    have H: Tendsto (fun m=>(B m)⁻¹) atTop (𝓝 ((N/P)⁻¹)):=hB.inv₀ (div_ne_zero hNpos.ne' hP.ne')
    have H' := H.smul hAlim
    rw [smul_smul,show (N/P)⁻¹*N=P by field_simp [hP.ne',hNpos.ne']] at H'
    simpa only [x,map_smul] using H'
  obtain ⟨w,φ,hφ,hw,hlim⟩:=endo_hilbert_weak_subseq x 1 hx
  have he:mass Ω w=P•V:=by
    let L:PlaneMass→L[ℝ]ℝ:=innerSL ℝ (mass Ω w-P•V)
    have H:=tendsto_nhds_unique (hlim (L.comp (mass Ω))) (L.continuous.continuousAt.tendsto.comp (hxlim.comp hφ.tendsto_atTop))
    have H0:L (mass Ω w-P•V)=0:=by rw [map_sub];exact sub_eq_zero.mpr H
    change ⟪mass Ω w-P•V,mass Ω w-P•V⟫_ℝ=0 at H0
    rw [real_inner_self_eq_norm_sq] at H0
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp H0))
  let v:=P⁻¹•w
  have hv:mass Ω v=V:=by dsimp [v];rw [map_smul,he,smul_smul,inv_mul_cancel₀ hP.ne',one_smul]
  have hvm:‖mass Ω v‖=1:=hv ▸ hVN
  have hvn:‖v‖≤P⁻¹:=by dsimp [v];rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hP)];exact mul_le_of_le_one_right (inv_nonneg.mpr hP.le) hw
  have hvg:‖grad Ω v‖^2=firstLambda Ω:=by
    apply le_antisymm _ (by simpa [hvm] using first_rayleigh ho hN v)
    have H:=pow_le_pow_left₀ (norm_nonneg _) hvn 2
    rw [graph_norm,hvm,one_pow,←hPN] at H
    linarith
  have hvp:∀ᵐ p ∂volume,0≤mass Ω v p:=by
    rw [hv]
    filter_upwards [hVa] with p hp
    rw [hp]
    unfold rigidMode semidiskExtended
    by_cases h:spatialToLocal o n p∈domain (j/k)
    · rw [indicator_of_mem h];exact (div_pos (mode_positive_of_firstRoot hk hFirst _ h) hNpos).le
    · rw [indicator_of_notMem h]
  exact ⟨v,⟨hvm,hvp,rayleigh_equality_weak ho hN v hvm hvg⟩,hv ▸ hVa⟩

theorem actual_rigid_ground_rep {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hN:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u)
    (o n:Point) (hn:n∈UnitNormals) {k j:ℝ} (hk:0<k) (hj:0<j) (hz:j1 j=0)
    (hFirst:∀ r∈Ioo 0 j,0<j1 r) (hΩ:Ω=spatialToLocal o n ⁻¹' domain (j/k)):
    interiorRep u=rigidMode k j o n:=by
  obtain ⟨v,hv,hMass⟩:=actual_rigid_ground ho hb hN o n hn hk hj hz hFirst hΩ
  have H:=weakGround_unique ho hb hN hconv u v hu hv
  apply (Continuous.ae_eq_iff_eq volume (interiorRep_continuous ho hb hN hconv u hu)
    ((semidiskExtended_continuous hk hz).comp (by unfold spatialToLocal;fun_prop))).mp
  exact (interiorRep_ae ho hb hN u hu).trans (H.symm ▸ hMass)

#print axioms actual_rigid_ground
#print axioms actual_rigid_ground_rep
end SemidiskPhysical
