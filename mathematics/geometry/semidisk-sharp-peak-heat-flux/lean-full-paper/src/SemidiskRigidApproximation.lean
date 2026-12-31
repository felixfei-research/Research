import SemidiskRigidRayleigh
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel EndoConnected EndoJordan
open scoped NNReal ENNReal Topology ContDiff InnerProductSpace
namespace SemidiskPhysical
set_option maxHeartbeats 2000000

def rigidApprox {Ω:Set Point} (o n:Point) (hn:n∈UnitNormals) {k j:ℝ}
    (hk:0<k) (hz:j1 j=0) (hΩ:Ω=spatialToLocal o n ⁻¹' domain (j/k)) (m:ℕ):H10 Ω :=
  smoothGraph (approximant k j (cutoffEps m) ∘ spatialToLocal o n)
    ((approximant_smooth hk hz (cutoffEps_pos m)).comp (by unfold spatialToLocal;fun_prop))
    (rotation_compact (approximant_support hk hz (cutoffEps_pos m)).1 o n hn)
    (hΩ.symm ▸ rotation_core_support (approximant_support hk hz (cutoffEps_pos m)).1
      (approximant_support hk hz (cutoffEps_pos m)).2 o n hn)

theorem rigidApprox_ae {Ω:Set Point} (o n:Point) (hn:n∈UnitNormals) {k j:ℝ}
    (hk:0<k) (hz:j1 j=0) (hΩ:Ω=spatialToLocal o n ⁻¹' domain (j/k)) (m:ℕ):
    (mass Ω (rigidApprox o n hn hk hz hΩ m):Point→ℝ)=ᵐ[volume]
      approximant k j (cutoffEps m) ∘ spatialToLocal o n :=
  (smoothGraph_ae _ _ _ _).1

theorem rigidApprox_norm_limits {Ω:Set Point} (o n:Point) (hn:n∈UnitNormals) {k j:ℝ}
    (hk:0<k) (hj:0<j) (hz:j1 j=0) (hFirst:∀ r∈Ioo 0 j,0<j1 r)
    (hΩ:Ω=spatialToLocal o n ⁻¹' domain (j/k)):
    let M:=∫p in domain (j/k),(mode k p)^2
    Tendsto (fun m=>‖mass Ω (rigidApprox o n hn hk hz hΩ m)‖^2) atTop (𝓝 M) ∧
    Tendsto (fun m=>‖grad Ω (rigidApprox o n hn hk hz hΩ m)‖^2) atTop (𝓝 (k^2*M)) := by
  obtain ⟨hM,hE,hEq,_⟩:=all_mode_approximation_limits hk hj hz hFirst
  constructor
  · apply hM.congr
    intro m
    have H:=rotation_test_integrals (approximant_smooth hk hz (cutoffEps_pos m)) o n hn
    unfold rigidApprox
    rw [smooth_graph_mass_norm_sq,H.1,mass_eq_restrict (approximant_support hk hz (cutoffEps_pos m)).2]
  · rw [hEq] at hE
    apply hE.congr
    intro m
    have H:=rotation_test_integrals (approximant_smooth hk hz (cutoffEps_pos m)) o n hn
    unfold rigidApprox
    rw [smooth_graph_energy_norm_sq,H.2,energy_eq_restrict (approximant_support hk hz (cutoffEps_pos m)).2]

theorem rigidMode_memLp {k j:ℝ} (hk:0<k) (hj:0<j) (hz:j1 j=0)
    (hFirst:∀ r∈Ioo 0 j,0<j1 r) (o n:Point) (hn:n∈UnitNormals):MemLp (rigidMode k j o n) 2 volume := by
  have hC:Continuous (rigidMode k j o n):=(semidiskExtended_continuous hk hz).comp (by unfold spatialToLocal;fun_prop)
  have hM:=rigidMode_mass hk hj hz hFirst o n (spatialToLocal_measurePreserving o n hn)
  apply (memLp_two_iff_integrable_sq hC.aestronglyMeasurable).2
  by_contra H
  rw [integral_undef H] at hM
  norm_num at hM

theorem rigidApprox_mass_tendsto {Ω:Set Point} (hb:Bornology.IsBounded Ω)
    (o n:Point) (hn:n∈UnitNormals) {k j:ℝ} (hk:0<k) (hj:0<j) (hz:j1 j=0)
    (hFirst:∀ r∈Ioo 0 j,0<j1 r) (hΩ:Ω=spatialToLocal o n ⁻¹' domain (j/k)):
    let V:PlaneMass:=(rigidMode_memLp hk hj hz hFirst o n hn).toLp (rigidMode k j o n)
    Tendsto (fun m=>mass Ω (rigidApprox o n hn hk hz hΩ m)) atTop (𝓝 (normFactor k j • V)) := by
  let V:PlaneMass:=(rigidMode_memLp hk hj hz hFirst o n hn).toLp (rigidMode k j o n)
  let A:=fun m=>mass Ω (rigidApprox o n hn hk hz hΩ m)
  let T:=normFactor k j • V
  have hN:0<normFactor k j:=normFactor_pos hk hj (j0_nonzero_at_firstRoot hj hz hFirst)
  have hT:(T:Point→ℝ)=ᵐ[volume] fun p=>normFactor k j*rigidMode k j o n p:=by
    exact (Lp.coeFn_smul _ _).trans ((rigidMode_memLp hk hj hz hFirst o n hn).coeFn_toLp.mono
      (fun p hp=>by change normFactor k j*V p=_;change V p=_ at hp;rw [hp]))
  have hA:∀ᵐ p ∂(volume:Measure Point),∀ m, A m p=approximant k j (cutoffEps m) (spatialToLocal o n p):=
    ae_all_iff.mpr (fun m=>rigidApprox_ae o n hn hk hz hΩ m)
  obtain ⟨R,hR⟩:=hb.subset_closedBall (0:Point)
  let C:=j/2
  let B:= (closedBall (0:Point) R).indicator (fun _=>(2*C)^2)
  have hC:0≤C:=by dsimp [C];positivity
  have hB:Integrable B:=integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne |>.integrable_indicator measurableSet_closedBall
  have H:Tendsto (fun m=>∫ p,(A m p-T p)^2) atTop (𝓝 (0:ℝ)):=by
    rw [show (0:ℝ)=∫p:Point,(0:ℝ) by simp]
    apply tendsto_integral_of_dominated_convergence B
    · intro m;exact ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)).pow 2
    · exact hB
    · intro m
      filter_upwards [hA,hT] with p hp ht
      rw [hp m,ht]
      let q:=spatialToLocal o n p
      by_cases hq:q∈domain (j/k)
      · have hpΩ:p∈Ω:=by rw [hΩ];exact hq
        have hm:|mode k q|≤C:=by
          have E:=mode_abs_y_bound hk q
          have b:|q.2|≤j/k:=(coordinate_abs_le_radius q).2.trans hq.2.le
          dsimp [C];have HH:=mul_le_mul_of_nonneg_left b (show 0≤k/2 by positivity)
          have he:k/2*(j/k)=j/2:=by field_simp
          exact E.trans (HH.trans_eq he)
        have ha:|approximant k j (cutoffEps m) q|≤C:=(approximant_abs_le (cutoffEps_pos m) hq).trans hm
        have hV:normFactor k j*rigidMode k j o n p=mode k q:=by
          unfold rigidMode semidiskExtended
          rw [indicator_of_mem hq]
          field_simp
        rw [hV,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        dsimp [B]
        rw [indicator_of_mem (hR hpΩ)]
        rw [←sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _) _ 2
        exact (abs_sub _ _).trans (by linarith)
      · have hV:rigidMode k j o n p=0:=by unfold rigidMode semidiskExtended;rw [indicator_of_notMem hq]
        have ha:approximant k j (cutoffEps m) q=0:=if_neg hq
        rw [ha,hV,mul_zero,sub_zero,zero_pow (by decide),norm_zero]
        exact indicator_nonneg (fun _ _=>sq_nonneg _) _
    · filter_upwards [hA,hT] with p hp ht
      let q:=spatialToLocal o n p
      by_cases hq:q∈domain (j/k)
      · have hV:normFactor k j*rigidMode k j o n p=mode k q:=by
          unfold rigidMode semidiskExtended;rw [indicator_of_mem hq];field_simp
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [approximant_eventually_exact hk hz hFirst hq] with m hm
        rw [hp m,ht,hV,hm.1,sub_self,zero_pow (by decide)]
      · have hV:rigidMode k j o n p=0:=by unfold rigidMode semidiskExtended;rw [indicator_of_notMem hq]
        have ha(m:ℕ):approximant k j (cutoffEps m) q=0:=if_neg hq
        refine tendsto_const_nhds.congr (fun m=>?_ )
        rw [hp m,ht,hV,ha m,mul_zero,sub_self,zero_pow (by decide)]
  have hId(m:ℕ):‖A m-T‖^2=∫ p,(A m p-T p)^2:=by
    rw [endo_Lp_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (A m) T] with p hp
    rw [hp];rfl
  simp_rw [←hId] at H
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have HH:=Real.continuous_sqrt.continuousAt.tendsto.comp H
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using HH

#print axioms rigidApprox_ae
#print axioms rigidApprox_norm_limits
#print axioms rigidMode_memLp
#print axioms rigidApprox_mass_tendsto
end SemidiskPhysical
