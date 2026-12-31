import SemidiskRigidSmoothCore
import SemidiskSmoothCore
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel EndoConnected EndoJordan
open scoped NNReal ENNReal Topology ContDiff InnerProductSpace
namespace SemidiskPhysical
set_option maxHeartbeats 2000000

theorem actual_rigid_rayleigh_lower {Ω:Set Point} (o n:Point) (hn:n∈UnitNormals) {k j:ℝ} (hk:0<k)
    (hFirst:∀ r∈Ioo 0 j,0<j1 r) (hΩ:Ω=spatialToLocal o n ⁻¹' domain (j/k))
    {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) (hc:HasCompactSupport f) (hs:tsupport f⊆Ω):
    k^2*SemidiskModel.testMass f≤∫ p,testEnergy f p := by
  let F:=f ∘ localToSpatial o n
  have hF:ContDiff ℝ ∞ F:=hf.comp (by unfold localToSpatial;fun_prop)
  obtain ⟨hFc,hFs⟩:=inverse_rotation_core_support hc hs o n hn hΩ
  have H:=actual_dirichlet_lower hk hFirst (hF.of_le (by simp)) hFc hFs
  change k^2*SemidiskModel.testMass F≤_ at H
  have hInv:=inverse_chart_as_rotation o n hn
  have hEq:=rotation_test_integrals hf (-spatialToLocal 0 n o) (-n.1,n.2) (inverse_normal_unit hn)
  rw [←hInv] at hEq
  exact hEq.1 ▸ hEq.2 ▸ H

theorem actual_rigid_firstLambda_lower {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hN:Ω.Nonempty)
    (o n:Point) (hn:n∈UnitNormals) {k j:ℝ} (hk:0<k)
    (hFirst:∀ r∈Ioo 0 j,0<j1 r) (hΩ:Ω=spatialToLocal o n ⁻¹' domain (j/k)):
    k^2≤firstLambda Ω := by
  obtain ⟨u,hm,hg,hu⟩:=ground_exists_weak ho hb hN
  obtain ⟨f,hf,hc,hs,hlim⟩:=smoothGraph_dense Ω u
  let v (m:ℕ):H10 Ω:=smoothGraph (f m) (hf m) (hc m) (hs m)
  have hM:Tendsto (fun m=>k^2*‖mass Ω (v m)‖^2) atTop (𝓝 (k^2*‖mass Ω u‖^2)):=
    tendsto_const_nhds.mul ((continuous_norm.continuousAt.tendsto.comp ((mass Ω).continuous.continuousAt.tendsto.comp hlim)).pow 2)
  have hG:Tendsto (fun m=>‖grad Ω (v m)‖^2) atTop (𝓝 (‖grad Ω u‖^2)):=
    (continuous_norm.continuousAt.tendsto.comp ((grad Ω).continuous.continuousAt.tendsto.comp hlim)).pow 2
  have H:=le_of_tendsto_of_tendsto hM hG (Eventually.of_forall (fun m=>by
    change k^2*‖mass Ω (smoothGraph (f m) (hf m) (hc m) (hs m))‖^2≤‖grad Ω (smoothGraph (f m) (hf m) (hc m) (hs m))‖^2
    rw [smooth_graph_mass_norm_sq,smooth_graph_energy_norm_sq]
    exact actual_rigid_rayleigh_lower o n hn hk hFirst hΩ (hf m) (hc m) (hs m)))
  rwa [hm,hg,one_pow,mul_one] at H

theorem actual_rigid_firstLambda_upper {Ω:Set Point} (ho:IsOpen Ω) (hN:Ω.Nonempty)
    (o n:Point) (hn:n∈UnitNormals) {k j:ℝ} (hk:0<k) (hj:0<j) (hz:j1 j=0)
    (hFirst:∀ r∈Ioo 0 j,0<j1 r) (hΩ:Ω=spatialToLocal o n ⁻¹' domain (j/k)):
    firstLambda Ω≤k^2 := by
  let f:=fun m=>approximant k j (cutoffEps m)
  let D:=domain (j/k)
  let M:=∫ p in D,(mode k p)^2
  have hMpos:0<M:=by
    dsimp [M,D];rw [norm_model_exact hk hj hz]
    exact sq_pos_of_pos (normFactor_pos hk hj (j0_nonzero_at_firstRoot hj hz hFirst))
  obtain ⟨hM,hE,hEq,_⟩:=all_mode_approximation_limits hk hj hz hFirst
  have hM':Tendsto (fun m=>firstLambda Ω*SemidiskModel.testMass (f m)) atTop (𝓝 (firstLambda Ω*M)):=by
    have H:Tendsto (fun m=>SemidiskModel.testMass (f m)) atTop (𝓝 M):=hM.congr (fun m=>(mass_eq_restrict (approximant_support hk hz (cutoffEps_pos m)).2).symm)
    exact (tendsto_const_nhds (x:=firstLambda Ω)).mul H
  have hE':Tendsto (fun m=>∫ p,testEnergy (f m) p) atTop (𝓝 (k^2*M)):=by
    rw [hEq] at hE
    exact hE.congr (fun m=>(energy_eq_restrict (approximant_support hk hz (cutoffEps_pos m)).2).symm)
  have H:=le_of_tendsto_of_tendsto hM' hE' (Eventually.of_forall (fun m=>by
    have hf:=approximant_smooth hk hz (cutoffEps_pos m)
    obtain ⟨hc,hs⟩:=approximant_support hk hz (cutoffEps_pos m)
    let F:=f m ∘ spatialToLocal o n
    have hF:ContDiff ℝ ∞ F:=hf.comp (by unfold spatialToLocal;fun_prop)
    have hFc:=rotation_compact hc o n hn
    have hFs:tsupport F⊆Ω:=hΩ.symm ▸ rotation_core_support hc hs o n hn
    have hR:=first_rayleigh ho hN (smoothGraph F hF hFc hFs)
    rw [smooth_graph_mass_norm_sq,smooth_graph_energy_norm_sq] at hR
    have hInts:=rotation_test_integrals hf o n hn
    change firstLambda Ω*SemidiskModel.testMass (f m)≤∫p,testEnergy (f m) p
    change firstLambda Ω*SemidiskModel.testMass (f m ∘ spatialToLocal o n)≤∫p,testEnergy (f m ∘ spatialToLocal o n) p at hR
    rw [hInts.1,hInts.2] at hR
    exact hR))
  exact (mul_le_mul_iff_left₀ hMpos).mp H

#print axioms actual_rigid_rayleigh_lower
#print axioms actual_rigid_firstLambda_lower
#print axioms actual_rigid_firstLambda_upper
end SemidiskPhysical
