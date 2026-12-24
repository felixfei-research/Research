import LiebActualH1BallRoot

/-! The actual Harriman lattice filler makes a nonzero normalized
alternating finite-spin state in every ball. Its complete physical
configuration support is retained under enlargement of the domain. -/
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set Topology Metric
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {m d s:ℕ} {K:Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (m+2)→E)
local notation "V" => ActualSpinFibre (m+1) s K
local notation "B" => ActualSpinString (m+1) s
local notation "S" => ActualFermionState m d s K
local notation "R" => ActualDensityState m d

theorem actual_H1_graph_value_exterior_zero {N:ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Ω:Set (Fin (N+1)→E)) (G:ActualPhysicalConfigApprox N d H) (hG:ActualConfigDirichletSupported Ω G) :
    ∀ᵐ x ∂volume,x∉Ω→G.value x=0 := by
  have hMem n : MemLp (G.approx n) 2 := (G.approxContinuous n).memLp_of_hasCompactSupport (G.approxCompact n)
  have hInt n := (memLp_two_iff_integrable_sq_norm ((hMem n).sub G.valueMem).aestronglyMeasurable).mp ((hMem n).sub G.valueMem)
  obtain ⟨ns,hns,hAe⟩ := (actual_L2_error_tendstoInMeasure_without_limit_measurability volume G.approx G.value hInt G.approxStrong).exists_seq_tendsto_ae
  filter_upwards [hAe] with x hx
  intro hxΩ
  have hZ n : G.approx (ns n) x=0 := by
    obtain ⟨Q,hQ,hQΩ,hSupp⟩:=hG (ns n)
    exact (hSupp x (fun h=>hxΩ (hQΩ h))).1
  exact tendsto_nhds_unique hx (by simpa only [hZ] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0:H)) atTop (𝓝 0)))

theorem actual_ball_fermion_state (Ω:Set E) (hΩ:IsOpen Ω) (c:E) (a:ℝ) (ha:0<a)
    (hsub:ball c a⊆Ω) (u:K) (hu:‖u‖=1) :
    ∃ p:S Ω,∀ᵐ x ∂volume,x∉actualPhysicalProductDomain (m+1) (ball c a)→p.1.1 x=0 := by
  let D:=ball c a
  let t:R D:=Classical.choice (actual_ball_smooth_root_state (m:=m) c a ha)
  let A:=actualDensityRep t
  have ht:=actual_density_rep_spec t
  let w (x:X):V:=actualSpinFillerInjection (N:=m+1) (s:=s) u (actualCanonicalLatticeFiller (m+1) A 1 (by norm_num) x)
  let W i (x:X):V:=actualSpinFillerInjection (N:=m+1) (s:=s) u (actualCanonicalLatticeFillerJet (m+1) A 1 (by norm_num) i x)
  have hS : ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain (m+1) D) w W :=
    actual_spin_embedded_filler_smooth_Dirichlet D isOpen_ball A ht.1 1 (by norm_num) u
  obtain ⟨G,hGv,hGj,hGdom⟩ := (actual_Dirichlet_graph_smooth_equiv _
    (actual_physical_product_domain_open D isOpen_ball) w W).mpr hS
  have hDomm:ActualConfigDirichletSupported (actualPhysicalProductDomain (m+1) Ω) G := by
    intro n
    obtain ⟨Q,hQ,hQsub,hQs⟩:=hGdom n
    refine ⟨Q,hQ,?_,hQs⟩
    intro x hx i hi
    exact hsub (hQsub hx i hi)
  obtain ⟨C,hC,hCore⟩:=actual_canonical_physical_lattice_filler_core (N:=m+1) (d:=d)
  have hScalar := (hCore A 1 (by norm_num)).2.2.2.1
  have hDen: ∀ᵐ x ∂volume,actualSpinPhysicalDensity G.value x=(A.f x)^2 := by
    filter_upwards [hScalar] with x hx
    rw [hGv]
    unfold actualSpinPhysicalDensity
    have hp (y:Fin (m+1)→E) : ‖w (Fin.cons x y)‖^2=(actualCanonicalLatticeFiller (m+1) A 1 (by norm_num) (Fin.cons x y))^2 := by
      unfold w
      rw [actual_spin_filler_norm u hu,sq_abs]
    simp_rw [hp]
    exact hx
  have hm:=actual_spin_density_mass G.value G.valueMem
  have hMass: (∫ x,actualSpinPhysicalDensity G.value x)=((m+2:ℕ):ℝ) := (integral_congr_ae hDen).trans ht.2.2.2
  have hNorm:(∫ x,‖G.value x‖^2)=1 := by
    rw [hMass] at hm
    exact (mul_left_cancel₀ (by positivity : (((m+1+1:ℕ):ℝ))≠0)) (by push_cast at hm ⊢; linarith only [hm])
  have hAlt:∀ σ : Equiv.Perm (Fin (m+2)),∀ᵐ x ∂volume,∀ b:B,
      G.value (actualPhysicalPermute σ x) (fun j=>b (σ j))=actualRealPermutationSign σ • G.value x b := by
    intro σ
    filter_upwards [] with x
    intro b
    rw [hGv]
    exact actual_spin_embedded_filler_alternates A 1 (by norm_num) u σ x b
  let p:S Ω:=⟨G.ambient,actual_H1_fermion_graph_to_class hΩ G hDomm hNorm hAlt⟩
  refine ⟨p,?_⟩
  filter_upwards [actual_H1_graph_value_exterior_zero _ G hGdom,(actual_H1_ambient_class_ae G G.ambient rfl).1] with x hx hy
  intro h
  exact hy.symm.trans (hx h)

#print axioms actual_H1_graph_value_exterior_zero
#print axioms actual_ball_fermion_state
end LiebFiniteSpinSewing
