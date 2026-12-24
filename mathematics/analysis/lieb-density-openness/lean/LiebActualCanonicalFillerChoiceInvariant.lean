import LiebActualCanonicalPositiveJointEndpoint

/-! The literal canonical signed filler is an a.e. field determined
by its scalar root value class and positive radius. In particular
choosing a different physical root approximation witness cannot
change its value or any of its actual Cartesian weak jets. -/
set_option maxHeartbeats 1900000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

theorem actual_scalar_L2_zero_difference_ae_eq {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (f g : Y→ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (h : (∫ x,(f x-g x)^2 ∂μ)=0) : f=ᵐ[μ] g := by
  have hI := (memLp_two_iff_integrable_sq (hf.sub hg).aestronglyMeasurable).mp (hf.sub hg)
  have hz := (integral_eq_zero_iff_of_nonneg (fun x=>sq_nonneg (f x-g x)) hI).mp h
  filter_upwards [hz] with x hx
  exact sub_eq_zero.mp (pow_eq_zero hx)

theorem actual_canonical_filler_witness_invariant (Ω : Set E) (hΩ : IsOpen Ω)
    (A A' : ActualPhysicalRootApprox d) (hA : ActualRootDirichletSupported Ω A)
    (hA' : ActualRootDirichletSupported Ω A') (he : A.f=ᵐ[volume] A'.f)
    (ell : ℝ) (hℓ : 0<ell) :
    actualCanonicalLatticeFiller N A ell hℓ=ᵐ[volume] actualCanonicalLatticeFiller N A' ell hℓ ∧
    ∀ i:I,actualCanonicalLatticeFillerJet N A ell hℓ i=ᵐ[volume] actualCanonicalLatticeFillerJet N A' ell hℓ i := by
  have hS : (∫ x,(A.f x-A'.f x)^2)=0 := integral_eq_zero_of_ae (he.mono fun x hx=>by simp [hx])
  have hJ j : (∫ x,(A.df j x-A'.df j x)^2)=0 := integral_eq_zero_of_ae (by
    filter_upwards [he,actual_root_equality_jet_locality A A' j] with x hx hy
    simp [hy hx])
  have h := actual_canonical_physical_lattice_filler_joint_strong (N:=N) (fun _=>A) A' (fun _=>ell) ell ell hℓ
    (fun _=>le_rfl) le_rfl tendsto_const_nhds (by simpa only [hS] using (tendsto_const_nhds (x:=(0:ℝ))))
    (fun j=>by simpa only [hJ j] using (tendsto_const_nhds (x:=(0:ℝ))))
  let F := actualCanonicalLatticeFiller N A ell hℓ
  let G := actualCanonicalLatticeFiller N A' ell hℓ
  let DF := actualCanonicalLatticeFillerJet N A ell hℓ
  let DG := actualCanonicalLatticeFillerJet N A' ell hℓ
  have hDom := actual_physical_product_domain_open (N:=N) Ω hΩ
  have hF := actual_config_Dirichlet_graph_memLp _ _ _ ((actual_Dirichlet_graph_smooth_equiv _ hDom _ _).mpr
    (actual_canonical_filler_smooth_Dirichlet_graph Ω hΩ A hA ell hℓ))
  have hG := actual_config_Dirichlet_graph_memLp _ _ _ ((actual_Dirichlet_graph_smooth_equiv _ hDom _ _).mpr
    (actual_canonical_filler_smooth_Dirichlet_graph Ω hΩ A' hA' ell hℓ))
  have h1 : (∫ x,(F x-G x)^2)=0 := tendsto_nhds_unique (tendsto_const_nhds (x:=∫ x,(F x-G x)^2)) h.1
  have h2 i : (∫ x,(DF i x-DG i x)^2)=0 := tendsto_nhds_unique
    (tendsto_const_nhds (x:=∫ x,(DF i x-DG i x)^2)) (h.2 i)
  exact ⟨actual_scalar_L2_zero_difference_ae_eq volume F G hF.1 hG.1 h1,
    fun i=>actual_scalar_L2_zero_difference_ae_eq volume (DF i) (DG i) (hF.2 i) (hG.2 i) (h2 i)⟩

#print axioms actual_scalar_L2_zero_difference_ae_eq
#print axioms actual_canonical_filler_witness_invariant
end LiebFiniteSpinSewing
