import LiebActualH1BosonStates

/-! Actual forward density-root map between the genuine H¹₀ state
subspaces, with continuity in their standard L²-jet topologies. -/
set_option maxHeartbeats 2500000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {m d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "S" => ActualBosonState m d s K
local notation "R" => ActualDensityState m d

theorem actual_boson_root_exists {Ω : Set E} (p:S Ω) :
    ∃ A : ActualPhysicalRootApprox d,ActualRootDirichletSupported Ω A ∧
      (∀ x,0≤A.f x) ∧ A.f=ᵐ[volume] actualSpinDensityRootValue (actualBosonRep p).value := by
  obtain ⟨G,hG,hGf⟩ := actual_spin_density_nonnegative_root_graph Ω (actualBosonRep p) (actual_boson_rep_spec p).1
  have hNN : ∀ᵐ x ∂volume,0≤G.f x := by
    filter_upwards [hGf] with x hx
    rw [hx]
    exact Real.sqrt_nonneg _
  let A := actualNonnegativeRootRepresentative G hNN
  have hA := actual_nonnegative_root_rep_spec G hNN
  exact ⟨A,actual_nonnegative_root_rep_supported Ω G hNN hG,hA.1,hA.2.1.trans hGf⟩

def actualBosonRoot {Ω : Set E} (p:S Ω) := Classical.choose (actual_boson_root_exists p)

theorem actual_boson_root_spec {Ω : Set E} (p:S Ω) :
    ActualRootDirichletSupported Ω (actualBosonRoot p) ∧
    (∀ x,0≤(actualBosonRoot p).f x) ∧
    (actualBosonRoot p).f=ᵐ[volume] actualSpinDensityRootValue (actualBosonRep p).value ∧
    (∀ᵐ x ∂volume,((actualBosonRoot p).f x)^2=actualSpinPhysicalDensity (actualBosonRep p).value x) ∧
    (∫ x,((actualBosonRoot p).f x)^2)=((m+2:ℕ):ℝ) := by
  have h : ActualRootDirichletSupported Ω (actualBosonRoot p) ∧
      (∀ x,0≤(actualBosonRoot p).f x) ∧ (actualBosonRoot p).f=ᵐ[volume] actualSpinDensityRootValue (actualBosonRep p).value := Classical.choose_spec (actual_boson_root_exists p)
  have hs : ∀ᵐ x ∂volume,((actualBosonRoot p).f x)^2=actualSpinPhysicalDensity (actualBosonRep p).value x := by
    filter_upwards [h.2.2] with x hx
    rw [hx,actual_spin_density_root_value_square]
  have hm := actual_spin_density_mass (actualBosonRep p).value (actualBosonRep p).valueMem
  rw [(actual_boson_rep_spec p).2.2.1,mul_one] at hm
  refine ⟨h.1,h.2.1,h.2.2,hs,?_⟩
  exact (integral_congr_ae hs).trans (by simpa only [Nat.add_assoc] using hm)

theorem actual_boson_root_strong {Ω : Set E} {p:S Ω} {P:ℕ→S Ω}
    (h : Tendsto P atTop (𝓝 p)) :
    Tendsto (fun n=>∫ x,((actualBosonRoot (P n)).f x-(actualBosonRoot p).f x)^2) atTop (𝓝 0) ∧
    ∀ j,Tendsto (fun n=>∫ x,((actualBosonRoot (P n)).df j x-(actualBosonRoot p).df j x)^2) atTop (𝓝 0) := by
  obtain ⟨hV,hJ⟩ := actual_boson_rep_strong h
  exact actual_spin_density_root_any_choice_joint Ω _ _ (fun n=>(actual_boson_rep_spec (P n)).1)
    (actual_boson_rep_spec p).1 hV (fun j=>hJ (0,j)) _ _
    (fun n=>(actual_boson_root_spec (P n)).2.2.1) (actual_boson_root_spec p).2.2.1

def actualBosonicDensityMap {Ω : Set E} (hΩ:IsOpen Ω) (p:S Ω) : R Ω := by
  let A:=actualBosonRoot p
  have hA:=actual_boson_root_spec p
  refine ⟨A.singletonConfig.ambient,?_,?_,?_⟩
  · exact actual_supported_graph_ambient_in_H1_zero _ (actual_physical_product_domain_open Ω hΩ) _ (actual_root_singleton_supported Ω A hA.1)
  · exact actual_root_singleton_ambient_nonnegative A _ rfl hA.2.1
  · exact (actual_root_singleton_ambient_mass A _ rfl).symm.trans hA.2.2.2.2

theorem actual_bosonic_density_map_continuous {Ω : Set E} (hΩ:IsOpen Ω) :
    Continuous (actualBosonicDensityMap (m:=m) (s:=s) (K:=K) hΩ) := by
  rw [continuous_iff_seqContinuous]
  intro P p hP
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun n=>(actualBosonRoot (P n)).singletonConfig.ambient) atTop (𝓝 (actualBosonRoot p).singletonConfig.ambient)
  exact (actual_root_singleton_strong_iff _ _).mpr (actual_boson_root_strong hP)

#print axioms actual_boson_root_exists
#print axioms actual_boson_root_spec
#print axioms actual_boson_root_strong
#print axioms actual_bosonic_density_map_continuous
end LiebFiniteSpinSewing
