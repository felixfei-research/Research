import LiebActualBosonicDiagonalEndpoint

/-! A single explicit map on the verified physical input data:
exactly the original wave at the diagonal, otherwise the retained
literal product plus a canonical residual filler. Classical choice
is only a witness of the same canonical nonnegative root graph. -/
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {m d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (m+2)→E)
local notation "J" => Fin (m+2)
local notation "I" => (J×Fin (d+1))
local notation "V" => ActualSpinFibre (m+1) s K
local notation "B" => ActualSpinString (m+1) s
local notation "Q" => (Fin (m+1)→Fin 2)
local notation "Q0" => (fun _ : Fin (m+1)=>(0:Fin 2))

structure ActualBosonicDensityLiftInput (Ω : Set E) where
  F : ActualPhysicalConfigApprox (m+1) d V
  r : ActualPhysicalRootApprox d
  t : ActualPhysicalRootApprox d
  Fdom : ActualConfigDirichletSupported (actualPhysicalProductDomain (m+1) Ω) F
  rdom : ActualRootDirichletSupported Ω r
  tdom : ActualRootDirichletSupported Ω t
  rnonneg : ∀ x,0≤r.f x
  tnonneg : ∀ x,0≤t.f x
  rmass : (∫ x,(r.f x)^2)=((m+2:ℕ):ℝ)
  tmass : (∫ x,(t.f x)^2)=((m+2:ℕ):ℝ)
  density : ∀ᵐ x ∂volume,(r.f x)^2=actualSpinPhysicalDensity F.value x
  exchange : ∀ σ : Equiv.Perm J,∀ᵐ x ∂volume,∀ b : B,
    F.value (actualPhysicalPermute σ x) (fun j=>b (σ j))=(1:ℝ) • F.value x b

local notation "D" => ActualBosonicDensityLiftInput (m:=m) (s:=s) (K:=K)

def ActualBosonicDensityLiftInput.energy {Ω : Set E} (p : D Ω) := actualRootSlackE p.r p.t
def ActualBosonicDensityLiftInput.delta {Ω : Set E} (p : D Ω) := actualRootSlackDelta p.r p.t
def ActualBosonicDensityLiftInput.ell {Ω : Set E} (p : D Ω) := actualRootSlackRadius p.r p.t

theorem actual_bosonic_lift_input_positive_params {Ω : Set E} (p : D Ω) (hE : 0<p.energy) :
    0<p.delta ∧ p.delta≤1 ∧ 0<p.ell :=
  ⟨lt_min (by norm_num) (Real.sqrt_pos.mpr hE),(min_le_left _ _).trans (by norm_num),
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hE)⟩

theorem actual_bosonic_lift_head_graphs {Ω : Set E} (hΩ : IsOpen Ω) (p : D Ω) (hE : 0<p.energy) :
    ∃ w : Q→I→X→V,∀ β,ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain (m+1) Ω)
        (actualPhysicalHeadKeptComponent p.delta p.r.f p.t.f p.F.value β) (w β) := by
  have hp := actual_bosonic_lift_input_positive_params p hE
  choose U hUv hUj hUdom using fun β : Q=>actual_unregularized_all_slot_graph (actualPhysicalProductDomain (m+1) Ω)
      p.F p.Fdom p.r p.t p.rnonneg p.tnonneg p.density (fun _=>1) (by intro σ; norm_num) p.exchange p.delta hp.1 hp.2.1 (actualHeadWord β)
  refine ⟨fun β=>(U β).jet,fun β=>?_⟩
  have h := (hUv β).trans (actual_head_kept_word_value _ _ _ _ _)
  exact (actual_Dirichlet_graph_smooth_equiv _ (actual_physical_product_domain_open Ω hΩ) _ _).mp
    ⟨U β,h,rfl,hUdom β⟩

theorem actual_bosonic_lift_canonical_residual_exists {Ω : Set E} (hΩ : IsOpen Ω) (p : D Ω) (hE : 0<p.energy) :
    ∃ A : ActualPhysicalRootApprox d,ActualRootDirichletSupported Ω A ∧
      A.f=ᵐ[volume] actualCanonicalResidualValue p.delta p.ell p.r.f p.t.f p.F.value := by
  have hp := actual_bosonic_lift_input_positive_params p hE
  obtain ⟨w,hU⟩ := actual_bosonic_lift_head_graphs hΩ p hE
  exact actual_canonical_residual_graph Ω hΩ p.delta p.ell hp.1 hp.2.1 hp.2.2 p.r p.t p.rnonneg p.tnonneg
    ⟨p.rdom,p.tdom⟩ p.F.value w hU

def actualBosonicLiftResidual {Ω : Set E} (hΩ : IsOpen Ω) (p : D Ω) (hE : 0<p.energy) : ActualPhysicalRootApprox d :=
  Classical.choose (actual_bosonic_lift_canonical_residual_exists hΩ p hE)

theorem actual_bosonic_lift_residual_spec {Ω : Set E} (hΩ : IsOpen Ω) (p : D Ω) (hE : 0<p.energy) :
    ActualRootDirichletSupported Ω (actualBosonicLiftResidual hΩ p hE) ∧
    (actualBosonicLiftResidual hΩ p hE).f=ᵐ[volume] actualCanonicalResidualValue p.delta p.ell p.r.f p.t.f p.F.value :=
  Classical.choose_spec (actual_bosonic_lift_canonical_residual_exists hΩ p hE)

def actualBosonicLiftWave {Ω : Set E} (hΩ : IsOpen Ω) (p : D Ω) (u : K) : X→V :=
  if hE : 0<p.energy then
    actualBosonicSewnWave p.ell (actual_bosonic_lift_input_positive_params p hE).2.2
      (actualPhysicalHeadKeptComponent p.delta p.r.f p.t.f p.F.value Q0)
      (actualBosonicLiftResidual hΩ p hE) u
  else p.F.value

theorem actual_bosonic_lift_wave_diagonal {Ω : Set E} (hΩ : IsOpen Ω) (p : D Ω) (u : K) (he : p.r.f=ᵐ[volume] p.t.f) :
    actualBosonicLiftWave hΩ p u=p.F.value := by
  have hE : p.energy=0 := actual_root_slack_E_eq_zero p.r p.t he
  unfold actualBosonicLiftWave
  rw [dif_neg (by rw [hE]; exact lt_irrefl _)]

theorem actual_bosonic_lift_wave_graph_exists {Ω : Set E} (hΩ : IsOpen Ω) (p : D Ω) (u : K) (hu : ‖u‖=1) :
    ∃ DT : I→X→V,ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain (m+1) Ω) (actualBosonicLiftWave hΩ p u) DT ∧
      (∀ᵐ x ∂volume,actualSpinPhysicalDensity (actualBosonicLiftWave hΩ p u) x=(p.t.f x)^2) ∧
      (∫ x,‖actualBosonicLiftWave hΩ p u x‖^2)=1 ∧
      ∀ σ : Equiv.Perm J,∀ᵐ x ∂volume,∀ a : B,
        actualBosonicLiftWave hΩ p u (actualPhysicalPermute σ x) (fun j=>a (σ j))=
          (1:ℝ) • actualBosonicLiftWave hΩ p u x a := by
  by_cases hE : 0<p.energy
  · have hp := actual_bosonic_lift_input_positive_params p hE
    obtain ⟨w,hU⟩ := actual_bosonic_lift_head_graphs hΩ p hE
    have hA := actual_bosonic_lift_residual_spec hΩ p hE
    let DT := actualBosonicSewnJet p.ell hp.2.2 (actualPhysicalHeadKeptComponent p.delta p.r.f p.t.f p.F.value Q0)
      (w Q0) (actualBosonicLiftResidual hΩ p hE) u
    refine ⟨DT,?_⟩
    unfold actualBosonicLiftWave
    rw [dif_pos hE]
    exact actual_bosonic_fixed_sewing Ω hΩ p.delta p.ell hp.1.le hp.2.1 hp.2.2 p.r.f p.t.f p.F.value
      p.rnonneg p.tnonneg p.density p.exchange w hU _ hA.1 hA.2 u hu p.tmass
  · have h0 : p.energy=0 := le_antisymm (le_of_not_gt hE) (actual_root_slack_E_bounds p.r p.t).2.2.1
    have he := actual_root_slack_E_zero_implies_eq p.r p.t h0
    have hDensity : ∀ᵐ x ∂volume,actualSpinPhysicalDensity p.F.value x=(p.t.f x)^2 := by
      filter_upwards [p.density,he] with x hx hy
      rw [←hx,hy]
    have hm := actual_spin_density_mass p.F.value p.F.valueMem
    have heMass : (∫ x,actualSpinPhysicalDensity p.F.value x)=((m+2:ℕ):ℝ) := (integral_congr_ae hDensity).trans p.tmass
    have hM : (∫ x,‖p.F.value x‖^2)=1 := by
      rw [heMass] at hm
      exact (mul_left_cancel₀ (by positivity : (((m+1+1:ℕ):ℝ))≠0)) (by push_cast at hm ⊢; linarith only [hm])
    rw [actual_bosonic_lift_wave_diagonal hΩ p u he]
    exact ⟨p.F.jet,(actual_Dirichlet_graph_smooth_equiv _ (actual_physical_product_domain_open Ω hΩ) _ _).mp
      ⟨p.F,rfl,rfl,p.Fdom⟩,hDensity,hM,p.exchange⟩

def actualBosonicLiftJet {Ω : Set E} (hΩ : IsOpen Ω) (p : D Ω) (u : K) (hu : ‖u‖=1) : I→X→V :=
  Classical.choose (actual_bosonic_lift_wave_graph_exists hΩ p u hu)

theorem actual_bosonic_lift_wave_valid {Ω : Set E} (hΩ : IsOpen Ω) (p : D Ω) (u : K) (hu : ‖u‖=1) :
    ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain (m+1) Ω) (actualBosonicLiftWave hΩ p u) (actualBosonicLiftJet hΩ p u hu) ∧
      (∀ᵐ x ∂volume,actualSpinPhysicalDensity (actualBosonicLiftWave hΩ p u) x=(p.t.f x)^2) ∧
      (∫ x,‖actualBosonicLiftWave hΩ p u x‖^2)=1 ∧
      ∀ σ : Equiv.Perm J,∀ᵐ x ∂volume,∀ a : B,
        actualBosonicLiftWave hΩ p u (actualPhysicalPermute σ x) (fun j=>a (σ j))=
          (1:ℝ) • actualBosonicLiftWave hΩ p u x a :=
  Classical.choose_spec (actual_bosonic_lift_wave_graph_exists hΩ p u hu)

#print axioms actual_bosonic_lift_input_positive_params
#print axioms actual_bosonic_lift_head_graphs
#print axioms actual_bosonic_lift_canonical_residual_exists
#print axioms actual_bosonic_lift_residual_spec
#print axioms actual_bosonic_lift_wave_diagonal
#print axioms actual_bosonic_lift_wave_graph_exists
#print axioms actual_bosonic_lift_wave_valid
end LiebFiniteSpinSewing
