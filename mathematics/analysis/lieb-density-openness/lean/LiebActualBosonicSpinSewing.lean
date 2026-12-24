import LiebActualBosonicFiller
/-! Positive-radius symmetric scalar filler in the real Hilbert spin fibre and literal sewing, with exact density and exchange. -/
set_option maxHeartbeats 2200000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "Y" => (Fin N→E)
local notation "I" => (Fin (N+1)×Fin (d+1))
local notation "V" => ActualSpinFibre N s K
local notation "J" => Fin (N+1)
local notation "B" => ActualSpinString N s
theorem actual_bosonic_spin_embedded_filler_smooth_Dirichlet [CompleteSpace K]
    (Ω : Set (Fin (d+1)→ℝ)) (hΩ : IsOpen Ω) (A : ActualPhysicalRootApprox d)
    (hA : ActualRootDirichletSupported Ω A) (ell : ℝ) (hℓ : 0<ell) (u : K) :
    ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain N Ω)
      (fun x=>actualSpinFillerInjection (N:=N) (s:=s) u (actualBosonicLatticeFiller N A ell hℓ x))
      (fun i x=>actualSpinFillerInjection (N:=N) (s:=s) u (actualBosonicLatticeFillerJet N A ell hℓ i x)) :=
  actual_smooth_Dirichlet_map_CLM _ _ _ _ (actual_bosonic_filler_smooth_Dirichlet Ω hΩ A hA ell hℓ)

theorem actual_bosonic_spin_sewn_density (g : X→V) (hg : MemLp g 2) (A : ActualPhysicalRootApprox d)
    (ell : ℝ) (hℓ : 0<ell) (u : K) (hu : ‖u‖=1)
    (hTube : ∀ x,actualPhysicalConfigRadius x≤ell→g x (actualAllOneSpin N s)=0 ) :
    let F := actualBosonicLatticeFiller N A ell hℓ
    let T (x : X) := g x+actualSpinFillerInjection u (F x)
    MemLp T 2 ∧ ∀ᵐ x ∂volume, actualSpinPhysicalDensity T x=actualSpinPhysicalDensity g x+(A.f x)^2 := by
  obtain ⟨C,hC,h⟩ := actual_canonical_physical_lattice_filler_core (N:=N) (d:=d)
  let F := actualBosonicLatticeFiller N A ell hℓ
  let T (x : X) := g x+actualSpinFillerInjection u (F x)
  have hF : MemLp F 2 := by
    simpa only [F,actualBosonicLatticeFiller,←Real.norm_eq_abs] using (h A ell hℓ).1.norm
  have hBos := actual_bosonic_filler_density_support_symmetry (N:=N) A ell hℓ
  have hD := hBos.1
  have hSupport := hBos.2.2
  have hT : MemLp T 2 := hg.add (hF.continuousLinearMap_comp (actualSpinFillerInjection u))
  refine ⟨hT,?_⟩
  have hEq (x : X) : ‖T x‖^2=‖g x‖^2+(F x)^2 := by
    apply actual_spin_sewing_no_interference _ u hu
    by_cases hx : actualPhysicalConfigRadius x≤ell
    · exact Or.inl (hTube x hx)
    · exact Or.inr (hSupport x (lt_of_not_ge hx))
  filter_upwards [actual_spin_density_slice g hg,actual_scalar_density_slice F hF,hD] with x hx hy hz
  change actualPhysicalScalarDensity F x=(A.f x)^2 at hz
  unfold actualPhysicalScalarDensity at hz
  unfold actualSpinPhysicalDensity
  change ((N+1:ℕ):ℝ)*(∫ y : Y,‖T (Fin.cons x y)‖^2)=((N+1:ℕ):ℝ)*(∫ y : Y,‖g (Fin.cons x y)‖^2)+(A.f x)^2
  simp_rw [hEq]
  rw [integral_add hx hy,mul_add,hz]

theorem actual_bosonic_spin_sewn_normalized (g : X→V) (hg : MemLp g 2) (A : ActualPhysicalRootApprox d)
    (ell : ℝ) (hℓ : 0<ell) (u : K) (hu : ‖u‖=1)
    (hTube : ∀ x,actualPhysicalConfigRadius x≤ell→g x (actualAllOneSpin N s)=0)
    (target : E→ℝ) (hTarget : ∀ᵐ x ∂volume,actualSpinPhysicalDensity g x+(A.f x)^2=(target x)^2)
    (hMass : (∫ x,(target x)^2)=((N+1:ℕ):ℝ)) :
    let T (x : X) := g x+actualSpinFillerInjection u (actualBosonicLatticeFiller N A ell hℓ x)
    (∀ᵐ x ∂volume,actualSpinPhysicalDensity T x=(target x)^2) ∧ (∫ x,‖T x‖^2)=1 := by
  let T (x : X) := g x+actualSpinFillerInjection u (actualBosonicLatticeFiller N A ell hℓ x)
  have h := actual_bosonic_spin_sewn_density g hg A ell hℓ u hu hTube
  have hd : ∀ᵐ x ∂volume,actualSpinPhysicalDensity T x=(target x)^2 := by
    filter_upwards [h.2,hTarget] with x hx ht
    exact hx.trans ht
  have hm := actual_spin_density_mass T h.1
  rw [integral_congr_ae hd,hMass] at hm
  refine ⟨hd,?_⟩
  have hn : 0<((N+1:ℕ):ℝ) := by positivity
  nlinarith only [hm,mul_pos hn hn]

theorem actual_bosonic_spin_embedded_filler_exchange
    (R : ActualPhysicalRootApprox d) (ell : ℝ) (hℓ : 0<ell) (u : K)
    (σ : Equiv.Perm J) (x : X) (a : ActualSpinString N s) :
    actualSpinFillerInjection u (actualBosonicLatticeFiller N R ell hℓ (actualPhysicalPermute σ x)) (fun i=>a (σ i)) =
    actualSpinFillerInjection u (actualBosonicLatticeFiller N R ell hℓ x) a := by
  rw [(actual_bosonic_filler_density_support_symmetry (N:=N) R ell hℓ).2.1 σ x]
  change actualSpinSingle (actualAllOneSpin N s) (actualBosonicLatticeFiller N R ell hℓ x • u) _=actualSpinSingle (actualAllOneSpin N s) (actualBosonicLatticeFiller N R ell hℓ x • u) a
  rw [actual_spin_single_apply,actual_spin_single_apply]
  by_cases h : a=actualAllOneSpin N s
  · rw [if_pos h,if_pos ((actual_allone_spin_permute_iff σ a).mpr h)]
  · rw [if_neg h,if_neg (fun h'=>h ((actual_allone_spin_permute_iff σ a).mp h'))]

theorem actual_bosonic_sewn_full_exchange (ell : ℝ) (hℓ : 0<ell) (R : ActualPhysicalRootApprox d)
    (v : X→V) (u : K) (σ : Equiv.Perm J)
    (h : ∀ᵐ x ∂volume,∀ a:B,v (actualPhysicalPermute σ x) (fun j=>a (σ j))=(1:ℝ) • v x a) :
    let T (x:X) : V := actualPhysicalSpinRetained ell v x+actualSpinFillerInjection u (actualBosonicLatticeFiller N R ell hℓ x)
    ∀ᵐ x ∂volume,∀ a:B,T (actualPhysicalPermute σ x) (fun j=>a (σ j))=(1:ℝ) • T x a := by
  filter_upwards [actual_retained_simultaneous_exchange ell v σ 1 h] with x hx a
  rw [PiLp.add_apply,PiLp.add_apply,smul_add,hx,one_smul,one_smul]
  exact congrArg (fun z=>actualPhysicalSpinRetained ell v x a+z)
    (actual_bosonic_spin_embedded_filler_exchange R ell hℓ u σ x a)
theorem actual_bosonic_spin_sewn_smooth_Dirichlet_exact_density (Ω : Set E) (hΩ : IsOpen Ω)
    (g : X→V) (dg : I→X→V)
    (hg : ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain N Ω) g dg)
    (A : ActualPhysicalRootApprox d) (hA : ActualRootDirichletSupported Ω A)
    (ell : ℝ) (hℓ : 0<ell) (u : K) (hu : ‖u‖=1)
    (hTube : ∀ x,actualPhysicalConfigRadius x≤ell→g x (actualAllOneSpin N s)=0)
    (target : E→ℝ) (hTarget : ∀ᵐ x ∂volume,actualSpinPhysicalDensity g x+(A.f x)^2=(target x)^2)
    (hMass : (∫ x,(target x)^2)=((N+1:ℕ):ℝ)) :
    let T (x : X) := g x+actualSpinFillerInjection u (actualBosonicLatticeFiller N A ell hℓ x)
    let DT (i : I) (x : X) := dg i x+actualSpinFillerInjection u (actualBosonicLatticeFillerJet N A ell hℓ i x)
    ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain N Ω) T DT ∧
      (∀ᵐ x ∂volume,actualSpinPhysicalDensity T x=(target x)^2) ∧ (∫ x,‖T x‖^2)=1 := by
  have hgMem := (actual_config_Dirichlet_graph_memLp _ _ _
      ((actual_Dirichlet_graph_smooth_equiv _ (actual_physical_product_domain_open Ω hΩ) _ _).mpr hg)).1
  exact ⟨actual_smooth_Dirichlet_graph_add _ _ _ _ _ hg
    (actual_bosonic_spin_embedded_filler_smooth_Dirichlet Ω hΩ A hA ell hℓ u),
    actual_bosonic_spin_sewn_normalized g hgMem A ell hℓ u hu hTube target hTarget hMass⟩


#print axioms actual_bosonic_spin_embedded_filler_smooth_Dirichlet
#print axioms actual_bosonic_spin_sewn_density
#print axioms actual_bosonic_spin_sewn_normalized
#print axioms actual_bosonic_spin_embedded_filler_exchange
#print axioms actual_bosonic_sewn_full_exchange
#print axioms actual_bosonic_spin_sewn_smooth_Dirichlet_exact_density
end LiebFiniteSpinSewing
