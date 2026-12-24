import LiebActualHardyShrinkingTube

/-! The symmetric version of the identical scalar Harriman
lattice filler is its literal absolute value (Hilbert norm).
Its actual weak jet is the norm derivative, with zero at nodes.
All support, density, strong continuity and small-filler estimates
survive without creating a new spin/statistics component. -/
set_option maxHeartbeats 2300000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d:ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

def actualBosonicLatticeFiller (N:ℕ) (A:ActualPhysicalRootApprox d) (ell:ℝ) (hℓ:0<ell) (x:Fin (N+1)→E) : ℝ :=
  |actualCanonicalLatticeFiller N A ell hℓ x|

def actualBosonicLatticeFillerJet (N:ℕ) (A:ActualPhysicalRootApprox d) (ell:ℝ) (hℓ:0<ell) (i:Fin (N+1)×Fin (d+1)) (x:Fin (N+1)→E) : ℝ :=
  inner ℝ (actualHilbertDirection (actualCanonicalLatticeFiller N A ell hℓ x)) (actualCanonicalLatticeFillerJet N A ell hℓ i x)

theorem actual_bosonic_filler_smooth_Dirichlet (Ω:Set E) (hΩ:IsOpen Ω) (A:ActualPhysicalRootApprox d)
    (hA:ActualRootDirichletSupported Ω A) (ell:ℝ) (hℓ:0<ell) :
    ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain N Ω)
      (actualBosonicLatticeFiller N A ell hℓ) (actualBosonicLatticeFillerJet N A ell hℓ) := by
  obtain ⟨F,hv,hj,hF⟩:=actual_canonical_filler_Dirichlet_graph (N:=N) Ω A hA ell hℓ
  have hh:=actual_config_Dirichlet_Hilbert_norm _ F hF
  apply (actual_Dirichlet_graph_smooth_equiv _ (actual_physical_product_domain_open Ω hΩ) _ _).mp
  have hv' : F.root=actualBosonicLatticeFiller N A ell hℓ := by
    funext x
    unfold ActualPhysicalConfigApprox.root actualBosonicLatticeFiller
    rw [hv,Real.norm_eq_abs]
  have hj' : F.rootJet=actualBosonicLatticeFillerJet N A ell hℓ := by
    funext i x
    unfold ActualPhysicalConfigApprox.rootJet actualBosonicLatticeFillerJet
    rw [hv,hj]
  rwa [hv',hj'] at hh

theorem actual_bosonic_filler_density_support_symmetry (A:ActualPhysicalRootApprox d) (ell:ℝ) (hℓ:0<ell) :
    (∀ᵐ x ∂volume,actualPhysicalScalarDensity (actualBosonicLatticeFiller N A ell hℓ) x=(A.f x)^2) ∧
    (∀ (σ:Equiv.Perm (Fin (N+1))) x,actualBosonicLatticeFiller N A ell hℓ (actualPhysicalPermute σ x)=actualBosonicLatticeFiller N A ell hℓ x) ∧
    (∀ x,ell<actualPhysicalConfigRadius x→actualBosonicLatticeFiller N A ell hℓ x=0) := by
  obtain ⟨C,hC,hCore⟩:=actual_canonical_physical_lattice_filler_core (N:=N) (d:=d)
  have h:=hCore A ell hℓ
  refine ⟨?_,?_,?_⟩
  · simpa only [actualPhysicalScalarDensity,actualBosonicLatticeFiller,sq_abs] using h.2.2.2.1
  · intro σ x
    unfold actualBosonicLatticeFiller
    have he:actualPhysicalPermute σ x=(fun i=>x (σ i)) := by funext i; exact actual_physical_permute_apply σ x i
    rw [he,h.2.2.2.2.1,abs_mul,actual_real_sign_abs,one_mul]
  · intro x hx
    simp [actualBosonicLatticeFiller,h.2.2.2.2.2.1 x hx]

theorem actual_bosonic_filler_jet_bound (A:ActualPhysicalRootApprox d) (ell:ℝ) (hℓ:0<ell) (i:I) (x:X) :
    |actualBosonicLatticeFillerJet N A ell hℓ i x|≤|actualCanonicalLatticeFillerJet N A ell hℓ i x| := by
  unfold actualBosonicLatticeFillerJet
  calc
    _≤‖actualHilbertDirection (actualCanonicalLatticeFiller N A ell hℓ x)‖*‖actualCanonicalLatticeFillerJet N A ell hℓ i x‖ := abs_real_inner_le_norm _ _
    _≤1*‖actualCanonicalLatticeFillerJet N A ell hℓ i x‖ := mul_le_mul_of_nonneg_right (actual_Hilbert_direction_bound _) (norm_nonneg _)
    _=_ := by simp [Real.norm_eq_abs]

theorem actual_bosonic_filler_joint_strong (Ω:Set E) (hΩ:IsOpen Ω)
    (A:ℕ→ActualPhysicalRootApprox d) (A0:ActualPhysicalRootApprox d)
    (hAdom:∀ n,ActualRootDirichletSupported Ω (A n)) (hA0dom:ActualRootDirichletSupported Ω A0)
    (hA:Tendsto (fun n=>∫ x,((A n).f x-A0.f x)^2) atTop (𝓝 0))
    (hAj:∀ j,Tendsto (fun n=>∫ x,((A n).df j x-A0.df j x)^2) atTop (𝓝 0))
    (ell:ℕ→ℝ) (ell0 a:ℝ) (ha:0<a) (hLo:∀ n,a≤ell n) (hLo0:a≤ell0)
    (hL:Tendsto ell atTop (𝓝 ell0)) :
    Tendsto (fun n=>∫ x,(actualBosonicLatticeFiller N (A n) (ell n) (ha.trans_le (hLo n)) x-
      actualBosonicLatticeFiller N A0 ell0 (ha.trans_le hLo0) x)^2) atTop (𝓝 0) ∧
    ∀ i,Tendsto (fun n=>∫ x,(actualBosonicLatticeFillerJet N (A n) (ell n) (ha.trans_le (hLo n)) i x-
      actualBosonicLatticeFillerJet N A0 ell0 (ha.trans_le hLo0) i x)^2) atTop (𝓝 0) := by
  choose F hFv hFj hFdom using fun n=>actual_canonical_filler_Dirichlet_graph (N:=N) Ω (A n) (hAdom n) (ell n) (ha.trans_le (hLo n))
  obtain ⟨G,hGv,hGj,hGdom⟩:=actual_canonical_filler_Dirichlet_graph (N:=N) Ω A0 hA0dom ell0 (ha.trans_le hLo0)
  have hS:=actual_canonical_physical_lattice_filler_joint_strong (N:=N) A A0 ell ell0 a ha hLo hLo0 hL hA hAj
  have hF:Tendsto (fun n=>∫ x,‖(F n).value x-G.value x‖^2) atTop (𝓝 0) := by simpa only [hFv,hGv,Real.norm_eq_abs,sq_abs] using hS.1
  have hJ i:Tendsto (fun n=>∫ x,‖(F n).jet i x-G.jet i x‖^2) atTop (𝓝 0) := by simpa only [hFj,hGj,Real.norm_eq_abs,sq_abs] using hS.2 i
  have hNorm:=actual_config_norm_joint_strong F G hF hJ
  simpa only [ActualPhysicalConfigApprox.root,ActualPhysicalConfigApprox.rootJet,Real.norm_eq_abs,hFv,hGv,hFj,hGj,
    actualBosonicLatticeFiller,actualBosonicLatticeFillerJet] using hNorm

theorem actual_bosonic_filler_small
    (A:ℕ→ActualPhysicalRootApprox d) (ell:ℕ→ℝ) (hℓ:∀ n,0<ell n)
    (hAM:Tendsto (fun n=>∫ x,((A n).f x)^2) atTop (𝓝 0))
    (hAS:Tendsto (fun n=>(∫ x,((A n).f x)^2)/(ell n)^2) atTop (𝓝 0))
    (hAG:Tendsto (fun n=>∑ j,∫ x,((A n).df j x)^2) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,(actualBosonicLatticeFiller N (A n) (ell n) (hℓ n) x)^2) atTop (𝓝 0) ∧
    ∀ i,Tendsto (fun n=>∫ x,(actualBosonicLatticeFillerJet N (A n) (ell n) (hℓ n) i x)^2) atTop (𝓝 0) := by
  have hK:=actual_canonical_filler_small (N:=N) A ell hℓ hAM hAS hAG
  refine ⟨by simpa only [actualBosonicLatticeFiller,sq_abs] using hK.1,?_⟩
  intro i
  apply squeeze_zero (fun _=>integral_nonneg fun _=>sq_nonneg _) _ (hK.2 i)
  intro n
  obtain ⟨C,hC,hCore⟩:=actual_canonical_physical_lattice_filler_core (N:=N) (d:=d)
  have hV:MemLp (actualCanonicalLatticeFiller N (A n) (ell n) (hℓ n)) 2 := (hCore (A n) (ell n) (hℓ n)).1
  have hJ:MemLp (actualCanonicalLatticeFillerJet N (A n) (ell n) (hℓ n) i) 2 := (hCore (A n) (ell n) (hℓ n)).2.1 i
  have hB:MemLp (actualBosonicLatticeFillerJet N (A n) (ell n) (hℓ n) i) 2 :=
    actual_Hilbert_unit_slot_memLp volume _ _
      (actual_Hilbert_direction_measurable volume _ hV.aestronglyMeasurable) (fun x=>actual_Hilbert_direction_bound _) hJ
  apply integral_mono ((memLp_two_iff_integrable_sq hB.aestronglyMeasurable).mp hB)
    ((memLp_two_iff_integrable_sq hJ.aestronglyMeasurable).mp hJ)
  intro x
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (actual_bosonic_filler_jet_bound (A n) (ell n) (hℓ n) i x)

#print axioms actual_bosonic_filler_smooth_Dirichlet
#print axioms actual_bosonic_filler_density_support_symmetry
#print axioms actual_bosonic_filler_jet_bound
#print axioms actual_bosonic_filler_joint_strong
#print axioms actual_bosonic_filler_small
end LiebFiniteSpinSewing
