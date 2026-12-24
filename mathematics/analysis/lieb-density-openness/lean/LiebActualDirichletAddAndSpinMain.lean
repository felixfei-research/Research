import LiebActualFiniteSpinSewnDensity

/-! Strong Dirichlet graphs add with the actual Cartesian jets.
The final spin-fibre sewing step therefore preserves the genuine smooth
Dirichlet closure, exact density and normalization, provided the retained
field and residual root have their specified graphs and orthogonal tube. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace ContDiff
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))
local notation "V" => ActualSpinFibre N s K

theorem actual_memLp_add_strong (P Q : ℕ→X→K) (p q : X→K)
    (hP : ∀ n,MemLp (P n) 2) (hQ : ∀ n,MemLp (Q n) 2) (hp : MemLp p 2) (hq : MemLp q 2)
    (hS : Tendsto (fun n=>∫ x,‖P n x-p x‖^2) atTop (𝓝 0))
    (hT : Tendsto (fun n=>∫ x,‖Q n x-q x‖^2) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,‖(P n x+Q n x)-(p x+q x)‖^2) atTop (𝓝 0) :=
  actual_L2_addition_from_strong volume P Q p q
    (fun n=>(hP n).aestronglyMeasurable) (fun n=>(hQ n).aestronglyMeasurable)
    hp.aestronglyMeasurable hq.aestronglyMeasurable
    (fun n=>(memLp_two_iff_integrable_sq_norm (hP n).aestronglyMeasurable).mp (hP n))
    (fun n=>(memLp_two_iff_integrable_sq_norm (hQ n).aestronglyMeasurable).mp (hQ n))
    ((memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp)
    ((memLp_two_iff_integrable_sq_norm hq.aestronglyMeasurable).mp hq) hS hT

def ActualPhysicalConfigApprox.add (F G : ActualPhysicalConfigApprox N d K) : ActualPhysicalConfigApprox N d K where
  value x := F.value x+G.value x
  jet i x := F.jet i x+G.jet i x
  approx n x := F.approx n x+G.approx n x
  approxJet n i x := F.approxJet n i x+G.approxJet n i x
  valueMem := F.valueMem.add G.valueMem
  jetMem i := (F.jetMem i).add (G.jetMem i)
  approxContinuous n := (F.approxContinuous n).add (G.approxContinuous n)
  approxJetContinuous n i := (F.approxJetContinuous n i).add (G.approxJetContinuous n i)
  approxCompact n := (F.approxCompact n).add (G.approxCompact n)
  approxJetCompact n i := (F.approxJetCompact n i).add (G.approxJetCompact n i)
  approxDerivative n i Y z t := (F.approxDerivative n i Y z t).add (G.approxDerivative n i Y z t)
  approxStrong := actual_memLp_add_strong _ _ _ _
    (fun n=>(F.approxContinuous n).memLp_of_hasCompactSupport (F.approxCompact n))
    (fun n=>(G.approxContinuous n).memLp_of_hasCompactSupport (G.approxCompact n))
    F.valueMem G.valueMem F.approxStrong G.approxStrong
  approxJetStrong i := actual_memLp_add_strong _ _ _ _
    (fun n=>(F.approxJetContinuous n i).memLp_of_hasCompactSupport (F.approxJetCompact n i))
    (fun n=>(G.approxJetContinuous n i).memLp_of_hasCompactSupport (G.approxJetCompact n i))
    (F.jetMem i) (G.jetMem i) (F.approxJetStrong i) (G.approxJetStrong i)

theorem actual_smooth_Dirichlet_graph_add (Ω : Set X)
    (v u : X→K) (w z : I→X→K)
    (hV : ActualConfigSmoothDirichletGraph Ω v w) (hU : ActualConfigSmoothDirichletGraph Ω u z) :
    ActualConfigSmoothDirichletGraph Ω (fun x=>v x+u x) (fun i x=>w i x+z i x) := by
  obtain ⟨F,rfl,rfl,hFs,hFa,hFd⟩ := hV
  obtain ⟨G,rfl,rfl,hGs,hGa,hGd⟩ := hU
  refine ⟨F.add G,rfl,rfl,?_,fun n=>(hFa n).add (hGa n),fun n i=>(hFd n i).add (hGd n i)⟩
  intro n
  obtain ⟨A,hA,hAΩ,hAz⟩ := hFs n
  obtain ⟨B,hB,hBΩ,hBz⟩ := hGs n
  refine ⟨A∪B,hA.union hB,union_subset hAΩ hBΩ,fun x hx=>?_⟩
  change F.approx n x+G.approx n x=0 ∧ ∀ i,F.approxJet n i x+G.approxJet n i x=0
  have hf := hAz x (fun h=>hx (Or.inl h))
  have hg := hBz x (fun h=>hx (Or.inr h))
  exact ⟨by rw [hf.1,hg.1,add_zero],fun i=>by rw [hf.2 i,hg.2 i,add_zero]⟩

theorem actual_finite_spin_sewn_smooth_Dirichlet_exact_density (Ω : Set E) (hΩ : IsOpen Ω)
    (g : X→V) (dg : I→X→V)
    (hg : ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain N Ω) g dg)
    (A : ActualPhysicalRootApprox d) (hA : ActualRootDirichletSupported Ω A)
    (ell : ℝ) (hℓ : 0<ell) (u : K) (hu : ‖u‖=1)
    (hTube : ∀ x,actualPhysicalConfigRadius x≤ell→g x (actualAllOneSpin N s)=0)
    (target : E→ℝ) (hTarget : ∀ᵐ x ∂volume,actualSpinPhysicalDensity g x+(A.f x)^2=(target x)^2)
    (hMass : (∫ x,(target x)^2)=((N+1:ℕ):ℝ)) :
    let T (x : X) := g x+actualSpinFillerInjection u (actualCanonicalLatticeFiller N A ell hℓ x)
    let DT (i : I) (x : X) := dg i x+actualSpinFillerInjection u (actualCanonicalLatticeFillerJet N A ell hℓ i x)
    ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain N Ω) T DT ∧
      (∀ᵐ x ∂volume,actualSpinPhysicalDensity T x=(target x)^2) ∧ (∫ x,‖T x‖^2)=1 := by
  have hgMem := (actual_config_Dirichlet_graph_memLp _ _ _
      ((actual_Dirichlet_graph_smooth_equiv _ (actual_physical_product_domain_open Ω hΩ) _ _).mpr hg)).1
  exact ⟨actual_smooth_Dirichlet_graph_add _ _ _ _ _ hg
    (actual_spin_embedded_filler_smooth_Dirichlet Ω hΩ A hA ell hℓ u),
    actual_spin_sewn_normalized g hgMem A ell hℓ u hu hTube target hTarget hMass⟩

#print axioms actual_memLp_add_strong
#print axioms ActualPhysicalConfigApprox.add
#print axioms actual_smooth_Dirichlet_graph_add
#print axioms actual_finite_spin_sewn_smooth_Dirichlet_exact_density
end LiebFiniteSpinSewing
