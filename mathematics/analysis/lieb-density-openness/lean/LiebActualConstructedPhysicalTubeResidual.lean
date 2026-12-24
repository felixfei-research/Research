import LiebActualRootConfigAndPair

/-! The literal residual w=sqrt(w0²+rho_B) of Section 4 now has a
constructed physical Dirichlet root with actual mass and kinetic bounds.
Combined with the exact spin tube/orthogonal filler this gives the positive
E sewing for a supplied old residual w0, without an admissibility or density
assumption on the new residual root. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))
local notation "V" => ActualSpinFibre N s K

def actualScaledPhysicalRoot (F : ActualPhysicalRootApprox d) (a : ℝ) : ActualPhysicalRootApprox d :=
  F.multiply (fun _=>a) (fun _ _=>0) continuous_const (fun _=>continuous_const)
    (fun _ _ t=>hasDerivAt_const t a) ‖a‖ 0 (norm_nonneg _) (le_refl _)
    (fun _=>le_rfl) (fun _ _=>by simp)

theorem actual_scaled_root_formula (F : ActualPhysicalRootApprox d) (a : ℝ) :
    (actualScaledPhysicalRoot F a).f=(fun x=>a*F.f x) ∧
      (actualScaledPhysicalRoot F a).df=(fun j x=>a*F.df j x) := by
  constructor
  · rfl
  · funext j x
    change a*F.df j x+0*F.f x=_
    ring

theorem actual_scaled_root_supported (Ω : Set E) (F : ActualPhysicalRootApprox d) (a : ℝ)
    (hF : ActualRootDirichletSupported Ω F) : ActualRootDirichletSupported Ω (actualScaledPhysicalRoot F a) := by
  intro n
  obtain ⟨S,hS,hSub,hz⟩ := hF n
  refine ⟨S,hS,hSub,fun x hx=>?_⟩
  have h := hz x hx
  change a*F.approx n x=0 ∧ ∀ j,a*F.approxJet n j x+0*F.approx n x=0
  exact ⟨by rw [h.1,mul_zero],fun j=>by rw [h.1,h.2 j,mul_zero,mul_zero,add_zero]⟩

theorem actual_physical_spin_tube_residual_root (Ω : Set E) (hΩ : IsOpen Ω)
    (v : X→V) (w : I→X→V)
    (h : ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain N Ω) v w)
    (ell : ℝ) (hℓ : 0<ell) (W0 : ActualPhysicalRootApprox d)
    (hW0 : ActualRootDirichletSupported Ω W0) :
    let B := actualPhysicalSpinRemoved ell v
    let DB := actualPhysicalSpinRemovedJet ell v w
    ∃ A : ActualPhysicalRootApprox d,ActualRootDirichletSupported Ω A ∧
      (∀ᵐ x ∂volume,(A.f x)^2=(W0.f x)^2+actualSpinPhysicalDensity B x) ∧
      (∫ x,(A.f x)^2)=(∫ x,(W0.f x)^2)+((N+1:ℕ):ℝ)*(∫ x,‖B x‖^2) ∧
      (∑ j,∫ x,(A.df j x)^2)≤
        (∑ j,∫ x,(W0.df j x)^2)+((N+1:ℕ):ℝ)*(∑ j,∫ x,‖DB (0,j) x‖^2) := by
  let B := actualPhysicalSpinRemoved ell v
  let DB := actualPhysicalSpinRemovedJet ell v w
  have hDom := actual_physical_product_domain_open (N:=N) Ω hΩ
  have hB := (actual_physical_spin_tube_graphs _ hDom v w h ell hℓ).1
  obtain ⟨G,hv,hw,hG⟩ := (actual_Dirichlet_graph_smooth_equiv _ hDom _ _).mpr hB
  obtain ⟨R,hR,hf,hm,hE⟩ := actual_physical_head_marginal_Dirichlet_root Ω G hG
  rw [hv] at hf hm
  rw [hw] at hE
  let a := Real.sqrt ((N+1:ℕ):ℝ)
  have ha : a^2=((N+1:ℕ):ℝ) := Real.sq_sqrt (by positivity)
  let S := actualScaledPhysicalRoot R a
  have hS := actual_scaled_root_supported Ω R a hR
  have hSf : ∀ᵐ x ∂volume,(S.f x)^2=actualSpinPhysicalDensity B x := by
    filter_upwards [hf] with x hx
    change (a*R.f x)^2=_
    rw [mul_pow,ha,hx,actualSpinPhysicalDensity]
  have hSm : (∫ x,(S.f x)^2)=((N+1:ℕ):ℝ)*(∫ x,‖B x‖^2) := by
    change (∫ x,(a*R.f x)^2)=_
    simp_rw [mul_pow,ha,integral_const_mul,hm]
    rfl
  have hSE : (∑ j,∫ x,(S.df j x)^2)≤((N+1:ℕ):ℝ)*(∑ j,∫ x,‖DB (0,j) x‖^2) := by
    rw [(actual_scaled_root_formula R a).2]
    simp_rw [mul_pow,ha,integral_const_mul,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hE (by positivity)
  let P : Fin 2→ActualPhysicalRootApprox d := ![W0,S]
  have hP (k : Fin 2) : ActualRootDirichletSupported Ω (P k) := by
    fin_cases k
    · exact hW0
    · exact hS
  obtain ⟨A,hA,hAf,hAm,hAe⟩ := actual_two_root_Dirichlet_norm Ω P hP
  refine ⟨A,hA,?_,?_,?_⟩
  · filter_upwards [hAf,hSf] with x hx hxS
    simpa [P,Fin.sum_univ_two,hxS] using hx
  · simpa [P,Fin.sum_univ_two,hSm] using hAm
  · simp only [P,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one] at hAe
    rw [Finset.sum_add_distrib] at hAe
    exact hAe.trans (add_le_add_left hSE _)

theorem actual_physical_tube_sew_constructed_residual
    (Ω : Set E) (hΩ : IsOpen Ω)
    (v : X→V) (w : I→X→V)
    (h : ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain N Ω) v w)
    (ell : ℝ) (hℓ : 0<ell) (target : E→ℝ) (W0 : ActualPhysicalRootApprox d)
    (hW0 : ActualRootDirichletSupported Ω W0)
    (hOld : ∀ᵐ x ∂volume,actualSpinPhysicalDensity v x+(W0.f x)^2=(target x)^2)
    (u : K) (hu : ‖u‖=1) (hMass : (∫ x,(target x)^2)=((N+1:ℕ):ℝ)) :
    ∃ A : ActualPhysicalRootApprox d,ActualRootDirichletSupported Ω A ∧
      let G := actualPhysicalSpinRetained ell v
      let DG := actualPhysicalSpinRetainedJet ell v w
      let T (x : X) := G x+actualSpinFillerInjection u (actualCanonicalLatticeFiller N A ell hℓ x)
      let DT (i : I) (x : X) := DG i x+actualSpinFillerInjection u (actualCanonicalLatticeFillerJet N A ell hℓ i x)
      ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain N Ω) T DT ∧
        (∀ᵐ x ∂volume,actualSpinPhysicalDensity T x=(target x)^2) ∧ (∫ x,‖T x‖^2)=1 := by
  obtain ⟨A,hA,hAf,_,_⟩ := actual_physical_spin_tube_residual_root Ω hΩ v w h ell hℓ W0 hW0
  exact ⟨A,hA,actual_physical_tube_final_sewing Ω hΩ v w h ell hℓ target W0.f hOld A hA hAf u hu hMass⟩

#print axioms actual_scaled_root_formula
#print axioms actual_scaled_root_supported
#print axioms actual_physical_spin_tube_residual_root
#print axioms actual_physical_tube_sew_constructed_residual
end LiebFiniteSpinSewing
