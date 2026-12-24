import LiebActualSewingPermutation

/-! The diagonal sewing endpoint with the exact fermionic permutation
character. Full simultaneous particle-spin exchange holds for the
canonical sewn wave, beyond the first swap needed in the norm proof. -/
set_option maxHeartbeats 2400000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {m d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "Z" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (m+2)→Z)
local notation "J" => Fin (m+2)
local notation "I" => (J×Fin (d+1))
local notation "V" => ActualSpinFibre (m+1) s K
local notation "Q" => (Fin (m+1)→Fin 2)
local notation "Q0" => (fun _ : Fin (m+1)=>(0:Fin 2))
local notation "Q'" => {β : Q // β≠Q0}

theorem actual_fermionic_diagonal_sewing_full_exchange (Ω : Set Z) (hΩ : IsOpen Ω)
    (F : ℕ→ActualPhysicalConfigApprox (m+1) d V) (F0 : ActualPhysicalConfigApprox (m+1) d V)
    (hFdom : ∀ n,ActualConfigDirichletSupported (actualPhysicalProductDomain (m+1) Ω) (F n))
    (hF0dom : ActualConfigDirichletSupported (actualPhysicalProductDomain (m+1) Ω) F0)
    (r t : ℕ→ActualPhysicalRootApprox d) (r0 : ActualPhysicalRootApprox d)
    (hRoots : ∀ n,ActualRootDirichletSupported Ω (r n) ∧ ActualRootDirichletSupported Ω (t n))
    (hOff : ∀ n,¬((r n).f=ᵐ[volume] (t n).f))
    (hr : ∀ n x,0≤(r n).f x) (ht : ∀ n x,0≤(t n).f x) (hr0 : ∀ x,0≤r0.f x)
    (hRmass : ∀ n,(∫ x,((r n).f x)^2)=((m+2:ℕ):ℝ))
    (hTmass : ∀ n,(∫ x,((t n).f x)^2)=((m+2:ℕ):ℝ))
    (hRf : Tendsto (fun n=>∫ x,((r n).f x-r0.f x)^2) atTop (𝓝 0))
    (hTf : Tendsto (fun n=>∫ x,((t n).f x-r0.f x)^2) atTop (𝓝 0))
    (hRj : ∀ j,Tendsto (fun n=>∫ x,((r n).df j x-r0.df j x)^2) atTop (𝓝 0))
    (hTj : ∀ j,Tendsto (fun n=>∫ x,((t n).df j x-r0.df j x)^2) atTop (𝓝 0))
    (hR : ∀ n,∀ᵐ x ∂volume,((r n).f x)^2=actualSpinPhysicalDensity (F n).value x)
    (hR0 : ∀ᵐ x ∂volume,(r0.f x)^2=actualSpinPhysicalDensity F0.value x)
    (hF : Tendsto (fun n=>∫ x,‖(F n).value x-F0.value x‖^2) atTop (𝓝 0))
    (hFj : ∀ i,Tendsto (fun n=>∫ x,‖(F n).jet i x-F0.jet i x‖^2) atTop (𝓝 0))
    (hLaw : ∀ n σ,∀ᵐ x ∂volume,∀ b : ActualSpinString (m+1) s,(F n).value (actualPhysicalPermute σ x) (fun j=>b (σ j))=actualRealPermutationSign σ • (F n).value x b)
    (hLaw0 : ∀ σ,∀ᵐ x ∂volume,∀ b : ActualSpinString (m+1) s,F0.value (actualPhysicalPermute σ x) (fun j=>b (σ j))=actualRealPermutationSign σ • F0.value x b)
    (u : K) (hu : ‖u‖=1) :
    ∃ T : ℕ→X→V, ∃ DT : ℕ→I→X→V,
      (∀ n,ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain (m+1) Ω) (T n) (DT n) ∧
        (∀ᵐ x ∂volume,actualSpinPhysicalDensity (T n) x=((t n).f x)^2) ∧ (∫ x,‖T n x‖^2)=1) ∧
      (∀ n σ,∀ᵐ x ∂volume,∀ a : ActualSpinString (m+1) s,T n (actualPhysicalPermute σ x) (fun j=>a (σ j))=actualRealPermutationSign σ • T n x a) ∧
      Tendsto (fun n=>∫ x,‖T n x-F0.value x‖^2) atTop (𝓝 0) ∧
      ∀ i,Tendsto (fun n=>∫ x,‖DT n i x-F0.jet i x‖^2) atTop (𝓝 0) := by
  let sgn : Equiv.Perm J→ℝ := actualRealPermutationSign
  have hs : ∀ σ,|sgn σ|=1 := actual_real_sign_abs
  have hsgn : sgn (Equiv.swap (0:J) 1)= -1 := actual_first_swap_sign
  have hE := actual_root_slack_diagonal_scalars r t r0 hr ht hr0 hRf hTf hRj hTj hOff
  obtain ⟨b,hB,hBm,hBscale,hBgrad⟩ := actual_slack_diagonal_constructed_B_graph Ω r t r0
    hRoots hr ht hr0 hOff ((m+2:ℕ):ℝ) (by positivity) hTmass hRf hTf hRj hTj
  obtain ⟨w,hU,hUv,hUj⟩ := actual_head_kept_diagonal_graphs Ω hΩ F F0 hFdom r t r0 hOff hr ht hr0
    hRf hTf hRj hTj hR hR0 hF hFj sgn hs hLaw hLaw0
  have hUgrad (β:Q') (j:Fin (d+1)) : Tendsto (fun n=>∫ x,‖w n β.val (0,j) x‖^2) atTop (𝓝 0) := by
    simpa [β.property] using hUj β.val (0,j)
  have h0 : ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain (m+1) Ω) F0.value F0.jet :=
    (actual_Dirichlet_graph_smooth_equiv _ (actual_physical_product_domain_open Ω hΩ) _ _).mp ⟨F0,rfl,rfl,hF0dom⟩
  have hS := hUv Q0
  have hSd i := hUj Q0 i
  obtain ⟨A,hA,hEnd⟩ := actual_fermionic_sewing_from_slack_graphs Ω hΩ
    (fun n=>(r n).f) (fun n=>(t n).f) (fun n=>(F n).value) w
    (fun n=>actualRootSlackE (r n) (t n)) hE.1 hE.2
    hr ht (fun n=>(r n).fMeasure) (fun n=>(t n).fMeasure) (fun n=>(r n).fMem) (fun n=>(t n).fMem) (fun n=>(F n).valueMem)
    hR sgn hs hsgn hLaw hRmass hTmass (fun n=>(actual_root_slack_E_bounds (r n) (t n)).2.2.2.1)
    b (fun n=>(hB n).1) (fun n=>Eventually.of_forall fun x=>congrFun (hB n).2.1 x) hBgrad hU hUgrad
    F0.value F0.jet h0 (by simpa only [if_true,one_smul,actualRootSlackDelta] using hS)
    (fun i=>by simpa only [if_true,one_smul] using hSd i) u hu
  let ell n := actualRootSlackRadius (r n) (t n)
  let hℓ n : 0<ell n := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hE.1 n))
  let U0 n := actualPhysicalHeadKeptComponent (actualRootSlackDelta (r n) (t n)) (r n).f (t n).f (F n).value Q0
  let T n (x:X) := actualPhysicalSpinRetained (ell n) (U0 n) x+actualSpinFillerInjection u (actualCanonicalLatticeFiller (m+1) (A n) (ell n) (hℓ n) x)
  let DT n (i:I) (x:X) := actualPhysicalSpinRetainedJet (ell n) (U0 n) (w n Q0) i x+
    actualSpinFillerInjection u (actualCanonicalLatticeFillerJet (m+1) (A n) (ell n) (hℓ n) i x)
  have hAlt n σ : ∀ᵐ x ∂volume,∀ a : ActualSpinString (m+1) s,T n (actualPhysicalPermute σ x) (fun j=>a (σ j))=actualRealPermutationSign σ • T n x a := by
    have hU := actual_all_kept_simultaneous_exchange (actualRootSlackDelta (r n) (t n)) (r n).f (t n).f (F n).value σ (actualRealPermutationSign σ) (hLaw n σ)
    exact actual_canonical_sewn_full_exchange (ell n) (hℓ n) (A n) (U0 n) u σ hU
  exact ⟨T,DT,hEnd.1,hAlt,hEnd.2⟩

#print axioms actual_fermionic_diagonal_sewing_full_exchange
end LiebFiniteSpinSewing
