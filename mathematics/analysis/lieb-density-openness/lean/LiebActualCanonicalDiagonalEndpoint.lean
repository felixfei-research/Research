import LiebActualCanonicalDiagonalAnyRoot

/-! For every eligible off-diagonal sequence approaching the diagonal,
the same explicit canonical residual gives an actual normalized
fermionic sewn graph, with the entire strong diagonal limit.
No choice of root approximation witness is essential. -/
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

theorem actual_canonical_diagonal_endpoint (Ω : Set Z) (hΩ : IsOpen Ω)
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
    (A : ℕ→ActualPhysicalRootApprox d) (hA : ∀ n,ActualRootDirichletSupported Ω (A n))
    (hAf : ∀ n,(A n).f=ᵐ[volume] actualCanonicalResidualValue (actualRootSlackDelta (r n) (t n)) (actualRootSlackRadius (r n) (t n))
      (r n).f (t n).f (F n).value)
    (u : K) (hu : ‖u‖=1) :
    let ell n := actualRootSlackRadius (r n) (t n)
    let hℓ n : 0<ell n := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (lt_of_le_of_ne (actual_root_slack_E_bounds (r n) (t n)).2.2.1
      (Ne.symm (fun h=>hOff n (actual_root_slack_E_zero_implies_eq _ _ h)))))
    let U n := actualPhysicalHeadKeptComponent (actualRootSlackDelta (r n) (t n)) (r n).f (t n).f (F n).value Q0
    let T n := actualCanonicalSewnWave (ell n) (hℓ n) (U n) (A n) u
    ∃ DT : ℕ→I→X→V,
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
  let En n := actualRootSlackE (r n) (t n)
  let ell n := actualRootSlackRadius (r n) (t n)
  let hℓ n : 0<ell n := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hE.1 n))
  let δ n := actualRootSlackDelta (r n) (t n)
  let U n := actualPhysicalHeadKeptComponent (δ n) (r n).f (t n).f (F n).value Q0
  have hSym n := actual_spin_norm_permutation_from_law (F n).value sgn hs (hLaw n)
  obtain ⟨W0,hW0,hOld,hWm,hWj⟩ := actual_physical_constructed_old_residual_small Ω hΩ
    (fun n=>(r n).f) (fun n=>(t n).f) (fun n=>(F n).value) w En hE.1 hE.2
    hr ht (fun n=>(r n).fMeasure) (fun n=>(t n).fMeasure) (fun n=>(r n).fMem) (fun n=>(t n).fMem) (fun n=>(F n).valueMem)
    hR hSym hRmass hTmass (fun n=>(actual_root_slack_E_bounds (r n) (t n)).2.2.2.1)
    b (fun n=>(hB n).1) (fun n=>Eventually.of_forall fun x=>congrFun (hB n).2.1 x) hBgrad hU hUgrad
  have hL := (actual_slack_scale_rates En hE.1 hE.2).2.2.1
  have hDom := actual_physical_product_domain_open (N:=m+1) Ω hΩ
  have hδ n : 0≤δ n ∧ δ n≤1 := ⟨((actual_slack_scale_rates En hE.1 hE.2).1 n).1.le,
    ((actual_slack_scale_rates En hE.1 hE.2).1 n).2.1.trans (by norm_num)⟩
  have hOdd n : ∀ᵐ x : X ∂volume,∀ τ : ActualSpinString (m+1) s,
      U n (actualFirstParticleExchange x) (fun j=>τ (Equiv.swap (0:J) 1 j))= -U n x τ := by
    have h := actual_all_kept_simultaneous_exchange (δ n) (r n).f (t n).f (F n).value
      (Equiv.swap (0:J) 1) (sgn (Equiv.swap (0:J) 1)) (hLaw n _)
    rw [hsgn] at h
    filter_upwards [h] with x hx τ
    have he : actualPhysicalPermute (d:=d) (Equiv.swap (0:J) 1) x=actualFirstParticleExchange x := by
      ext i j; rfl
    simpa only [he,U,neg_one_smul] using hx τ
  have hStrong : Tendsto (fun n=>∫ x,‖U n x-F0.value x‖^2) atTop (𝓝 0) := by
    simpa only [if_true,one_smul,U,δ,actualRootSlackDelta] using hS
  have hStrongJ i : Tendsto (fun n=>∫ x,‖w n Q0 i x-F0.jet i x‖^2) atTop (𝓝 0) := by simpa only [if_true,one_smul] using hSd i
  have hScale := actual_projected_fermionic_scaled_tube_vanishes (actualPhysicalProductDomain (m+1) Ω) hDom U (fun n=>w n Q0) F0.jet F0.value
    (fun n=>hU n Q0) h0 hOdd ell hℓ hL hStrongJ
  have hAeq n : ∀ᵐ x ∂volume,((A n).f x)^2=((W0 n).f x)^2+actualSpinPhysicalDensity (actualPhysicalSpinRemoved (ell n) (U n)) x := by
    have hC := actual_canonical_residual_density_identity Ω hΩ (δ n) (ell n) (hδ n).1 (hδ n).2 (hℓ n)
      (r n).f (t n).f (F n).value (hr n) (ht n) (hR n) (w n) (hU n)
    have hP := actual_physical_tube_density_partition _ hDom (U n) (w n Q0) (hU n Q0) (ell n) (hℓ n)
    filter_upwards [hAf n,hOld n,hC,hP] with x hx ho hc hp
    rw [hx]
    change (actualCanonicalResidualValue (δ n) (ell n) (r n).f (t n).f (F n).value x)^2=
      ((W0 n).f x)^2+actualSpinPhysicalDensity (actualPhysicalSpinRemoved (ell n) (U n)) x
    change ((W0 n).f x)^2+actualSpinPhysicalDensity (U n) x=((t n).f x)^2 at ho
    linarith only [ho,hc,hp]
  have hD := actual_canonical_sewn_diagonal_any_residual (Nat.zero_lt_succ m) Ω hΩ U (fun n=>w n Q0)
    F0.value F0.jet (fun n=>hU n Q0) h0 ell hℓ hL hStrong hStrongJ hScale W0 hW0 hWm hWj A hA hAeq u hu
  let DT n := actualCanonicalSewnJet (ell n) (hℓ n) (U n) (w n Q0) (A n) u
  refine ⟨DT,?_,?_,hD.1,hD.2⟩
  · intro n
    have h := actual_canonical_fixed_sewing Ω hΩ (δ n) (ell n) (hδ n).1 (hδ n).2 (hℓ n) (r n).f (t n).f (F n).value
      (hr n) (ht n) (hR n) (hLaw n) (w n) (hU n) (A n) (hA n) (hAf n) u hu (hTmass n)
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · intro n
    exact (actual_canonical_fixed_sewing Ω hΩ (δ n) (ell n) (hδ n).1 (hδ n).2 (hℓ n) (r n).f (t n).f (F n).value
      (hr n) (ht n) (hR n) (hLaw n) (w n) (hU n) (A n) (hA n) (hAf n) u hu (hTmass n)).2.2.2

#print axioms actual_canonical_diagonal_endpoint
end LiebFiniteSpinSewing
