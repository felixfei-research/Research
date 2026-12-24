import LiebActualSpinNormPermutation

/-! Actual original fermionic sewing endpoint with the old residual
constructed from the Lemma 4 slack graphs, rather than supplied.
The remaining hypotheses concern only realization and continuity of
the literal slack factors and b, plus the original state/target data. -/
set_option maxHeartbeats 1500000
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

theorem actual_fermionic_sewing_from_slack_graphs (Ω : Set Z) (hΩ : IsOpen Ω)
    (r a : ℕ→Z→ℝ) (v : ℕ→X→V) (w : ℕ→Q→I→X→V)
    (E : ℕ→ℝ) (hE : ∀ k,0<E k) (hEL : Tendsto E atTop (𝓝 0))
    (hr : ∀ k x,0≤r k x) (ha : ∀ k x,0≤a k x)
    (hrm : ∀ k,Measurable (r k)) (ham : ∀ k,Measurable (a k))
    (hrL : ∀ k,MemLp (r k) 2) (haL : ∀ k,MemLp (a k) 2) (hv : ∀ k,MemLp (v k) 2)
    (hDensity : ∀ k,∀ᵐ x ∂volume,(r k x)^2=actualSpinPhysicalDensity (v k) x)
    (sgn : Equiv.Perm J→ℝ) (hs : ∀ σ,|sgn σ|=1) (hsgn : sgn (Equiv.swap (0:J) 1)= -1)
    (hLaw : ∀ k (σ : Equiv.Perm J),∀ᵐ x ∂volume,∀ τ : ActualSpinString (m+1) s,
      v k (actualPhysicalPermute σ x) (fun j=>τ (σ j))=sgn σ • v k x τ)
    (hRmass : ∀ k,(∫ x,(r k x)^2)=((m+2:ℕ):ℝ))
    (hAmass : ∀ k,(∫ x,(a k x)^2)=((m+2:ℕ):ℝ))
    (hClose : ∀ k,Real.sqrt (∫ x,(a k x-r k x)^2)≤E k)
    (b : ℕ→ActualPhysicalRootApprox d) (hb : ∀ k,ActualRootDirichletSupported Ω (b k))
    (hbval : ∀ k,∀ᵐ x ∂volume,(b k).f x=slackB (min (1/2) (Real.sqrt (E k))) (r k x) (a k x))
    (hbgrad : Tendsto (fun k=>∑ j,∫ x,((b k).df j x)^2) atTop (𝓝 0))
    (hU : ∀ k (β : Q),ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain (m+1) Ω)
      (actualPhysicalHeadKeptComponent (min (1/2) (Real.sqrt (E k))) (r k) (a k) (v k) β) (w k β))
    (hUgrad : ∀ β : Q',∀ j,Tendsto (fun k=>∫ x,‖w k β.val (0,j) x‖^2) atTop (𝓝 0))
    (v0 : X→V) (w0 : I→X→V) (h0 : ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain (m+1) Ω) v0 w0)
    (hS : Tendsto (fun k=>∫ x,‖actualPhysicalHeadKeptComponent (min (1/2) (Real.sqrt (E k))) (r k) (a k) (v k) Q0 x-v0 x‖^2) atTop (𝓝 0))
    (hSd : ∀ i,Tendsto (fun k=>∫ x,‖w k Q0 i x-w0 i x‖^2) atTop (𝓝 0))
    (u : K) (hu : ‖u‖=1) :
    ∃ A : ℕ→ActualPhysicalRootApprox d,
      (∀ k,ActualRootDirichletSupported Ω (A k)) ∧
      let ell k := Real.sqrt (Real.sqrt (E k))
      let hℓ k := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hE k))
      let U0 k := actualPhysicalHeadKeptComponent (min (1/2) (Real.sqrt (E k))) (r k) (a k) (v k) Q0
      let G k := actualPhysicalSpinRetained (ell k) (U0 k)
      let DG k := actualPhysicalSpinRetainedJet (ell k) (U0 k) (w k Q0)
      let T k (x : X) := G k x+actualSpinFillerInjection u (actualCanonicalLatticeFiller (m+1) (A k) (ell k) (hℓ k) x)
      let DT k (i : I) (x : X) := DG k i x+actualSpinFillerInjection u (actualCanonicalLatticeFillerJet (m+1) (A k) (ell k) (hℓ k) i x)
      (∀ k,ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain (m+1) Ω) (T k) (DT k) ∧
        (∀ᵐ x ∂volume,actualSpinPhysicalDensity (T k) x=(a k x)^2) ∧ (∫ x,‖T k x‖^2)=1) ∧
      Tendsto (fun k=>∫ x,‖T k x-v0 x‖^2) atTop (𝓝 0) ∧
      ∀ i,Tendsto (fun k=>∫ x,‖DT k i x-w0 i x‖^2) atTop (𝓝 0) := by
  let ell k := Real.sqrt (Real.sqrt (E k))
  have hℓ k : 0<ell k := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hE k))
  have hEL' : Tendsto ell atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto _).comp ((Real.continuous_sqrt.tendsto _).comp hEL)
    simpa only [Function.comp_apply,Real.sqrt_zero,ell] using h
  have hSym k := actual_spin_norm_permutation_from_law (v k) sgn hs (hLaw k)
  obtain ⟨W,hW,hWf,hWm,hWG⟩ := actual_physical_constructed_old_residual_small Ω hΩ r a v w E hE hEL
    hr ha hrm ham hrL haL hv hDensity hSym hRmass hAmass hClose b hb hbval hbgrad hU hUgrad
  let U k := actualPhysicalHeadKeptComponent (min (1/2) (Real.sqrt (E k))) (r k) (a k) (v k) Q0
  have hOdd k : ∀ᵐ x : X ∂volume,∀ τ : ActualSpinString (m+1) s,
      U k (actualFirstParticleExchange x) (fun j=>τ (Equiv.swap (0:J) 1 j))= -U k x τ := by
    have h := actual_all_kept_simultaneous_exchange (min (1/2) (Real.sqrt (E k))) (r k) (a k) (v k)
      (Equiv.swap (0:J) 1) (sgn (Equiv.swap (0:J) 1)) (hLaw k _)
    rw [hsgn] at h
    filter_upwards [h] with x hx τ
    have he : actualPhysicalPermute (d:=d) (Equiv.swap (0:J) 1) x=actualFirstParticleExchange x := by
      ext i j; rfl
    simpa only [he,U,neg_one_smul] using hx τ
  exact actual_fermionic_sewn_strong_endpoint_physical Ω hΩ U (fun k=>w k Q0) v0 w0
    (fun k=>hU k Q0) h0 ell hℓ hEL' hS hSd hOdd a W hW (fun k=>(hWf k).mono fun x hx=>by simpa only [U,add_comm] using hx) hWm hWG u hu hAmass
#print axioms actual_fermionic_sewing_from_slack_graphs
end LiebFiniteSpinSewing
