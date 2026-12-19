import ChargeJetEndpoint
open Set Filter Topology Metric Finset
open scoped ContDiff
namespace CriticalChargeJets
variable {X H : Type*} [AddCommGroup X] [Module ℂ X]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] [Nontrivial H]

theorem exact_threshold_state_jets (J A W : X→ₗ[ℂ] H) (u : ℕ→X) (e : ℕ→ℝ) (E : ℝ→ℝ)
    {a η M L₀ D₀ r : ℝ} (ha : 0<a) (hη : 0<η) (hM : 0≤M) (hL₀ : 0≤L₀)
    (hD₀ : 0≤D₀) (hr : 0<r)
    (hSmall : η*D₀*M≤1/2) (hProj : 2*a*L₀^2*D₀*M^2*η≤1/8)
    (hS : ∀ ε∈Ioo 0 r, ChargeSpectralFrame J A W (u 0) E ε a η M L₀ D₀)
    (hE : E 0=0) (hU : ‖J (u 0)‖≤1) (hA : A (u 0)=0)
    (hrec : ∀ j,A (u (j+1))+W (u j)=∑ k∈range (j+1),(e (k+1):ℂ) • J (u (j-k))) :
    ContDiffOn ℝ ∞ E (Ico 0 r) ∧ ∀ k, iteratedDerivWithin k E (Ico 0 r) 0 = endpointJet e k := by
  have hDiff (k : ℕ) (x : ℝ) (hx : x∈Ioo 0 r) : DifferentiableAt ℝ (iteratedDeriv k E) x := by
    let S := hS x hx
    have hn (z : ℂ) (hz : z∈closedBall (x:ℂ) (η*x)) : ‖S.moment 0 z-S.base‖<1 :=
      (S.close_to_real hz hx.1 ha.le hM hL₀ hD₀ hSmall).trans_lt (hProj.trans_lt (by norm_num))
    have hA : AnalyticAt ℂ S.value (x:ℂ) :=
      S.value_analytic hn _ (mem_closedBall_self (mul_nonneg hη.le hx.1.le))
    have hE := S.value_real_matches hx.1 hη hn
    have hrE : iteratedDeriv k (fun y : ℝ => (S.value (y:ℂ)).re) =ᶠ[𝓝 x]
        iteratedDeriv k E := by
      filter_upwards [eventually_eventually_nhds.2 hE] with y hy
      have hz : (fun z : ℝ => (S.value (z:ℂ)).re) =ᶠ[𝓝 y] E := hy
      exact hz.iteratedDeriv_eq k
    have hh : iteratedDeriv k (fun y : ℝ => (S.value (y:ℂ)).re) =ᶠ[𝓝 x]
        fun y : ℝ => (iteratedDeriv k S.value (y:ℂ)).re := by
      have ha : ∀ᶠ y : ℝ in 𝓝 x, AnalyticAt ℂ S.value (y:ℂ) :=
        Complex.continuous_ofReal.continuousAt.eventually hA.eventually_analyticAt
      exact ha.mono (fun _ hy => real_part_iterate hy k)
    have hd := ((analytic_iterate hA k).differentiableAt.hasDerivAt.comp_ofReal)
    have hrD := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd
    exact hrD.differentiableAt.congr_of_eventuallyEq (hh.symm.trans hrE).symm
  have hLim (k : ℕ) : Tendsto (iteratedDeriv k E) (𝓝[>] (0:ℝ)) (𝓝 (endpointJet e k)) :=
    right_jet_limit E e k
      (bound_branch_local_Cauchy J A W u e E ha hη hM hL₀ hD₀ hr hSmall hProj hS hU hA hrec k k le_rfl)
  exact smooth_with_right_jet hr hE hDiff hLim

noncomputable def cqThresholdPencil (J onebody repulsion : X→ₗ[ℂ] H) (g₀ : ℝ) :=
  onebody+(g₀:ℂ) • repulsion+(1/2:ℂ) • J

theorem cq_shift_is_physical (J onebody repulsion : X→ₗ[ℂ] H) (g₀ : ℝ)
    (ε : ℂ) (v : X) :
    cqThresholdPencil J onebody repulsion g₀ v + ε • (-repulsion) v =
      (onebody+((g₀:ℂ)-ε) • repulsion+(1/2:ℂ) • J) v := by
  simp [cqThresholdPencil,sub_smul,smul_neg]
  abel

/-- Endpoint derivative clause for the same physical pencil as the stated
two-electron threshold theorem. The bound-side branch is E(g_c−ε)+1/2. -/
theorem physical_coulomb_one_sided_jets (J onebody repulsion : X→ₗ[ℂ] H)
    (g₀ : ℝ) (energy : ℝ→ℝ) (u : ℕ→X) (e : ℕ→ℝ)
    {a η M L₀ D₀ r : ℝ} (ha : 0<a) (hη : 0<η) (hM : 0≤M) (hL₀ : 0≤L₀)
    (hD₀ : 0≤D₀) (hr : 0<r)
    (hSmall : η*D₀*M≤1/2) (hProj : 2*a*L₀^2*D₀*M^2*η≤1/8)
    (hS : ∀ ε∈Ioo 0 r, ChargeSpectralFrame J (cqThresholdPencil J onebody repulsion g₀)
      (-repulsion) (u 0) (fun ε=>energy (g₀-ε)+1/2) ε a η M L₀ D₀)
    (hE : energy g₀ = -(1/2:ℝ)) (hU : ‖J (u 0)‖≤1)
    (hA : cqThresholdPencil J onebody repulsion g₀ (u 0)=0)
    (hrec : ∀ j,cqThresholdPencil J onebody repulsion g₀ (u (j+1)) - repulsion (u j)=
       ∑ k∈range (j+1),(e (k+1):ℂ) • J (u (j-k))) :
    ContDiffOn ℝ ∞ (fun ε=>energy (g₀-ε)+1/2) (Ico 0 r) ∧
      ∀ k, iteratedDerivWithin k (fun ε=>energy (g₀-ε)+1/2) (Ico 0 r) 0 = endpointJet e k := by
  have h0 : energy (g₀-0)+1/2=0 := by rw [sub_zero,hE]; ring
  have hrec' (j : ℕ) : cqThresholdPencil J onebody repulsion g₀ (u (j+1)) + (-repulsion) (u j)=
       ∑ k∈range (j+1),(e (k+1):ℂ) • J (u (j-k)) := by
    simpa [sub_eq_add_neg] using hrec j
  exact exact_threshold_state_jets J (cqThresholdPencil J onebody repulsion g₀) (-repulsion)
    u e (fun ε=>energy (g₀-ε)+1/2) ha hη hM hL₀ hD₀ hr hSmall hProj hS h0 hU hA hrec'

end CriticalChargeJets
