import LiebActualCanonicalFixedSewing

/-! Joint positive-slack sewing from actual inputs, using the same
canonical residual formula for all members and for the limit.
The chosen support witnesses for that root are arbitrary. -/
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "J" => Fin (N+1)
local notation "I" => (J×Fin (d+1))
local notation "V" => ActualSpinFibre N s K
local notation "B" => ActualSpinString N s
local notation "Q" => (Fin N→Fin 2)
local notation "Q0" => (fun _ : Fin N=>(0:Fin 2))

theorem actual_canonical_positive_joint_endpoint (Ω : Set E) (hΩ : IsOpen Ω)
    (F : ℕ→ActualPhysicalConfigApprox N d V) (F0 : ActualPhysicalConfigApprox N d V)
    (hFdom : ∀ n,ActualConfigDirichletSupported (actualPhysicalProductDomain N Ω) (F n))
    (hF0dom : ActualConfigDirichletSupported (actualPhysicalProductDomain N Ω) F0)
    (r t : ℕ→ActualPhysicalRootApprox d) (r0 t0 : ActualPhysicalRootApprox d)
    (hRoots : ∀ n,ActualRootDirichletSupported Ω (r n) ∧ ActualRootDirichletSupported Ω (t n))
    (hRoots0 : ActualRootDirichletSupported Ω r0 ∧ ActualRootDirichletSupported Ω t0)
    (δ : ℕ→ℝ) (δ0 ε : ℝ) (hε : 0<ε) (hδ : Tendsto δ atTop (𝓝 δ0))
    (hδbd : ∀ n,ε≤δ n ∧ δ n≤1) (hδ0bd : ε≤δ0 ∧ δ0≤1)
    (ell : ℕ→ℝ) (ell0 e : ℝ) (he : 0<e) (hLo : ∀ n,e≤ell n) (hLo0 : e≤ell0)
    (hL : Tendsto ell atTop (𝓝 ell0))
    (hr : ∀ n x,0≤(r n).f x) (ht : ∀ n x,0≤(t n).f x)
    (hr0 : ∀ x,0≤r0.f x) (ht0 : ∀ x,0≤t0.f x)
    (hMass : ∀ n,(∫ x,((t n).f x)^2)=((N+1:ℕ):ℝ)) (hMass0 : (∫ x,(t0.f x)^2)=((N+1:ℕ):ℝ))
    (hRf : Tendsto (fun n=>∫ x,((r n).f x-r0.f x)^2) atTop (𝓝 0))
    (hTf : Tendsto (fun n=>∫ x,((t n).f x-t0.f x)^2) atTop (𝓝 0))
    (hRj : ∀ j,Tendsto (fun n=>∫ x,((r n).df j x-r0.df j x)^2) atTop (𝓝 0))
    (hTj : ∀ j,Tendsto (fun n=>∫ x,((t n).df j x-t0.df j x)^2) atTop (𝓝 0))
    (hR : ∀ n,∀ᵐ x ∂volume,((r n).f x)^2=actualSpinPhysicalDensity (F n).value x)
    (hR0 : ∀ᵐ x ∂volume,(r0.f x)^2=actualSpinPhysicalDensity F0.value x)
    (hF : Tendsto (fun n=>∫ x,‖(F n).value x-F0.value x‖^2) atTop (𝓝 0))
    (hFj : ∀ i,Tendsto (fun n=>∫ x,‖(F n).jet i x-F0.jet i x‖^2) atTop (𝓝 0))
    (hLaw : ∀ n σ,∀ᵐ x ∂volume,∀ b : B,(F n).value (actualPhysicalPermute σ x) (fun j=>b (σ j))=actualRealPermutationSign σ • (F n).value x b)
    (hLaw0 : ∀ σ,∀ᵐ x ∂volume,∀ b : B,F0.value (actualPhysicalPermute σ x) (fun j=>b (σ j))=actualRealPermutationSign σ • F0.value x b)
    (A : ℕ→ActualPhysicalRootApprox d) (A0 : ActualPhysicalRootApprox d)
    (hAdom : ∀ n,ActualRootDirichletSupported Ω (A n)) (hA0dom : ActualRootDirichletSupported Ω A0)
    (hAf : ∀ n,(A n).f=ᵐ[volume] actualCanonicalResidualValue (δ n) (ell n) (r n).f (t n).f (F n).value)
    (hA0f : A0.f=ᵐ[volume] actualCanonicalResidualValue δ0 ell0 r0.f t0.f F0.value)
    (u : K) (hu : ‖u‖=1) :
    let U n := actualPhysicalHeadKeptComponent (δ n) (r n).f (t n).f (F n).value Q0
    let U0 := actualPhysicalHeadKeptComponent δ0 r0.f t0.f F0.value Q0
    let T n := actualCanonicalSewnWave (ell n) (he.trans_le (hLo n)) (U n) (A n) u
    let T0 := actualCanonicalSewnWave ell0 (he.trans_le hLo0) U0 A0 u
    ∃ DT : ℕ→I→X→V,∃ DT0 : I→X→V,
      (∀ n,ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain N Ω) (T n) (DT n) ∧
        (∀ᵐ x ∂volume,actualSpinPhysicalDensity (T n) x=((t n).f x)^2) ∧ (∫ x,‖T n x‖^2)=1 ∧
        (∀ σ,∀ᵐ x ∂volume,∀ b : B,T n (actualPhysicalPermute σ x) (fun j=>b (σ j))=actualRealPermutationSign σ • T n x b)) ∧
      (ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain N Ω) T0 DT0 ∧
        (∀ᵐ x ∂volume,actualSpinPhysicalDensity T0 x=(t0.f x)^2) ∧ (∫ x,‖T0 x‖^2)=1 ∧
        (∀ σ,∀ᵐ x ∂volume,∀ b : B,T0 (actualPhysicalPermute σ x) (fun j=>b (σ j))=actualRealPermutationSign σ • T0 x b)) ∧
      Tendsto (fun n=>∫ x,‖T n x-T0 x‖^2) atTop (𝓝 0) ∧
      ∀ i,Tendsto (fun n=>∫ x,‖DT n i x-DT0 i x‖^2) atTop (𝓝 0) := by
  obtain ⟨w,w0,hU,hU0,hUv,hUj⟩ := actual_head_kept_joint_graphs Ω hΩ F F0 hFdom hF0dom
    r t r0 t0 δ δ0 ε hε hδ hδbd hδ0bd hr ht hr0 ht0 hRf hTf hR hR0 hF hFj hRj hTj
    actualRealPermutationSign actual_real_sign_abs hLaw hLaw0
  obtain ⟨b,b0,hB,hB0,hBv,hBj⟩ := actual_slack_B_joint_Dirichlet_graph Ω r t r0 t0 hRoots hRoots0 hr ht hr0 ht0
    δ δ0 ε hε hδ hδbd hδ0bd hRf hTf hRj hTj
  obtain ⟨hAS,hASj⟩ := actual_canonical_residual_any_choice_joint Ω hΩ ell ell0 e he hLo hLo0 hL δ δ0
    (fun n=>(r n).f) (fun n=>(t n).f) r0.f t0.f (fun n=>(F n).value) F0.value w w0
    hU hU0 hUv hUj b b0 (fun n=>(hB n).1) hB0.1 (fun n=>(hB n).2.1) hB0.2.1 hBv hBj A A0 hAf hA0f
  have hDom := actual_physical_product_domain_open (N:=N) Ω hΩ
  choose G hGv hGj hG using fun n=>(actual_Dirichlet_graph_smooth_equiv _ hDom _ _).mpr (hU n Q0)
  obtain ⟨G0,hG0v,hG0j,hG0⟩ := (actual_Dirichlet_graph_smooth_equiv _ hDom _ _).mpr (hU0 Q0)
  have hGS : Tendsto (fun n=>∫ x,‖(G n).value x-G0.value x‖^2) atTop (𝓝 0) := by
    simpa only [hGv,hG0v] using hUv Q0
  have hGJ i : Tendsto (fun n=>∫ x,‖(G n).jet i x-G0.jet i x‖^2) atTop (𝓝 0) := by
    simpa only [hGj,hG0j] using hUj Q0 i
  have hS := actual_canonical_sewn_joint_positive_radius Ω hΩ G G0 hG hG0 hGS hGJ A A0 hAdom hA0dom hAS hASj ell ell0 e he hLo hLo0 hL u hu
  let U n := actualPhysicalHeadKeptComponent (δ n) (r n).f (t n).f (F n).value Q0
  let U0 := actualPhysicalHeadKeptComponent δ0 r0.f t0.f F0.value Q0
  let DT n := actualCanonicalSewnJet (ell n) (he.trans_le (hLo n)) (U n) (w n Q0) (A n) u
  let DT0 := actualCanonicalSewnJet ell0 (he.trans_le hLo0) U0 (w0 Q0) A0 u
  refine ⟨DT,DT0,?_,?_,?_,?_⟩
  · intro n
    exact actual_canonical_fixed_sewing Ω hΩ (δ n) (ell n) (hε.le.trans (hδbd n).1) (hδbd n).2 (he.trans_le (hLo n))
      (r n).f (t n).f (F n).value (hr n) (ht n) (hR n) (hLaw n) (w n) (hU n) (A n) (hAdom n) (hAf n) u hu (hMass n)
  · exact actual_canonical_fixed_sewing Ω hΩ δ0 ell0 (hε.le.trans hδ0bd.1) hδ0bd.2 (he.trans_le hLo0)
      r0.f t0.f F0.value hr0 ht0 hR0 hLaw0 w0 hU0 A0 hA0dom hA0f u hu hMass0
  · simpa only [hGv,hG0v] using hS.1
  · intro i
    simpa only [DT,DT0,U,U0,hGv,hG0v,hGj,hG0j] using hS.2 i
#print axioms actual_canonical_positive_joint_endpoint
end LiebFiniteSpinSewing
