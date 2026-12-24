import LiebActualCanonicalSewingData

/-! Joint strong continuity of the *same canonical* new residual at
positive limiting radius: finite discarded-tail density and actual
removed configuration field plus the scalar b root. Any supported
root graph with the same nonnegative a.e. formula works. -/
set_option maxHeartbeats 2600000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))
local notation "V" => ActualSpinFibre N s K
local notation "Q" => (Fin N→Fin 2)
local notation "Q0" => (fun _ : Fin N=>(0:Fin 2))
local notation "Q'" => {β : Q // β≠Q0}

theorem actual_canonical_residual_any_choice_joint (Ω : Set E) (hΩ : IsOpen Ω)
    (ell : ℕ→ℝ) (ell0 a : ℝ) (ha : 0<a) (hLo : ∀ n,a≤ell n) (hLo0 : a≤ell0)
    (hL : Tendsto ell atTop (𝓝 ell0)) (δ : ℕ→ℝ) (δ0 : ℝ)
    (r t : ℕ→E→ℝ) (r0 t0 : E→ℝ) (v : ℕ→X→V) (v0 : X→V)
    (w : ℕ→Q→I→X→V) (w0 : Q→I→X→V)
    (hU : ∀ n β,ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain N Ω)
      (actualPhysicalHeadKeptComponent (δ n) (r n) (t n) (v n) β) (w n β))
    (hU0 : ∀ β,ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain N Ω)
      (actualPhysicalHeadKeptComponent δ0 r0 t0 v0 β) (w0 β))
    (hUv : ∀ β,Tendsto (fun n=>∫ x,‖actualPhysicalHeadKeptComponent (δ n) (r n) (t n) (v n) β x-
      actualPhysicalHeadKeptComponent δ0 r0 t0 v0 β x‖^2) atTop (𝓝 0))
    (hUj : ∀ β i,Tendsto (fun n=>∫ x,‖w n β i x-w0 β i x‖^2) atTop (𝓝 0))
    (b : ℕ→ActualPhysicalRootApprox d) (b0 : ActualPhysicalRootApprox d)
    (hb : ∀ n,ActualRootDirichletSupported Ω (b n)) (hb0 : ActualRootDirichletSupported Ω b0)
    (hbf : ∀ n,(b n).f=(fun x=>slackB (δ n) (r n x) (t n x)))
    (hb0f : b0.f=(fun x=>slackB δ0 (r0 x) (t0 x)))
    (hB : Tendsto (fun n=>∫ x,((b n).f x-b0.f x)^2) atTop (𝓝 0))
    (hBj : ∀ j,Tendsto (fun n=>∫ x,((b n).df j x-b0.df j x)^2) atTop (𝓝 0))
    (A : ℕ→ActualPhysicalRootApprox d) (A0 : ActualPhysicalRootApprox d)
    (hAf : ∀ n,(A n).f=ᵐ[volume] actualCanonicalResidualValue (δ n) (ell n) (r n) (t n) (v n))
    (hA0f : A0.f=ᵐ[volume] actualCanonicalResidualValue δ0 ell0 r0 t0 v0) :
    Tendsto (fun n=>∫ x,((A n).f x-A0.f x)^2) atTop (𝓝 0) ∧
    ∀ j,Tendsto (fun n=>∫ x,((A n).df j x-A0.df j x)^2) atTop (𝓝 0) := by
  let U n := actualPhysicalHeadKeptComponent (δ n) (r n) (t n) (v n)
  let U0 := actualPhysicalHeadKeptComponent δ0 r0 t0 v0
  have hDom := actual_physical_product_domain_open (N:=N) Ω hΩ
  choose F hFv hFj hF using fun n β=>(actual_Dirichlet_graph_smooth_equiv _ hDom _ _).mpr (hU n β)
  choose F0 hF0v hF0j hF0 using fun β=>(actual_Dirichlet_graph_smooth_equiv _ hDom _ _).mpr (hU0 β)
  have hFV β : Tendsto (fun n=>∫ x,‖(F n β).value x-(F0 β).value x‖^2) atTop (𝓝 0) := by
    simpa only [hFv,hF0v] using hUv β
  have hFJ β i : Tendsto (fun n=>∫ x,‖(F n β).jet i x-(F0 β).jet i x‖^2) atTop (𝓝 0) := by
    simpa only [hFj,hF0j] using hUj β i
  have hTube := actual_physical_spin_tube_joint_strong (fun n=>F n Q0) (F0 Q0) ell ell0 a ha hLo hLo0 hL (hFV Q0) (hFJ Q0)
  let B n := actualPhysicalSpinRemoved (ell n) (U n Q0)
  let B0 := actualPhysicalSpinRemoved ell0 (U0 Q0)
  let DB n := actualPhysicalSpinRemovedJet (ell n) (U n Q0) (w n Q0)
  let DB0 := actualPhysicalSpinRemovedJet ell0 (U0 Q0) (w0 Q0)
  have hBdom n := (actual_physical_spin_tube_graphs _ hDom (U n Q0) (w n Q0) (hU n Q0) (ell n) (ha.trans_le (hLo n))).1
  have hB0dom := (actual_physical_spin_tube_graphs _ hDom (U0 Q0) (w0 Q0) (hU0 Q0) ell0 (ha.trans_le hLo0)).1
  choose R hRv hRj hR using fun n=>(actual_Dirichlet_graph_smooth_equiv _ hDom _ _).mpr (hBdom n)
  obtain ⟨R0,hR0v,hR0j,hR0⟩ := (actual_Dirichlet_graph_smooth_equiv _ hDom _ _).mpr hB0dom
  let G n (k : Option Q') := k.elim (R n) (fun β=>F n β.val)
  let G0 (k : Option Q') := k.elim R0 (fun β=>F0 β.val)
  have hG n k : ActualConfigDirichletSupported (actualPhysicalProductDomain N Ω) (G n k) := by
    cases k <;> simp [G,hR,hF]
  have hG0 k : ActualConfigDirichletSupported (actualPhysicalProductDomain N Ω) (G0 k) := by
    cases k <;> simp [G0,hR0,hF0]
  have hGV n : (fun k=>(G n k).value)=actualDiscardedComponents (δ n) (ell n) (r n) (t n) (v n) := by
    funext k
    cases k with
    | none => exact hRv n
    | some β => exact hFv n β.val
  have hG0V : (fun k=>(G0 k).value)=actualDiscardedComponents δ0 ell0 r0 t0 v0 := by
    funext k
    cases k with
    | none => exact hR0v
    | some β => exact hF0v β.val
  have hGS k : Tendsto (fun n=>∫ x,‖(G n k).value x-(G0 k).value x‖^2) atTop (𝓝 0) := by
    cases k with
    | none => simpa only [G,G0,Option.elim,hRv,hR0v,hFv,hF0v] using hTube.1
    | some β => exact hFV β.val
  have hGD k j : Tendsto (fun n=>∫ x,‖(G n k).jet (0,j) x-(G0 k).jet (0,j) x‖^2) atTop (𝓝 0) := by
    cases k with
    | none => simpa only [G,G0,Option.elim,hRj,hR0j,hFv,hF0v,hFj,hF0j] using hTube.2.1 (0,j)
    | some β => exact hFJ β.val (0,j)
  exact actual_residual_pieces_any_choice_joint Ω b b0 hb hb0 hB hBj G G0 hG hG0 hGS hGD A A0
    (fun n=>by simpa only [hGV,hbf,actualCanonicalResidualValue] using hAf n)
    (by simpa only [hG0V,hb0f,actualCanonicalResidualValue] using hA0f)
#print axioms actual_canonical_residual_any_choice_joint
end LiebFiniteSpinSewing
