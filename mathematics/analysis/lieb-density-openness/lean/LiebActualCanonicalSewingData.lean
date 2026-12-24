import LiebActualCanonicalResidualPieces

/-! A literal canonical nonnegative residual value of the original
sewing: scalar b, every nonzero head-kept tail component, and the
single configuration tube-removed field. Its exact density identity
depends only on the physical wave and input roots, not graph choices. -/
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "V" => ActualSpinFibre N s K
local notation "Q" => (Fin N→Fin 2)
local notation "Q0" => (fun _ : Fin N=>(0:Fin 2))
local notation "Q'" => {β : Q // β≠Q0}
local notation "I" => (Fin (N+1)×Fin (d+1))

def actualDiscardedComponents (δ ell : ℝ) (r t : E→ℝ) (v : X→V) (k : Option Q') : X→V :=
  k.elim (actualPhysicalSpinRemoved ell (actualPhysicalHeadKeptComponent δ r t v Q0))
    (fun β=>actualPhysicalHeadKeptComponent δ r t v β.val)

def actualCanonicalResidualValue (δ ell : ℝ) (r t : E→ℝ) (v : X→V) : E→ℝ :=
  actualResidualPiecesValue (fun x=>slackB δ (r x) (t x)) (actualDiscardedComponents δ ell r t v)

theorem actual_canonical_residual_density_identity (Ω : Set E) (hΩ : IsOpen Ω)
    (δ ell : ℝ) (hδ : 0≤δ) (hδ1 : δ≤1) (hℓ : 0<ell)
    (r t : E→ℝ) (v : X→V) (hr : ∀ x,0≤r x) (ht : ∀ x,0≤t x)
    (hDensity : ∀ᵐ x ∂volume,(r x)^2=actualSpinPhysicalDensity v x)
    (w : Q→I→X→V)
    (hU : ∀ β,ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain N Ω)
      (actualPhysicalHeadKeptComponent δ r t v β) (w β)) :
    ∀ᵐ x ∂volume, (actualCanonicalResidualValue δ ell r t v x)^2+
      actualSpinPhysicalDensity (actualPhysicalSpinRetained ell (actualPhysicalHeadKeptComponent δ r t v Q0)) x=(t x)^2 := by
  let U := actualPhysicalHeadKeptComponent δ r t v
  have hDom := actual_physical_product_domain_open (N:=N) Ω hΩ
  have hVM β := (actual_config_Dirichlet_graph_memLp _ _ _ ((actual_Dirichlet_graph_smooth_equiv _ hDom _ _).mpr (hU β))).1
  have hEq := actual_physical_initial_residual_identity δ r t v hδ hδ1 hr ht hDensity hVM
  have hPart := actual_physical_tube_density_partition _ hDom (U Q0) (w Q0) (hU Q0) ell hℓ
  filter_upwards [hEq,hPart] with x hx hy
  rw [actualCanonicalResidualValue,actual_residual_pieces_value_sq,Fintype.sum_option]
  have he : (∑ β ∈ Finset.univ.erase Q0,actualSpinPhysicalDensity (U β) x)=
      ∑ β : Q',actualSpinPhysicalDensity (U β.val) x := Finset.sum_subtype _ (fun β=>by simp) _
  change (t x)^2-actualSpinPhysicalDensity (U Q0) x=(slackB δ (r x) (t x))^2+
    ∑ β ∈ Finset.univ.erase Q0,actualSpinPhysicalDensity (U β) x at hx
  rw [he] at hx
  change (slackB δ (r x) (t x))^2+(actualSpinPhysicalDensity (actualPhysicalSpinRemoved ell (U Q0)) x+
    ∑ β : Q',actualSpinPhysicalDensity (U β.val) x)+actualSpinPhysicalDensity (actualPhysicalSpinRetained ell (U Q0)) x=(t x)^2
  linarith only [hx,hy]

theorem actual_canonical_residual_graph (Ω : Set E) (hΩ : IsOpen Ω)
    (δ ell : ℝ) (hδ : 0<δ) (hδ1 : δ≤1) (hℓ : 0<ell)
    (r t : ActualPhysicalRootApprox d) (hr : ∀ x,0≤r.f x) (ht : ∀ x,0≤t.f x)
    (hRoots : ActualRootDirichletSupported Ω r ∧ ActualRootDirichletSupported Ω t)
    (v : X→V) (w : Q→I→X→V)
    (hU : ∀ β,ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain N Ω)
      (actualPhysicalHeadKeptComponent δ r.f t.f v β) (w β)) :
    ∃ A : ActualPhysicalRootApprox d,ActualRootDirichletSupported Ω A ∧
      A.f=ᵐ[volume] actualCanonicalResidualValue δ ell r.f t.f v := by
  let U := actualPhysicalHeadKeptComponent δ r.f t.f v
  have hDom := actual_physical_product_domain_open (N:=N) Ω hΩ
  obtain ⟨b,hb,hbf,_⟩ := actual_slack_B_root_Dirichlet_graph Ω r t hRoots.1 hRoots.2 hr ht δ hδ hδ1
  have hB := (actual_physical_spin_tube_graphs _ hDom (U Q0) (w Q0) (hU Q0) ell hℓ).1
  have hFields (k : Option Q') : ∃ F : ActualPhysicalConfigApprox N d V,
      ActualConfigDirichletSupported (actualPhysicalProductDomain N Ω) F ∧ F.value=actualDiscardedComponents δ ell r.f t.f v k := by
    cases k with
    | none =>
      obtain ⟨F,hv,_,hF⟩ := (actual_Dirichlet_graph_smooth_equiv _ hDom _ _).mpr hB
      exact ⟨F,hF,hv⟩
    | some β =>
      obtain ⟨F,hv,_,hF⟩ := (actual_Dirichlet_graph_smooth_equiv _ hDom _ _).mpr (hU β.val)
      exact ⟨F,hF,hv⟩
  choose F hF hFv using hFields
  obtain ⟨A,hA,hAf⟩ := actual_residual_pieces_graph Ω b hb F hF
  have he : (fun k=>(F k).value)=actualDiscardedComponents δ ell r.f t.f v := funext hFv
  refine ⟨A,hA,?_⟩
  simpa only [hbf,he,actualCanonicalResidualValue] using hAf

#print axioms actual_canonical_residual_density_identity
#print axioms actual_canonical_residual_graph
end LiebFiniteSpinSewing
