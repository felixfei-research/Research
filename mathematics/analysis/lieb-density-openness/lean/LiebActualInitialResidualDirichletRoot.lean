import LiebActualPhysicalSlackComponentDensity

/-! Construct the old residual root in Eq. (4), as the actual finite
Dirichlet Hilbert norm of b and all nonzero tail-bit density roots.
The exact squared identity now follows, not an input, once the
literal slack product graphs and b graph are established. -/
set_option maxHeartbeats 1500000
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

theorem actual_indexed_root_Dirichlet_norm {ι : Type*} [Fintype ι] (Ω : Set E)
    (F : ι→ActualPhysicalRootApprox d) (hF : ∀ k,ActualRootDirichletSupported Ω (F k)) :
    ∃ A : ActualPhysicalRootApprox d,ActualRootDirichletSupported Ω A ∧
      (∀ᵐ x ∂volume,(A.f x)^2=∑ k,(F k).f x^2) ∧
      (∫ x,(A.f x)^2)=∑ k,∫ x,((F k).f x)^2 ∧
      (∑ j,∫ x,(A.df j x)^2)≤∑ j,∑ k,∫ x,((F k).df j x)^2 := by
  let e := (Fintype.equivFin ι).symm
  obtain ⟨A,hA,hv,hm,hE⟩ := actual_finite_root_Dirichlet_norm Ω (F ∘ e) (fun k=>hF (e k))
  refine ⟨A,hA,?_,?_,?_⟩
  · filter_upwards [hv] with x hx
    change (A.f x)^2=∑ k,(F k).f x^2
    rw [hx]
    exact e.sum_comp (fun k=>(F k).f x^2)
  · rw [hm]
    exact e.sum_comp (fun k=>∫ x,((F k).f x)^2)
  · refine hE.trans_eq ?_
    apply Finset.sum_congr rfl
    intro j _
    exact e.sum_comp (fun k=>∫ x,((F k).df j x)^2)

theorem actual_physical_initial_residual_Dirichlet_root (Ω : Set E) (hΩ : IsOpen Ω)
    (δ : ℝ) (r a : E→ℝ) (v : X→V)
    (hδ : 0≤δ) (hδ1 : δ≤1) (hr : ∀ x,0≤r x) (ha : ∀ x,0≤a x)
    (hDensity : ∀ᵐ x ∂volume,(r x)^2=actualSpinPhysicalDensity v x)
    (b : ActualPhysicalRootApprox d) (hb : ActualRootDirichletSupported Ω b)
    (hbval : ∀ᵐ x ∂volume,b.f x=slackB δ (r x) (a x))
    (w : Q→I→X→V)
    (hU : ∀ β : Q,ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain N Ω)
      (actualPhysicalHeadKeptComponent δ r a v β) (w β)) :
    ∃ W : ActualPhysicalRootApprox d,ActualRootDirichletSupported Ω W ∧
      (∀ᵐ x ∂volume,(W.f x)^2+actualSpinPhysicalDensity (actualPhysicalHeadKeptComponent δ r a v Q0) x=(a x)^2) ∧
      (∫ x,(W.f x)^2)=(∫ x,(b.f x)^2)+((N+1:ℕ):ℝ)*
        ∑ β : Q',∫ x,‖actualPhysicalHeadKeptComponent δ r a v β.val x‖^2 ∧
      (∑ j,∫ x,(W.df j x)^2)≤
        (∑ j,∫ x,(b.df j x)^2)+((N+1:ℕ):ℝ)*
          ∑ β : Q',∑ j,∫ x,‖w β.val (0,j) x‖^2 := by
  classical
  let U := actualPhysicalHeadKeptComponent δ r a v
  have hDom := actual_physical_product_domain_open (N:=N) Ω hΩ
  have hVM (β : Q) : MemLp (U β) 2 := (actual_config_Dirichlet_graph_memLp _ _ _
    ((actual_Dirichlet_graph_smooth_equiv _ hDom _ _).mpr (hU β))).1
  have hEq := actual_physical_initial_residual_identity δ r a v hδ hδ1 hr ha hDensity hVM
  choose R hR hRf hRm hRE using fun β : Q' =>actual_physical_spin_density_Dirichlet_root Ω hΩ (U β.val) (w β.val) (hU β.val)
  let F : Option Q'→ActualPhysicalRootApprox d := fun k=>k.elim b R
  have hF (k : Option Q') : ActualRootDirichletSupported Ω (F k) := by
    cases k with
    | none => exact hb
    | some β => exact hR β
  obtain ⟨W,hW,hWf,hWm,hWE⟩ := actual_indexed_root_Dirichlet_norm Ω F hF
  have hRfAll : ∀ᵐ x ∂volume,∀ β : Q',(R β).f x^2=actualSpinPhysicalDensity (U β.val) x := by
    rw [ae_all_iff]
    exact hRf
  refine ⟨W,hW,?_,?_,?_⟩
  · filter_upwards [hWf,hRfAll,hbval,hEq] with x hx hRx hbX hEqX
    rw [Fintype.sum_option] at hx
    change (W.f x)^2=(b.f x)^2+∑ β : Q',(R β).f x^2 at hx
    simp_rw [hRx,hbX] at hx
    have hs : (∑ β ∈ Finset.univ.erase Q0,actualSpinPhysicalDensity (U β) x)=
        ∑ β : Q',actualSpinPhysicalDensity (U β.val) x :=
      Finset.sum_subtype _ (fun β=>by simp) _
    change (a x)^2-actualSpinPhysicalDensity (U Q0) x=(slackB δ (r x) (a x))^2+
      ∑ β ∈ Finset.univ.erase Q0,actualSpinPhysicalDensity (U β) x at hEqX
    rw [hs] at hEqX
    linarith only [hx,hEqX]
  · rw [hWm,Fintype.sum_option]
    change (∫ x,(b.f x)^2)+∑ β : Q',∫ x,((R β).f x)^2=_
    simp_rw [hRm,←Finset.mul_sum]
    rfl
  · simp_rw [Fintype.sum_option] at hWE
    change (∑ j,∫ x,(W.df j x)^2)≤∑ j,((∫ x,(b.df j x)^2)+∑ β : Q',∫ x,((R β).df j x)^2) at hWE
    rw [Finset.sum_add_distrib,Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)] at hWE
    refine hWE.trans ?_
    gcongr
    calc
      _≤∑ β : Q',((N+1:ℕ):ℝ)*(∑ j,∫ x,‖w β.val (0,j) x‖^2) :=
        Finset.sum_le_sum fun β _=>hRE β
      _=_ := by rw [Finset.mul_sum]
#print axioms actual_indexed_root_Dirichlet_norm
#print axioms actual_physical_initial_residual_Dirichlet_root
end LiebFiniteSpinSewing
