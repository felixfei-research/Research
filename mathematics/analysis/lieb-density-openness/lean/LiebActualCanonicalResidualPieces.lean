import LiebActualJointIndexedRootNorm

/-! The canonical nonnegative new density residual can be constructed
as the norm of the scalar b plus exactly the finitely many physical
density roots of the discarded wave components. Its a.e. value
does not depend on which concrete root approximations are used. -/
set_option maxHeartbeats 2200000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "V" => ActualSpinFibre N s K

def actualResidualPiecesValue {ι : Type*} [Fintype ι] (b : E→ℝ) (G : ι→X→V) (x:E) :=
  Real.sqrt ((b x)^2+∑ k,actualSpinPhysicalDensity (G k) x)

theorem actual_residual_pieces_value_sq {ι : Type*} [Fintype ι] (b : E→ℝ) (G : ι→X→V) (x:E) :
    (actualResidualPiecesValue b G x)^2=(b x)^2+∑ k,actualSpinPhysicalDensity (G k) x := by
  unfold actualResidualPiecesValue
  apply Real.sq_sqrt
  apply add_nonneg (sq_nonneg _)
  apply Finset.sum_nonneg
  intro k _
  unfold actualSpinPhysicalDensity
  exact mul_nonneg (by positivity) (integral_nonneg fun _=>sq_nonneg _)

theorem actual_residual_pieces_graph {ι : Type*} [Fintype ι] (Ω : Set E)
    (b : ActualPhysicalRootApprox d) (hb : ActualRootDirichletSupported Ω b)
    (G : ι→ActualPhysicalConfigApprox N d V)
    (hG : ∀ k,ActualConfigDirichletSupported (actualPhysicalProductDomain N Ω) (G k)) :
    ∃ A : ActualPhysicalRootApprox d,ActualRootDirichletSupported Ω A ∧
      A.f=ᵐ[volume] actualResidualPiecesValue b.f (fun k=>(G k).value) := by
  choose R hR hRf using fun k=>actual_spin_density_nonnegative_root_graph Ω (G k) (hG k)
  let F : Option ι→ActualPhysicalRootApprox d := fun k=>k.elim b R
  have hF (k : Option ι) : ActualRootDirichletSupported Ω (F k) := by cases k <;> simp [F,hb,hR]
  obtain ⟨A,hA,hAf⟩ := actual_indexed_root_norm_nonnegative_graph Ω F hF
  have hAll : ∀ᵐ x ∂volume,∀ k,(R k).f x=actualSpinDensityRootValue (G k).value x := ae_all_iff.mpr hRf
  refine ⟨A,hA,?_⟩
  filter_upwards [hAf,hAll] with x hx hX
  rw [hx,actualIndexedRootNorm,Fintype.sum_option]
  simp only [F,Option.elim,actualResidualPiecesValue]
  simp_rw [hX,actual_spin_density_root_value_square]

theorem actual_residual_pieces_any_choice_joint {ι : Type*} [Fintype ι] (Ω : Set E)
    (b : ℕ→ActualPhysicalRootApprox d) (b0 : ActualPhysicalRootApprox d)
    (hb : ∀ n,ActualRootDirichletSupported Ω (b n)) (hb0 : ActualRootDirichletSupported Ω b0)
    (hB : Tendsto (fun n=>∫ x,((b n).f x-b0.f x)^2) atTop (𝓝 0))
    (hBj : ∀ j,Tendsto (fun n=>∫ x,((b n).df j x-b0.df j x)^2) atTop (𝓝 0))
    (G : ℕ→ι→ActualPhysicalConfigApprox N d V) (G0 : ι→ActualPhysicalConfigApprox N d V)
    (hG : ∀ n k,ActualConfigDirichletSupported (actualPhysicalProductDomain N Ω) (G n k))
    (hG0 : ∀ k,ActualConfigDirichletSupported (actualPhysicalProductDomain N Ω) (G0 k))
    (hS : ∀ k,Tendsto (fun n=>∫ x,‖(G n k).value x-(G0 k).value x‖^2) atTop (𝓝 0))
    (hD : ∀ k j,Tendsto (fun n=>∫ x,‖(G n k).jet (0,j) x-(G0 k).jet (0,j) x‖^2) atTop (𝓝 0))
    (A : ℕ→ActualPhysicalRootApprox d) (A0 : ActualPhysicalRootApprox d)
    (hAf : ∀ n,(A n).f=ᵐ[volume] actualResidualPiecesValue (b n).f (fun k=>(G n k).value))
    (hA0f : A0.f=ᵐ[volume] actualResidualPiecesValue b0.f (fun k=>(G0 k).value)) :
    Tendsto (fun n=>∫ x,((A n).f x-A0.f x)^2) atTop (𝓝 0) ∧
    ∀ j,Tendsto (fun n=>∫ x,((A n).df j x-A0.df j x)^2) atTop (𝓝 0) := by
  choose R hR hRf using fun n k=>actual_spin_density_nonnegative_root_graph Ω (G n k) (hG n k)
  choose R0 hR0 hR0f using fun k=>actual_spin_density_nonnegative_root_graph Ω (G0 k) (hG0 k)
  have hRS k := actual_spin_density_root_any_choice_joint Ω (fun n=>G n k) (G0 k) (fun n=>hG n k) (hG0 k)
    (hS k) (hD k) (fun n=>R n k) (R0 k) (fun n=>hRf n k) (hR0f k)
  let F n (k : Option ι) := k.elim (b n) (R n)
  let F0 (k : Option ι) := k.elim b0 R0
  have hF n k : ActualRootDirichletSupported Ω (F n k) := by cases k <;> simp [F,hb,hR]
  have hF0 k : ActualRootDirichletSupported Ω (F0 k) := by cases k <;> simp [F0,hb0,hR0]
  have hFV k : Tendsto (fun n=>∫ x,((F n k).f x-(F0 k).f x)^2) atTop (𝓝 0) := by
    cases k with
    | none => exact hB
    | some i => exact (hRS i).1
  have hFJ k j : Tendsto (fun n=>∫ x,((F n k).df j x-(F0 k).df j x)^2) atTop (𝓝 0) := by
    cases k with
    | none => exact hBj j
    | some i => exact (hRS i).2 j
  have hEq n : (A n).f=ᵐ[volume] actualIndexedRootNorm (F n) := by
    have hAll : ∀ᵐ x ∂volume,∀ k,(R n k).f x=actualSpinDensityRootValue (G n k).value x := ae_all_iff.mpr (hRf n)
    filter_upwards [hAf n,hAll] with x hx hX
    rw [hx,actualIndexedRootNorm,Fintype.sum_option]
    simp only [F,Option.elim,actualResidualPiecesValue]
    simp_rw [hX,actual_spin_density_root_value_square]
  have hEq0 : A0.f=ᵐ[volume] actualIndexedRootNorm F0 := by
    have hAll : ∀ᵐ x ∂volume,∀ k,(R0 k).f x=actualSpinDensityRootValue (G0 k).value x := ae_all_iff.mpr hR0f
    filter_upwards [hA0f,hAll] with x hx hX
    rw [hx,actualIndexedRootNorm,Fintype.sum_option]
    simp only [F0,Option.elim,actualResidualPiecesValue]
    simp_rw [hX,actual_spin_density_root_value_square]
  exact actual_indexed_root_norm_any_choice_joint Ω F F0 hF hF0 hFV hFJ A A0 hEq hEq0

#print axioms actual_residual_pieces_value_sq
#print axioms actual_residual_pieces_graph
#print axioms actual_residual_pieces_any_choice_joint
end LiebFiniteSpinSewing
