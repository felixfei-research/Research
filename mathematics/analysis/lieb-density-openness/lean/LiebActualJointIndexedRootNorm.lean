import LiebActualJointSpinDensityRoot

/-! Index-independent finite root norm on actual physical graphs;
equal squared root values also force equal squared weak gradients,
which is needed when comparing previously constructed witnesses. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)

def actualIndexedRootNorm {ι : Type*} [Fintype ι] (F : ι→ActualPhysicalRootApprox d) (x:E) :=
  Real.sqrt (∑ k,(F k).f x^2)

theorem actual_indexed_root_norm_nonnegative_graph {ι : Type*} [Fintype ι] (Ω : Set E)
    (F : ι→ActualPhysicalRootApprox d) (hF : ∀ k,ActualRootDirichletSupported Ω (F k)) :
    ∃ A : ActualPhysicalRootApprox d,ActualRootDirichletSupported Ω A ∧
      A.f=ᵐ[volume] actualIndexedRootNorm F := by
  let e := (Fintype.equivFin ι).symm
  obtain ⟨A,hA,hf,_⟩ := actual_finite_root_norm_graph Ω (F ∘ e) (fun k=>hF (e k))
  refine ⟨A,hA,?_⟩
  filter_upwards [hf] with x hx
  rw [hx]
  simp only [actualFiniteRootNorm,actualIndexedRootNorm,Function.comp_apply]
  rw [e.sum_comp (fun k=>(F k).f x^2)]

theorem actual_indexed_root_norm_any_choice_joint {ι : Type*} [Fintype ι] (Ω : Set E)
    (F : ℕ→ι→ActualPhysicalRootApprox d) (F0 : ι→ActualPhysicalRootApprox d)
    (hFdom : ∀ n k,ActualRootDirichletSupported Ω (F n k)) (hF0dom : ∀ k,ActualRootDirichletSupported Ω (F0 k))
    (hF : ∀ k,Tendsto (fun n=>∫ x,((F n k).f x-(F0 k).f x)^2) atTop (𝓝 0))
    (hD : ∀ k j,Tendsto (fun n=>∫ x,((F n k).df j x-(F0 k).df j x)^2) atTop (𝓝 0))
    (A : ℕ→ActualPhysicalRootApprox d) (A0 : ActualPhysicalRootApprox d)
    (hAf : ∀ n,(A n).f=ᵐ[volume] actualIndexedRootNorm (F n))
    (hA0f : A0.f=ᵐ[volume] actualIndexedRootNorm F0) :
    Tendsto (fun n=>∫ x,((A n).f x-A0.f x)^2) atTop (𝓝 0) ∧
    ∀ j,Tendsto (fun n=>∫ x,((A n).df j x-A0.df j x)^2) atTop (𝓝 0) := by
  let e := (Fintype.equivFin ι).symm
  have he (G : ι→ActualPhysicalRootApprox d) : actualFiniteRootNorm (G ∘ e)=actualIndexedRootNorm G := by
    funext x
    simp only [actualFiniteRootNorm,actualIndexedRootNorm,Function.comp_apply]
    rw [e.sum_comp (fun k=>(G k).f x^2)]
  exact actual_finite_root_norm_any_choice_joint Ω (fun n=>F n ∘ e) (F0 ∘ e)
    (fun n k=>hFdom n (e k)) (fun k=>hF0dom (e k)) (fun k=>hF (e k)) (fun k j=>hD (e k) j)
    A A0 (fun n=>by rw [he]; exact hAf n) (by rw [he]; exact hA0f)

theorem actual_squared_root_jet_locality (r t : ActualPhysicalRootApprox d)
    (h : ∀ᵐ x ∂volume,r.f x^2=t.f x^2) (j:Fin (d+1)) :
    ∀ᵐ x ∂volume,(r.df j x)^2=(t.df j x)^2 := by
  let negT := actualScaledPhysicalRoot t (-1)
  have hv : negT.f=(fun x=> -t.f x) := by simp only [negT,(actual_scaled_root_formula _ _).1,neg_one_mul]
  have hj : negT.df=(fun j x=> -t.df j x) := by simp only [negT,(actual_scaled_root_formula _ _).2,neg_one_mul]
  filter_upwards [h,actual_root_equality_jet_locality r t j,actual_root_equality_jet_locality r negT j] with x hx hy hz
  have he : r.f x=t.f x ∨ r.f x= -t.f x := by
    have hq : (r.f x-t.f x)*(r.f x+t.f x)=0 := by nlinarith only [hx]
    rcases mul_eq_zero.mp hq with h|h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  rcases he with he|he
  · rw [hy he]
  · have he' : r.f x=negT.f x := by rw [hv]; exact he
    have hEq := hz he'
    rw [hj] at hEq
    change r.df j x= -t.df j x at hEq
    rw [hEq,neg_sq]

#print axioms actual_indexed_root_norm_nonnegative_graph
#print axioms actual_indexed_root_norm_any_choice_joint
#print axioms actual_squared_root_jet_locality
end LiebFiniteSpinSewing
