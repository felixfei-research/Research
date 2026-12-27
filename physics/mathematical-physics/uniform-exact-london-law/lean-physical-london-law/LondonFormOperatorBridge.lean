import Mathlib.Analysis.InnerProductSpace.LinearPMap

namespace LondonOperator
noncomputable section
open scoped LinearPMap InnerProductSpace
set_option linter.unusedSectionVars false
variable {𝕜 H V : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]

/-- The actual inverse operator on the range of an injective bounded map. -/
def rangeInverse (B : H →L[𝕜] H) (hB : Function.Injective B) : H →ₗ.[𝕜] H :=
  ⟨LinearMap.range B.toLinearMap,
    (LinearEquiv.ofInjective B.toLinearMap hB).symm.toLinearMap⟩

lemma rangeInverse_read (B : H →L[𝕜] H) (hB : Function.Injective B)
    (x : (rangeInverse B hB).domain) : B (rangeInverse B hB x) = (x : H) :=
  LinearEquiv.ofInjective_symm_apply B.toLinearMap x

lemma rangeInverse_graph (B : H →L[𝕜] H) (hB : Function.Injective B) (x y : H) :
    (x,y) ∈ (rangeInverse B hB).graph ↔ B y = x := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨u,hu,hv⟩
    change (u:H)=x at hu
    change rangeInverse B hB u=y at hv
    rw [←hv,rangeInverse_read,hu]
  · intro h
    let u : (rangeInverse B hB).domain := ⟨x, ⟨y,h⟩⟩
    refine ⟨u,rfl,hB ?_⟩
    rw [rangeInverse_read]
    exact h.symm

lemma rangeInverse_dense (B : H →L[𝕜] H) (hB : Function.Injective B)
    (hSym : ContinuousLinearMap.adjoint B = B) :
    Dense ((rangeInverse B hB).domain : Set H) := by
  change Dense (LinearMap.range B.toLinearMap : Set H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
  change (LinearMap.range B)ᗮ = ⊥
  rw [ContinuousLinearMap.orthogonal_range, hSym]
  exact LinearMap.ker_eq_bot.mpr hB

/-- Inverse of an injective bounded self-adjoint operator: its genuine
densely defined operator graph is self-adjoint (not merely symmetric). -/
theorem rangeInverse_selfadjoint (B : H →L[𝕜] H) (hB : Function.Injective B)
    (hSym : ContinuousLinearMap.adjoint B = B) : IsSelfAdjoint (rangeInverse B hB) := by
  let A := rangeInverse B hB
  have hDense : Dense (A.domain : Set H) := rangeInverse_dense B hB hSym
  have hSwap (x y : H) : ⟪B x,y⟫_𝕜 = ⟪x,B y⟫_𝕜 := by
    rw [← ContinuousLinearMap.adjoint_inner_right B x y, hSym]
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply LinearPMap.eq_of_eq_graph
  ext p
  rcases p with ⟨x,y⟩
  change (x,y) ∈ A†.graph ↔ (x,y) ∈ A.graph
  constructor
  · intro h
    obtain ⟨w,hw,hy⟩ := A†.mem_graph_iff.mp h
    have H (v : H) : ⟪B y,v⟫_𝕜 = ⟪x,v⟫_𝕜 := by
      have hmem : B v ∈ A.domain := ⟨v,rfl⟩
      let u : A.domain := ⟨B v,hmem⟩
      have hu : A u = v := hB (rangeInverse_read B hB u)
      have hv := LinearPMap.adjoint_isFormalAdjoint hDense w u
      change ⟪A† w,(u:H)⟫_𝕜 = ⟪(w:H),A u⟫_𝕜 at hv
      rw [hw,hy,hu] at hv
      rw [hSwap]
      exact hv
    have hEq : B y = x := by
      have hz : ⟪B y-x,B y-x⟫_𝕜 = 0 := by rw [inner_sub_left,H,_root_.sub_self]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)
    exact (rangeInverse_graph B hB x y).2 hEq
  · intro h
    have hh := (rangeInverse_graph B hB x y).1 h
    have H (u : A.domain) : ⟪y,(u:H)⟫_𝕜 = ⟪x,A u⟫_𝕜 := by
      rw [← rangeInverse_read B hB u,←hSwap,hh]
    have hx : x ∈ A†.domain := LinearPMap.mem_adjoint_domain_of_exists x ⟨y,H⟩
    let w : A†.domain := ⟨x,hx⟩
    exact A†.mem_graph_iff.mpr ⟨w,rfl,LinearPMap.adjoint_apply_eq hDense w H⟩

/-- The form-space Riesz inverse viewed on the physical Hilbert space. -/
def formResolvent (J : V →L[𝕜] H) : H →L[𝕜] H :=
  J.comp (ContinuousLinearMap.adjoint J)

lemma formResolvent_adjoint (J : V →L[𝕜] H) :
    ContinuousLinearMap.adjoint (formResolvent J) = formResolvent J := by
  simp [formResolvent,ContinuousLinearMap.adjoint_comp]

lemma formResolvent_injective (J : V →L[𝕜] H) (hJ : DenseRange J) :
    Function.Injective (formResolvent J) := by
  have hD : Dense (LinearMap.range J : Set H) := hJ
  have hk : LinearMap.ker (ContinuousLinearMap.adjoint J) = ⊥ := by
    rw [←ContinuousLinearMap.orthogonal_range,←Submodule.topologicalClosure_eq_top_iff,
      ← Submodule.dense_iff_topologicalClosure_eq_top]
    exact hD
  have hz (x : H) (hx : formResolvent J x = 0) : x = 0 := by
    have H : ⟪(ContinuousLinearMap.adjoint J) x,(ContinuousLinearMap.adjoint J) x⟫_𝕜 = 0 := by
      rw [ContinuousLinearMap.adjoint_inner_left,←show formResolvent J x=J (ContinuousLinearMap.adjoint J x) from rfl,hx,inner_zero_right]
    have h0 : x ∈ LinearMap.ker (ContinuousLinearMap.adjoint J) := inner_self_eq_zero.mp H
    rw [hk] at h0
    exact h0
  intro x y h
  apply sub_eq_zero.mp
  apply hz
  rw [map_sub,h,sub_self]

/-- The canonical self-adjoint unbounded operator associated to a densely
embedded complete positive form. -/
def formOperator (J : V →L[𝕜] H) (hJ : DenseRange J) : H →ₗ.[𝕜] H :=
  rangeInverse (formResolvent J) (formResolvent_injective J hJ)

theorem formOperator_selfadjoint (J : V →L[𝕜] H) (hJ : DenseRange J) :
    IsSelfAdjoint (formOperator J hJ) :=
  rangeInverse_selfadjoint _ _ (formResolvent_adjoint J)

/-- Exact representation theorem in graph form. The operator graph is
precisely the strong readout of the form equation. In particular the
form inverse is the bounded inverse of that self-adjoint operator. -/
theorem formOperator_graph_iff (J : V →L[𝕜] H) (hJ : DenseRange J) (x y : H) :
    (x,y) ∈ (formOperator J hJ).graph ↔
    ∃ u : V, J u = x ∧ ∀ v : V, ⟪u,v⟫_𝕜 = ⟪y,J v⟫_𝕜 := by
  rw [formOperator,rangeInverse_graph]
  constructor
  · intro h
    exact ⟨ContinuousLinearMap.adjoint J y,h,fun v=>ContinuousLinearMap.adjoint_inner_left J v y⟩
  · rintro ⟨u,hu,hU⟩
    have he (v:V) : ⟪ContinuousLinearMap.adjoint J y,v⟫_𝕜=⟪u,v⟫_𝕜 := by
      rw [ContinuousLinearMap.adjoint_inner_left,hU]
    have hEq : ContinuousLinearMap.adjoint J y = u := by
      have hz := he (ContinuousLinearMap.adjoint J y-u)
      have hz0 : ⟪ContinuousLinearMap.adjoint J y-u,ContinuousLinearMap.adjoint J y-u⟫_𝕜=0 := by
        rw [inner_sub_left,hz,_root_.sub_self]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hz0)
    change J (ContinuousLinearMap.adjoint J y)=x
    rw [hEq,hu]

#print axioms rangeInverse_selfadjoint
#print axioms formResolvent_injective
#print axioms formOperator_selfadjoint
#print axioms formOperator_graph_iff
end
end LondonOperator
