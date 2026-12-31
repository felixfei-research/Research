import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology
namespace EndoConnected
set_option maxHeartbeats 1800000

def endoGenericResolvent {E F:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    (J:E→L[ℝ] F):F→L[ℝ] F:=J.comp (ContinuousLinearMap.adjoint J)

theorem endo_generic_resolvent_inner {E F:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    (J:E→L[ℝ] F) (x y:F):
    ⟪endoGenericResolvent J x,y⟫_ℝ=⟪x,endoGenericResolvent J y⟫_ℝ := by
  change ⟪J (ContinuousLinearMap.adjoint J x),y⟫_ℝ=⟪x,J (ContinuousLinearMap.adjoint J y)⟫_ℝ
  exact (ContinuousLinearMap.adjoint_inner_right J (ContinuousLinearMap.adjoint J x) y).symm.trans
    (ContinuousLinearMap.adjoint_inner_left J (ContinuousLinearMap.adjoint J y) x)

theorem endo_generic_adj_injective {E F:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    (J:E→L[ℝ] F) (hJ:DenseRange J):Function.Injective (ContinuousLinearMap.adjoint J) := by
  apply LinearMap.ker_eq_bot.mp
  have HK := ContinuousLinearMap.orthogonal_range (𝕜:=ℝ) (E:=E) (F:=F) J
  change (LinearMap.range J)ᗮ = LinearMap.ker (ContinuousLinearMap.adjoint J).toLinearMap at HK
  rw [←HK,←Submodule.orthogonal_closure]
  have H:(LinearMap.range J).topologicalClosure=⊤:=by
    apply SetLike.coe_injective
    change closure (range J)=univ
    exact hJ.closure_eq
  rw [H,Submodule.top_orthogonal_eq_bot]

section Generic
variable {E F:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    (J:E→L[ℝ] F)

theorem endo_generic_resolvent_injective (hJ:Function.Injective J) (hd:DenseRange J):
    Function.Injective (endoGenericResolvent J) :=
  hJ.comp (endo_generic_adj_injective J hd)

theorem endo_generic_resolvent_dense (hJ:Function.Injective J) (hd:DenseRange J):
    DenseRange (endoGenericResolvent J) := by
  let R:=endoGenericResolvent J
  let K:=(LinearMap.range R).topologicalClosure
  letI:CompleteSpace K:=(Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have HK:Kᗮ=⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    have H:∀ x∈K,⟪x,u⟫_ℝ=0:=(K.mem_orthogonal _).mp hu
    have hRu:R u=0 := by
      apply ext_inner_left ℝ
      intro x
      rw [inner_zero_right,←endo_generic_resolvent_inner]
      exact H _ (Submodule.le_topologicalClosure _ ⟨x,rfl⟩)
    exact (endo_generic_resolvent_injective J hJ hd) (hRu.trans (map_zero R).symm)
  have Htop:K=⊤:=Submodule.orthogonal_eq_bot_iff.mp HK
  rw [denseRange_iff_closure_range]
  change (K:Set F)=univ
  rw [Htop];rfl

def endoGenericOperatorGraph (x y:F):Prop := endoGenericResolvent J (x+y)=x

theorem endo_generic_operator_graph_unique (hJ:Function.Injective J) (hd:DenseRange J) {x y y':F}
    (h:endoGenericOperatorGraph J x y) (h':endoGenericOperatorGraph J x y'):y=y' :=
  add_left_cancel ((endo_generic_resolvent_injective J hJ hd) (h.trans h'.symm))

theorem endo_generic_operator_domain (x:F):
    (∃ y,endoGenericOperatorGraph J x y)↔x∈range (endoGenericResolvent J) := by
  constructor
  · rintro ⟨y,h⟩;exact ⟨x+y,h⟩
  · rintro ⟨t,rfl⟩
    refine ⟨t-endoGenericResolvent J t,?_⟩
    unfold endoGenericOperatorGraph
    rw [add_sub_cancel]

theorem endo_generic_operator_selfadjoint_graph (x y:F):
    endoGenericOperatorGraph J x y ↔
      ∀ w v:F,endoGenericOperatorGraph J w v→⟪w,y⟫_ℝ=⟪v,x⟫_ℝ := by
  constructor
  · intro h w v hv
    have E:=endo_generic_resolvent_inner J (w+v) (x+y)
    change endoGenericResolvent J (x+y)=x at h
    change endoGenericResolvent J (w+v)=w at hv
    rw [h,hv,inner_add_left,inner_add_right] at E
    exact add_left_cancel E
  · intro H
    unfold endoGenericOperatorGraph
    apply ext_inner_left ℝ
    intro t
    let R:=endoGenericResolvent J
    have hv:endoGenericOperatorGraph J (R t) (t-R t):=by unfold endoGenericOperatorGraph;change R (R t+(t-R t))=R t;rw [add_sub_cancel]
    have E:=H _ _ hv
    change ⟪R t,y⟫_ℝ=⟪t-R t,x⟫_ℝ at E
    rw [inner_sub_left] at E
    rw [←endo_generic_resolvent_inner,inner_add_right]
    linear_combination E

def endoGenericOperatorFormRelation (q:E→E→ℝ) (x y:F):Prop :=
  ∃ z:E,J z=x ∧ ∀ w:E,q w z=⟪J w,y⟫_ℝ

theorem endo_generic_operator_matches_form (q:E→E→ℝ)
    (hq:∀ w z:E,⟪w,z⟫_ℝ=⟪J w,J z⟫_ℝ+q w z) (x y:F):
    endoGenericOperatorGraph J x y ↔ endoGenericOperatorFormRelation J q x y := by
  let A:F→L[ℝ] E:=ContinuousLinearMap.adjoint J
  have hadj (w:E) (v:F):⟪w,A v⟫_ℝ=⟪J w,v⟫_ℝ:=ContinuousLinearMap.adjoint_inner_right J w v
  constructor
  · intro h
    let z:=A (x+y)
    have hz:J z=x:=h
    refine ⟨z,hz,?_⟩
    intro w
    have H:=hq w z
    have D:=hadj w (x+y)
    change ⟪w,z⟫_ℝ=⟪J w,x+y⟫_ℝ at D
    rw [inner_add_right] at D
    rw [hz,D] at H
    exact (add_left_cancel H).symm
  · rintro ⟨z,hz,h⟩
    have D:z=A (x+y) := by
      apply ext_inner_left ℝ
      intro w
      rw [hadj,inner_add_right,hq,hz,h]
    unfold endoGenericOperatorGraph
    change J (A (x+y))=x
    rw [←D]
    exact hz
end Generic

#print axioms endo_generic_resolvent_injective
#print axioms endo_generic_resolvent_dense
#print axioms endo_generic_operator_selfadjoint_graph
#print axioms endo_generic_operator_matches_form
end EndoConnected
