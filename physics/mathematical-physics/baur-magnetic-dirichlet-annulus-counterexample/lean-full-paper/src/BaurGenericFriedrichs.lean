import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology
namespace BaurAnnulus
set_option maxHeartbeats 1800000

def baurGenericResolvent {E F:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
    (J:E→L[ℂ] F):F→L[ℂ] F:=J.comp (ContinuousLinearMap.adjoint J)

theorem baur_generic_resolvent_inner {E F:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
    (J:E→L[ℂ] F) (x y:F):
    ⟪baurGenericResolvent J x,y⟫_ℂ=⟪x,baurGenericResolvent J y⟫_ℂ := by
  change ⟪J (ContinuousLinearMap.adjoint J x),y⟫_ℂ=⟪x,J (ContinuousLinearMap.adjoint J y)⟫_ℂ
  exact (ContinuousLinearMap.adjoint_inner_right J (ContinuousLinearMap.adjoint J x) y).symm.trans
    (ContinuousLinearMap.adjoint_inner_left J (ContinuousLinearMap.adjoint J y) x)

theorem baur_generic_adj_injective {E F:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
    (J:E→L[ℂ] F) (hJ:DenseRange J):Function.Injective (ContinuousLinearMap.adjoint J) := by
  apply LinearMap.ker_eq_bot.mp
  have HK := ContinuousLinearMap.orthogonal_range (𝕜:=ℂ) (E:=E) (F:=F) J
  change (LinearMap.range J)ᗮ = LinearMap.ker (ContinuousLinearMap.adjoint J).toLinearMap at HK
  rw [←HK,←Submodule.orthogonal_closure]
  have H:(LinearMap.range J).topologicalClosure=⊤:=by
    apply SetLike.coe_injective
    change closure (range J)=univ
    exact hJ.closure_eq
  rw [H,Submodule.top_orthogonal_eq_bot]

section Generic
variable {E F:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
    (J:E→L[ℂ] F)

theorem baur_generic_resolvent_injective (hJ:Function.Injective J) (hd:DenseRange J):
    Function.Injective (baurGenericResolvent J) :=
  hJ.comp (baur_generic_adj_injective J hd)

theorem baur_generic_resolvent_dense (hJ:Function.Injective J) (hd:DenseRange J):
    DenseRange (baurGenericResolvent J) := by
  let R:=baurGenericResolvent J
  let K:=(LinearMap.range R).topologicalClosure
  letI:CompleteSpace K:=(Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have HK:Kᗮ=⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    have H:∀ x∈K,⟪x,u⟫_ℂ=0:=(K.mem_orthogonal _).mp hu
    have hRu:R u=0 := by
      apply ext_inner_left ℂ
      intro x
      rw [inner_zero_right,←baur_generic_resolvent_inner]
      exact H _ (Submodule.le_topologicalClosure _ ⟨x,rfl⟩)
    exact (baur_generic_resolvent_injective J hJ hd) (hRu.trans (map_zero R).symm)
  have Htop:K=⊤:=Submodule.orthogonal_eq_bot_iff.mp HK
  rw [denseRange_iff_closure_range]
  change (K:Set F)=univ
  rw [Htop];rfl

def baurGenericOperatorGraph (x y:F):Prop := baurGenericResolvent J (x+y)=x

theorem baur_generic_operator_graph_unique (hJ:Function.Injective J) (hd:DenseRange J) {x y y':F}
    (h:baurGenericOperatorGraph J x y) (h':baurGenericOperatorGraph J x y'):y=y' :=
  add_left_cancel ((baur_generic_resolvent_injective J hJ hd) (h.trans h'.symm))

theorem baur_generic_operator_domain (x:F):
    (∃ y,baurGenericOperatorGraph J x y)↔x∈range (baurGenericResolvent J) := by
  constructor
  · rintro ⟨y,h⟩;exact ⟨x+y,h⟩
  · rintro ⟨t,rfl⟩
    refine ⟨t-baurGenericResolvent J t,?_⟩
    unfold baurGenericOperatorGraph
    rw [add_sub_cancel]

theorem baur_generic_operator_selfadjoint_graph (x y:F):
    baurGenericOperatorGraph J x y ↔
      ∀ w v:F,baurGenericOperatorGraph J w v→⟪w,y⟫_ℂ=⟪v,x⟫_ℂ := by
  constructor
  · intro h w v hv
    have E:=baur_generic_resolvent_inner J (w+v) (x+y)
    change baurGenericResolvent J (x+y)=x at h
    change baurGenericResolvent J (w+v)=w at hv
    rw [h,hv,inner_add_left,inner_add_right] at E
    exact add_left_cancel E
  · intro H
    unfold baurGenericOperatorGraph
    apply ext_inner_left ℂ
    intro t
    let R:=baurGenericResolvent J
    have hv:baurGenericOperatorGraph J (R t) (t-R t):=by unfold baurGenericOperatorGraph;change R (R t+(t-R t))=R t;rw [add_sub_cancel]
    have E:=H _ _ hv
    change ⟪R t,y⟫_ℂ=⟪t-R t,x⟫_ℂ at E
    rw [inner_sub_left] at E
    rw [←baur_generic_resolvent_inner,inner_add_right]
    linear_combination E

def baurGenericOperatorFormRelation (q:E→E→ℂ) (x y:F):Prop :=
  ∃ z:E,J z=x ∧ ∀ w:E,q w z=⟪J w,y⟫_ℂ

theorem baur_generic_operator_matches_form (q:E→E→ℂ)
    (hq:∀ w z:E,⟪w,z⟫_ℂ=⟪J w,J z⟫_ℂ+q w z) (x y:F):
    baurGenericOperatorGraph J x y ↔ baurGenericOperatorFormRelation J q x y := by
  let A:F→L[ℂ] E:=ContinuousLinearMap.adjoint J
  have hadj (w:E) (v:F):⟪w,A v⟫_ℂ=⟪J w,v⟫_ℂ:=ContinuousLinearMap.adjoint_inner_right J w v
  constructor
  · intro h
    let z:=A (x+y)
    have hz:J z=x:=h
    refine ⟨z,hz,?_⟩
    intro w
    have H:=hq w z
    have D:=hadj w (x+y)
    change ⟪w,z⟫_ℂ=⟪J w,x+y⟫_ℂ at D
    rw [inner_add_right] at D
    rw [hz,D] at H
    exact (add_left_cancel H).symm
  · rintro ⟨z,hz,h⟩
    have D:z=A (x+y) := by
      apply ext_inner_left ℂ
      intro w
      rw [hadj,inner_add_right,hq,hz,h]
    unfold baurGenericOperatorGraph
    change J (A (x+y))=x
    rw [←D]
    exact hz
end Generic

#print axioms baur_generic_resolvent_injective
#print axioms baur_generic_resolvent_dense
#print axioms baur_generic_operator_selfadjoint_graph
#print axioms baur_generic_operator_matches_form
end BaurAnnulus
