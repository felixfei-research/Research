import MakChoosePhysicalCut
open scoped InnerProductSpace
namespace MakWindow
open WiredTransfer
variable {U V E : Type*} [DecidableEq U] [DecidableEq V] [DecidableEq E]

theorem extend_incidence_is_lift (e : U↪V) (N : Network U E) (f : E) :
    extendL2 e (incidence N f) = incidence (liftNetwork e N) f := by
  classical
  have hh : (liftNetwork e N).head f=e (N.head f) := rfl
  have ht : (liftNetwork e N).tail f=e (N.tail f) := rfl
  have hc : (liftNetwork e N).conductance f=N.conductance f := rfl
  ext v
  by_cases hv : v∈Set.range e
  · obtain ⟨i,rfl⟩ := hv
    rw [extendL2_apply]
    simp only [incidence,hh,ht,hc,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,lp.coeFn_sub,
      Pi.sub_apply,vertexDelta,lp.single_apply,Pi.single_apply,e.injective.eq_iff]
  · rw [extendL2_zeroOutside _ _ hv]
    have hh' : v≠(liftNetwork e N).head f := fun h => hv ⟨N.head f,hh.symm.trans h.symm⟩
    have ht' : v≠(liftNetwork e N).tail f := fun h => hv ⟨N.tail f,ht.symm.trans h.symm⟩
    simp [incidence,vertexDelta,lp.single_apply,Pi.single_apply,hh',ht',Ne.symm hh',Ne.symm ht']

theorem lift_incidence_pair (e : U↪V) (N Q : Network U E) {ε : ℝ} (hε : 0<ε) (f j : E) :
    ⟪incidence (liftNetwork e N) f,vertexResolvent (liftNetwork e Q) ε (incidence (liftNetwork e N) j)⟫_ℝ =
      ⟪incidence N f,vertexResolvent Q ε (incidence N j)⟫_ℝ := by
  rw [←extend_incidence_is_lift,←extend_incidence_is_lift,
    vertex_resolvent_embed e Q hε,extend_inner]
  congr 1
  ext i
  exact extendL2_apply e _ i

theorem lift_regularized_entry (e : U↪V) (N : Network U E) {ε : ℝ} (hε : 0<ε) (f j : E) :
    regularizedKernel (liftNetwork e N) ε f j = regularizedKernel N ε f j := by
  rw [regularized_kernel_is_transfer_current _ hε,regularized_kernel_is_transfer_current _ hε]
  exact lift_incidence_pair e N N hε f j

end MakWindow
