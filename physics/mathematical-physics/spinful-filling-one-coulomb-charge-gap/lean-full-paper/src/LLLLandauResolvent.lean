import LLLLandauHilbertForm
namespace LLLCharge
noncomputable section
open MeasureTheory Complex Set Filter
open scoped InnerProductSpace Topology
set_option maxHeartbeats 800000

def landauGenericResolvent {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
    (J : E →L[ℂ] F) : F →L[ℂ] F := J.comp (ContinuousLinearMap.adjoint J)

theorem landau_generic_resolvent_selfadjoint {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
    (J : E →L[ℂ] F) : ContinuousLinearMap.adjoint (landauGenericResolvent J)=landauGenericResolvent J := by
  unfold landauGenericResolvent
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint]

def landauResolvent (L : ℝ) : LandauL2 L →L[ℂ] LandauL2 L :=
  (landauInclusion L).comp (ContinuousLinearMap.adjoint (𝕜:=ℂ) (E:=landauFormSpace L) (F:=LandauL2 L) (landauInclusion L))

theorem landau_adjInclusion_injective {L : ℝ} {M : ℕ} (hL : 0<L)
    (harea : L^2=2*Real.pi*(M:ℝ)) :
    Function.Injective (ContinuousLinearMap.adjoint (𝕜:=ℂ) (E:=landauFormSpace L) (F:=LandauL2 L) (landauInclusion L) : LandauL2 L →L[ℂ] landauFormSpace L) := by
  apply LinearMap.ker_eq_bot.mp
  have HK := ContinuousLinearMap.orthogonal_range (𝕜:=ℂ) (E:=landauFormSpace L) (F:=LandauL2 L) (landauInclusion L)
  change (LinearMap.range (landauInclusion L))ᗮ = LinearMap.ker ((ContinuousLinearMap.adjoint (𝕜:=ℂ) (E:=landauFormSpace L) (F:=LandauL2 L) (landauInclusion L) : LandauL2 L →L[ℂ] landauFormSpace L).toLinearMap) at HK
  rw [← HK,← Submodule.orthogonal_closure]
  have H : (LinearMap.range (landauInclusion L)).topologicalClosure=⊤ := by
    apply SetLike.coe_injective
    change closure (range (landauInclusion L))=univ
    exact (landau_inclusion_dense hL harea).closure_eq
  rw [H,Submodule.top_orthogonal_eq_bot]

theorem landau_resolvent_injective {L : ℝ} {M : ℕ} (hL : 0<L)
    (harea : L^2=2*Real.pi*(M:ℝ)) : Function.Injective (landauResolvent L) :=
  (landau_inclusion_injective hL).comp (landau_adjInclusion_injective hL harea)

theorem landau_generic_resolvent_inner {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
    (J : E →L[ℂ] F) (x y : F) :
    ⟪landauGenericResolvent J x,y⟫_ℂ=⟪x,landauGenericResolvent J y⟫_ℂ := by
  change ⟪J (ContinuousLinearMap.adjoint J x),y⟫_ℂ=⟪x,J (ContinuousLinearMap.adjoint J y)⟫_ℂ
  exact (ContinuousLinearMap.adjoint_inner_right J (ContinuousLinearMap.adjoint J x) y).symm.trans (ContinuousLinearMap.adjoint_inner_left J (ContinuousLinearMap.adjoint J y) x)

theorem landau_resolvent_inner (L : ℝ) (x y : LandauL2 L) :
    ⟪landauResolvent L x,y⟫_ℂ=⟪x,landauResolvent L y⟫_ℂ := by
  let J := landauInclusion L
  let B : LandauL2 L →L[ℂ] landauFormSpace L :=
    ContinuousLinearMap.adjoint (𝕜:=ℂ) (E:=landauFormSpace L) (F:=LandauL2 L) J
  have Hr (u : landauFormSpace L) (v : LandauL2 L) : ⟪u,B v⟫_ℂ=⟪J u,v⟫_ℂ := by
    apply ContinuousLinearMap.adjoint_inner_right
  have Hl (u : landauFormSpace L) (v : LandauL2 L) : ⟪B v,u⟫_ℂ=⟪v,J u⟫_ℂ := by
    apply ContinuousLinearMap.adjoint_inner_left
  change ⟪J (B x),y⟫_ℂ=⟪x,J (B y)⟫_ℂ
  exact (Hr (B x) y).symm.trans (Hl (B y) x)

theorem landau_resolvent_dense {L : ℝ} {M : ℕ} (hL : 0<L)
    (harea : L^2=2*Real.pi*(M:ℝ)) : DenseRange (landauResolvent L) := by
  let K := (LinearMap.range (landauResolvent L)).topologicalClosure
  letI : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have HK : Kᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    have H := (K.mem_orthogonal _).mp hu
    have Rzero : landauResolvent L u = 0 := by
      apply ext_inner_left ℂ
      intro x
      rw [inner_zero_right,← landau_resolvent_inner]
      exact H _ (Submodule.le_topologicalClosure _ ⟨x,rfl⟩)
    exact (landau_resolvent_injective hL harea) (Rzero.trans (map_zero _).symm)
  have Htop : K=⊤ := Submodule.orthogonal_eq_bot_iff.mp HK
  rw [denseRange_iff_closure_range]
  change (K : Set (LandauL2 L))=univ
  rw [Htop]
  rfl

/-- Actual graph of the operator represented by the closed magnetic form.
The resolvent is built from the literal complete form domain. -/
def landauOperatorGraph (L : ℝ) (x y : LandauL2 L) : Prop :=
  landauResolvent L (x+y)=x

theorem landau_operator_graph_unique {L : ℝ} {M : ℕ} (hL : 0<L)
    (harea : L^2=2*Real.pi*(M:ℝ)) {x y y' : LandauL2 L}
    (h : landauOperatorGraph L x y) (h' : landauOperatorGraph L x y') : y=y' :=
  add_left_cancel ((landau_resolvent_injective hL harea) (h.trans h'.symm))

theorem landau_operator_domain {L : ℝ} (x : LandauL2 L) :
    (∃ y,landauOperatorGraph L x y) ↔ x∈range (landauResolvent L) := by
  constructor
  · rintro ⟨y,h⟩
    exact ⟨x+y,h⟩
  · rintro ⟨t,rfl⟩
    refine ⟨t-landauResolvent L t,?_⟩
    unfold landauOperatorGraph
    rw [add_sub_cancel]

theorem landau_operator_selfadjoint_graph (L : ℝ) (x y : LandauL2 L) :
    landauOperatorGraph L x y ↔
      ∀ w v : LandauL2 L, landauOperatorGraph L w v → ⟪w,y⟫_ℂ=⟪v,x⟫_ℂ := by
  constructor
  · intro h w v hv
    have E := landau_resolvent_inner L (w+v) (x+y)
    change landauResolvent L (x+y)=x at h
    change landauResolvent L (w+v)=w at hv
    rw [h,hv,inner_add_left,inner_add_right] at E
    exact add_left_cancel E
  · intro H
    unfold landauOperatorGraph
    apply ext_inner_left ℂ
    intro t
    let R := landauResolvent L
    have hv : landauOperatorGraph L (R t) (t-R t) := by
      unfold landauOperatorGraph
      change R (R t + (t-R t))=R t
      rw [add_sub_cancel]
    have E := H _ _ hv
    change ⟪R t,y⟫_ℂ=⟪t-R t,x⟫_ℂ at E
    rw [inner_sub_left] at E
    rw [← landau_resolvent_inner L,inner_add_right]
    linear_combination E

#print axioms landau_resolvent_inner
#print axioms landau_resolvent_injective
#print axioms landau_resolvent_dense
#print axioms landau_operator_selfadjoint_graph
end
end LLLCharge
