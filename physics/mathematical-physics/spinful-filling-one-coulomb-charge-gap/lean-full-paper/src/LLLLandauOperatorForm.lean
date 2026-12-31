import LLLLandauResolvent
namespace LLLCharge
noncomputable section
open MeasureTheory Complex Set
open scoped InnerProductSpace Topology
set_option maxHeartbeats 800000

def landauOperatorFormRelation (L : ℝ) (x y : LandauL2 L) : Prop :=
  ∃ z : landauFormSpace L, landauInclusion L z=x ∧
    ∀ w : landauFormSpace L, landauFormEnergy w z=⟪landauInclusion L w,y⟫_ℂ

theorem landau_operator_matches_form (L : ℝ) (x y : LandauL2 L) :
    landauOperatorGraph L x y ↔ landauOperatorFormRelation L x y := by
  let J := landauInclusion L
  let B : LandauL2 L →L[ℂ] landauFormSpace L :=
    ContinuousLinearMap.adjoint (𝕜:=ℂ) (E:=landauFormSpace L) (F:=LandauL2 L) J
  have adj (w : landauFormSpace L) (v : LandauL2 L) :
      ⟪w,B v⟫_ℂ=⟪J w,v⟫_ℂ := by
    apply ContinuousLinearMap.adjoint_inner_right
  constructor
  · intro h
    let z := B (x+y)
    have hz : J z=x := h
    refine ⟨z,hz,?_⟩
    intro w
    have H := landau_form_inner w z
    change ⟪w,z⟫_ℂ=⟪J w,J z⟫_ℂ+landauFormEnergy w z at H
    have E := adj w (x+y)
    change ⟪w,z⟫_ℂ=⟪J w,x+y⟫_ℂ at E
    rw [inner_add_right] at E
    rw [hz,E] at H
    exact (add_left_cancel H).symm
  · rintro ⟨z,hz,h⟩
    have E : z=B (x+y) := by
      apply ext_inner_left ℂ
      intro w
      rw [adj,inner_add_right,landau_form_inner]
      change _ = _
      rw [hz,h]
    unfold landauOperatorGraph
    change J (B (x+y))=x
    rw [← E]
    exact hz

theorem landau_operator_form_lower {L : ℝ} (hL : 0≤L) {x y : LandauL2 L}
    (h : landauOperatorGraph L x y) :
    ‖x‖^2≤(⟪x,y⟫_ℂ).re := by
  obtain ⟨z,hz,hz'⟩ := (landau_operator_matches_form L x y).mp h
  have E := landau_form_ground_bound hL z
  rw [hz,hz' z,hz] at E
  exact E

theorem landau_eigen_one_is_ground {L : ℝ} (hL : 0≤L) {x : LandauL2 L}
    (h : landauOperatorGraph L x x) :
    ∃ z : landauGroundSubmodule L, landauGroundValue L z=x := by
  obtain ⟨z,hz,H⟩ := (landau_operator_matches_form L x x).mp h
  have E := landau_graph_form_all hL (landau_formClass_mem z)
  have Ez := H z
  rw [hz,inner_self_eq_norm_sq_to_K] at Ez
  have E' := congrArg Complex.re Ez
  rw [landau_form_energy_self] at E'
  simp [pow_two,Complex.mul_re] at E'
  change ‖landauGraphFirst (landauFormClass z)‖^2 =
      landauGraphEnergy (landauFormClass z) - ‖landauInclusion L z‖^2 at E
  rw [hz,E'] at E
  have h0 : landauGraphFirst (landauFormClass z)=0 := by
    rw [← norm_eq_zero]
    nlinarith
  exact ⟨⟨landauFormClass z,landau_ground_mem.mpr ⟨landau_formClass_mem z,h0⟩⟩,hz⟩

def landauFormJets (L : ℝ) : landauFormSpace L →ₗ[ℂ] LandauJetHilbert L where
  toFun v := WithLp.toLp 2 ((landauFormClass v).2.1,(landauFormClass v).2.2)
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

def landauFormFirstPair (L : ℝ) : landauFormSpace L →ₗ[ℂ] LandauJetHilbert L where
  toFun v := WithLp.toLp 2 (landauInclusion L v,landauGraphFirst (landauFormClass v))
  map_add' := by
    intro x y
    apply (WithLp.linearEquiv 2 ℂ _).injective
    change (_,_) = (_,_) 
    congr 1
    exact (landauFirstLinear L).map_add _ _
  map_smul' := by
    intro c x
    apply (WithLp.linearEquiv 2 ℂ _).injective
    change (_,_) = (_,_) 
    congr 1
    exact (landauFirstLinear L).map_smul c _

theorem landau_form_polarized {L : ℝ} (hL : 0≤L) (v w : landauFormSpace L) :
    landauFormEnergy v w =
      ⟪landauInclusion L v,landauInclusion L w⟫_ℂ+
      ⟪landauGraphFirst (landauFormClass v),landauGraphFirst (landauFormClass w)⟫_ℂ := by
  have H (z : landauFormSpace L) :
      ‖landauFormJets L z‖^2=‖landauFormFirstPair L z‖^2 := by
    have E := landau_graph_form_all hL (landau_formClass_mem z)
    change ‖landauGraphFirst (landauFormClass z)‖^2 =
      landauGraphEnergy (landauFormClass z)-‖landauInclusion L z‖^2 at E
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
    change ‖(landauFormClass z).2.1‖^2+‖(landauFormClass z).2.2‖^2 =
      ‖landauInclusion L z‖^2+‖landauGraphFirst (landauFormClass z)‖^2
    unfold landauGraphEnergy at E
    linarith
  have H' (z : landauFormSpace L) : ‖landauFormJets L z‖=‖landauFormFirstPair L z‖ := by
    nlinarith [H z,norm_nonneg (landauFormJets L z),norm_nonneg (landauFormFirstPair L z)]
  change ⟪landauFormJets L v,landauFormJets L w⟫_ℂ=⟪landauFormFirstPair L v,landauFormFirstPair L w⟫_ℂ
  rw [inner_eq_sum_norm_sq_div_four,inner_eq_sum_norm_sq_div_four]
  simp only [← map_add,← map_sub,← map_smul,H']

#print axioms landau_operator_matches_form
#print axioms landau_operator_form_lower
#print axioms landau_eigen_one_is_ground
#print axioms landau_form_polarized
end
end LLLCharge
