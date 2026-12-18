import ReuleauxVertex
namespace TruncatedCircumradius
open Set Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def VertexCone (a b c u : V) : Prop :=
  ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ u = α • (b-a)+β • (c-a)

theorem triangle_six_cones {a b c u : V} {α β : ℝ}
    (hu : u = α • (b-a)+β • (c-a)) :
    VertexCone a b c u ∨ VertexCone b a c u ∨ VertexCone c a b u ∨
      VertexCone a b c (-u) ∨ VertexCone b a c (-u) ∨ VertexCone c a b (-u) := by
  by_cases hα : 0 ≤ α
  · by_cases hβ : 0 ≤ β
    · exact Or.inl ⟨α,β,hα,hβ,hu⟩
    · by_cases H : α+β ≤ 0
      · refine Or.inr (Or.inr (Or.inl ⟨-(α+β),α,by linarith,hα,?_⟩))
        rw [hu]
        module
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨α+β,-β,by linarith,by linarith,?_⟩))))
        rw [hu]
        module
  · by_cases hβ : 0 ≤ β
    · by_cases H : α+β ≤ 0
      · refine Or.inr (Or.inl ⟨-(α+β),β,by linarith,hβ,?_⟩)
        rw [hu]
        module
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨α+β,-α,by linarith,by linarith,?_⟩))))
        rw [hu]
        module
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨-α,-β,by linarith,by linarith,?_⟩)))
      rw [hu]
      module

theorem width_at_vertex_cone {a b c u : V} {D : ℝ} (hD : 0 < D)
    (hab : ‖b-a‖=D) (hac : ‖c-a‖=D) (hbc : ‖b-c‖=D)
    (hu : ‖u‖=1) (h : VertexCone a b c u) :
    WidthWitness (threeDisks a b c D) D u := by
  obtain ⟨α,β,hα,hβ,he⟩ := h
  apply width_at_triangle_vertex hD hab hac hbc hu
    (mul_nonneg hα hD.le) (mul_nonneg hβ hD.le)
  rwa [smul_smul,smul_smul,mul_assoc,mul_assoc,mul_inv_cancel₀ hD.ne',mul_one,mul_one]

theorem reuleaux_width_of_edges_span {a b c : V} {D : ℝ} (hD : 0<D)
    (hab : ‖b-a‖=D) (hac : ‖c-a‖=D) (hbc : ‖b-c‖=D)
    (hspan : ∀ u : V, ∃ α β : ℝ, u=α • (b-a)+β • (c-a)) :
    ∀ u : V, ‖u‖=1 → WidthWitness (threeDisks a b c D) D u := by
  intro u hu
  have hab' : ‖a-b‖=D := by rw [norm_sub_rev,hab]
  have hac' : ‖a-c‖=D := by rw [norm_sub_rev,hac]
  have hbc' : ‖c-b‖=D := by rw [norm_sub_rev,hbc]
  have hu' : ‖-u‖=1 := by simpa using hu
  have hB : threeDisks b a c D=threeDisks a b c D := by
    unfold threeDisks
    ac_rfl
  have hC : threeDisks c a b D=threeDisks a b c D := by
    unfold threeDisks
    ac_rfl
  obtain ⟨α,β,huab⟩ := hspan u
  rcases triangle_six_cones huab with H|H|H|H|H|H
  · exact width_at_vertex_cone hD hab hac hbc hu H
  · rw [← hB]
    exact width_at_vertex_cone hD hab' hbc' hac' hu H
  · rw [← hC]
    exact width_at_vertex_cone hD hac' hbc hab' hu H
  · exact widthWitness_neg (width_at_vertex_cone hD hab hac hbc hu' H)
  · rw [← hB]
    exact widthWitness_neg (width_at_vertex_cone hD hab' hbc' hac' hu' H)
  · rw [← hC]
    exact widthWitness_neg (width_at_vertex_cone hD hac' hbc hab' hu' H)
end
end TruncatedCircumradius
