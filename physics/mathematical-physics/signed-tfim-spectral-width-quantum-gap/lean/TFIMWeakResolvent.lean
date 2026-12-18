import Mathlib.Analysis.InnerProductSpace.ProdL2

namespace SignedTFIM
open Submodule
open scoped InnerProductSpace

variable {H K T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [AddCommGroup T] [Module ℝ T]

/-- The energy graph records a scaled function value and its gradient in separate L² components. -/
noncomputable def scaledEnergyGraph (u : T →ₗ[ℝ] H) (D : T →ₗ[ℝ] K)
    (s : ℝ) : T →ₗ[ℝ] WithLp 2 (H × K) where
  toFun x := WithLp.toLp 2 (s • u x, D x)
  map_add' x y := by
    apply WithLp.ofLp_injective
    simp [smul_add]
  map_smul' c x := by
    apply WithLp.ofLp_injective
    simp [smul_comm c s]

theorem weakResolvent_graph (u : T →ₗ[ℝ] H) (D : T →ₗ[ℝ] K)
    (s : ℝ) (f : H) :
    ∃! a : WithLp 2 (H × K), a ∈ (LinearMap.range (scaledEnergyGraph u D s)).topologicalClosure ∧
      ∀ b : WithLp 2 (H × K), b ∈ (LinearMap.range (scaledEnergyGraph u D s)).topologicalClosure →
      ⟪a.fst, b.fst⟫_ℝ + ⟪a.snd, b.snd⟫_ℝ = s⁻¹ * ⟪f, b.fst⟫_ℝ := by
  let M := (LinearMap.range (scaledEnergyGraph u D s)).topologicalClosure
  let y := WithLp.toLp 2 (s⁻¹ • f, (0 : K))
  let a := M.starProjection y
  have ha : a ∈ M := M.starProjection_apply_mem y
  have hf (b : WithLp 2 (H × K)) :
      ⟪y, b⟫_ℝ = s⁻¹ * ⟪f, b.fst⟫_ℝ := by
    simp [y, WithLp.prod_inner_apply, real_inner_smul_left]
  have horth (b : WithLp 2 (H × K)) (hb : b ∈ M) :
      ⟪a, b⟫_ℝ = ⟪y, b⟫_ℝ := by
    have h := M.starProjection_inner_eq_zero y b hb
    change ⟪y - a, b⟫_ℝ = 0 at h
    rw [inner_sub_left, sub_eq_zero] at h
    exact h.symm
  refine ⟨a, ⟨ha, ?_⟩, ?_⟩
  · intro b hb
    change ⟪a, b⟫_ℝ = _
    rw [horth b hb, hf]
  · rintro c ⟨hc, h⟩
    have he (b : WithLp 2 (H × K)) (hb : b ∈ M) : ⟪c - a, b⟫_ℝ = 0 := by
      rw [inner_sub_left, horth b hb, hf]
      have hcform := h b hb
      change ⟪c, b⟫_ℝ = _ at hcform
      rw [hcform, sub_self]
    have hz := he (c - a) (M.sub_mem hc ha)
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

theorem weakResolvent_scaledTests (u : T →ₗ[ℝ] H) (D : T →ₗ[ℝ] K)
    (s : ℝ) (hs : s ≠ 0) (f : H) :
    ∃ a : WithLp 2 (H × K), a ∈ (LinearMap.range (scaledEnergyGraph u D s)).topologicalClosure ∧
      ∀ x : T, s * ⟪a.fst, u x⟫_ℝ + ⟪a.snd, D x⟫_ℝ = ⟪f, u x⟫_ℝ := by
  obtain ⟨a, ⟨ha, h⟩, _⟩ := weakResolvent_graph u D s f
  refine ⟨a, ha, fun x => ?_⟩
  have hx := h (scaledEnergyGraph u D s x) ((LinearMap.range (scaledEnergyGraph u D s)).le_topologicalClosure ⟨x, rfl⟩)
  change ⟪a.fst, s • u x⟫_ℝ + ⟪a.snd, D x⟫_ℝ = s⁻¹ * ⟪f, s • u x⟫_ℝ at hx
  simpa [real_inner_smul_right, ← mul_assoc, hs] using hx

#print axioms weakResolvent_graph
#print axioms weakResolvent_scaledTests
end SignedTFIM
