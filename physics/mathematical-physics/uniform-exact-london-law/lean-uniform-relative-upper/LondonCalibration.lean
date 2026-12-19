import LondonCorrelatedTrial
namespace LondonUniform
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem hydrogen_pair_variational_calibration
    (A : Form H) (hSym : ∀ a b, A a b=A b a)
    (source : H →ₗ[ℝ] ℝ) (u : H) (hInv : ∀ z,A u z=source z)
    (Q : Set H) (hCore : ∀ ε>0,∃ ψ∈Q,A (u-ψ) (u-ψ)<ε)
    (ε : ℝ) (hε : 0<ε) :
    ∃ ψ∈Q,source u-ε ≤ 2*source ψ-A ψ ψ := by
  obtain ⟨ψ,hψ,hsmall⟩ := hCore ε hε
  refine ⟨ψ,hψ,?_⟩
  have ha : A (u-ψ) (u-ψ) = source u-2*source ψ+A ψ ψ := by
    simp only [map_sub, LinearMap.sub_apply, hSym ψ u, hInv]
    ring
  linarith only [ha,hsmall]

#print axioms hydrogen_pair_variational_calibration
end
end LondonUniform
