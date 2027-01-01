import RobinGenericTrialTransport
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal InnerProductSpace Topology
namespace RobinFull
open EndoConnected
variable {H H' F F' : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup H'] [NormedSpace ℝ H']
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
set_option maxHeartbeats 800000
def QTrial (J : H→L[ℝ]F) (Q : H→ℝ) (E : ℝ) (d : ℕ) : Prop :=
  ∃ u : Fin d→H, Orthonormal ℝ (J ∘ u) ∧ ∀ a : Fin d→ℝ,Q (∑ i,a i•u i)≤E*(∑ i,(a i)^2)
theorem QTrial_transport (J : H→L[ℝ]F) (J' : H'→L[ℝ]F') (Q : H→ℝ) (Q' : H'→ℝ) (L : H≃ₗ[ℝ]H')
    {c : ℝ} (hc : 0<c) (hm : ∀ x,‖J' (L x)‖^2=‖J x‖^2) (he : ∀ x,Q' (L x)=c*Q x) (E : ℝ) (d : ℕ) :
    QTrial J Q E d ↔ QTrial J' Q' (c*E) d := by
  have hi (x y : H) : ⟪J' (L x),J' (L y)⟫_ℝ=⟪J x,J y⟫_ℝ := by
    have h := hm (x+y)
    rw [map_add,map_add,map_add,norm_add_sq_real,norm_add_sq_real,hm x,hm y] at h
    linarith
  constructor
  · rintro ⟨u,hu,h⟩
    refine ⟨fun i=>L (u i),?_,?_⟩
    · rw [orthonormal_iff_ite] at hu ⊢
      intro i j
      exact (hi (u i) (u j)).trans (hu i j)
    · intro a
      have hL : (∑ i,a i•L (u i))=L (∑ i,a i•u i) := by simp
      rw [hL,he,mul_assoc]
      exact mul_le_mul_of_nonneg_left (h a) hc.le
  · rintro ⟨u,hu,h⟩
    let v := fun i=>L.symm (u i)
    have hv : Orthonormal ℝ (J ∘ v) := by
      rw [orthonormal_iff_ite] at hu ⊢
      intro i j
      have H := hi (v i) (v j)
      have H' : ⟪J (v i),J (v j)⟫_ℝ=⟪J' (u i),J' (u j)⟫_ℝ := by
        simpa only [v,LinearEquiv.apply_symm_apply] using H.symm
      exact H'.trans (hu i j)
    refine ⟨v,hv,?_⟩
    intro a
    have hL : L (∑ i,a i•v i)=∑ i,a i•u i := by simp [v]
    have H := h a
    rw [←hL,he,mul_assoc] at H
    exact le_of_mul_le_mul_left H hc
#print axioms QTrial_transport
end RobinFull
