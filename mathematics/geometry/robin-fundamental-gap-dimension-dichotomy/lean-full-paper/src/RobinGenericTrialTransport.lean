import RobinGenericSpectral
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace Topology
namespace RobinFull
open EndoConnected
variable {H H' F F' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [CompleteSpace F']
set_option maxHeartbeats 1000000
theorem transport_inner_mass (J : H→L[ℝ]F) (J' : H'→L[ℝ]F') (L : H≃ₗ[ℝ]H')
    (hm : ∀ x,‖J' (L x)‖^2=‖J x‖^2) (x y : H) :
    ⟪J' (L x),J' (L y)⟫_ℝ=⟪J x,J y⟫_ℝ := by
  have h := hm (x+y)
  rw [map_add,map_add,map_add,norm_add_sq_real,norm_add_sq_real,hm x,hm y] at h
  linarith

theorem mass_trial_transport (J : H→L[ℝ]F) (J' : H'→L[ℝ]F') (L : H≃ₗ[ℝ]H')
    {c : ℝ} (hc : 0<c) (hm : ∀ x,‖J' (L x)‖^2=‖J x‖^2)
    (he : ∀ x,‖L x‖^2=c*‖x‖^2+(1-c)*‖J x‖^2)
    (E : ℝ) (d : ℕ) :
    EndoMassTrial J E d ↔ EndoMassTrial J' (c*E) d := by
  constructor
  · rintro ⟨u,hu,h⟩
    refine ⟨fun i=>L (u i),?_,?_⟩
    · rw [orthonormal_iff_ite] at hu ⊢
      intro i j
      exact (transport_inner_mass J J' L hm (u i) (u j)).trans (hu i j)
    · intro a
      have hMass : ‖J (∑ i,a i•u i)‖^2=∑ i,(a i)^2 := by
        rw [map_sum]
        simp_rw [map_smul]
        change ‖∑ i,a i•(J ∘ u) i‖^2=_
        exact endo_ortho_sum_norm hu a
      have hL : (∑ i,a i•L (u i))=L (∑ i,a i•u i) := by simp
      rw [hL,he,hMass]
      have H := mul_le_mul_of_nonneg_left (h a) hc.le
      linarith
  · rintro ⟨u,hu,h⟩
    let v := fun i=>L.symm (u i)
    have hv : Orthonormal ℝ (J ∘ v) := by
      rw [orthonormal_iff_ite] at hu ⊢
      intro i j
      have H := transport_inner_mass J J' L hm (v i) (v j)
      have H' : ⟪J (v i),J (v j)⟫_ℝ=⟪J' (u i),J' (u j)⟫_ℝ := by
        simpa only [v,LinearEquiv.apply_symm_apply] using H.symm
      exact H'.trans (hu i j)
    refine ⟨v,hv,?_⟩
    intro a
    have hMass : ‖J (∑ i,a i•v i)‖^2=∑ i,(a i)^2 := by
      rw [map_sum]
      simp_rw [map_smul]
      change ‖∑ i,a i•(J ∘ v) i‖^2=_
      exact endo_ortho_sum_norm hv a
    have hL : L (∑ i,a i•v i)=∑ i,a i•u i := by simp [v]
    have H := h a
    rw [←hL,he,hMass] at H
    apply le_of_mul_le_mul_left _ hc
    linarith
#print axioms transport_inner_mass
#print axioms mass_trial_transport
end RobinFull
