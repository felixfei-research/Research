import RobinScalePhysicalInner
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 800000
theorem robin_scale_trial (K : CenteredRegion dim) (a : ℝ) (ha : 0<a) (hd : 0<dim) (β E : ℝ) (d : ℕ) :
    RobinPhysicalTrial K (a*β) E d ↔ RobinPhysicalTrial (scaledCentered K a ha) β (a⁻¹^2*E) d := by
  let D := scaledCentered K a ha
  let L := scaleNormEquiv K.region a ha
  have hc : 0<a⁻¹^2 := by positivity
  have hQ (u : H1 K.region) : robinActualQ D β (L u)=a⁻¹^2*robinActualQ K (a*β) u :=
    scale_norm_Q K a ha hd β u
  change RobinPhysicalTrial K (a*β) E d ↔ RobinPhysicalTrial D β (a⁻¹^2*E) d
  constructor
  · rintro ⟨u,hu,h⟩
    refine ⟨fun i=>L (u i),?_,?_⟩
    · rw [orthonormal_iff_ite] at hu ⊢
      intro i j
      exact (scale_norm_mass_inner K.region a ha (u i) (u j)).trans (hu i j)
    · intro b
      have hL : (∑ i,b i•L (u i))=L (∑ i,b i•u i) := by simp
      rw [hL,hQ,mul_assoc]
      exact mul_le_mul_of_nonneg_left (h b) hc.le
  · rintro ⟨u,hu,h⟩
    let v := fun i=>L.symm (u i)
    have hv : Orthonormal ℝ (H1Mass K.region ∘ v) := by
      rw [orthonormal_iff_ite] at hu ⊢
      intro i j
      have H := scale_norm_mass_inner K.region a ha (v i) (v j)
      change ⟪H1Mass D.region (L (v i)),H1Mass D.region (L (v j))⟫_ℝ=_ at H
      have H' : ⟪H1Mass K.region (v i),H1Mass K.region (v j)⟫_ℝ=⟪H1Mass D.region (u i),H1Mass D.region (u j)⟫_ℝ := by
        simpa only [v,LinearEquiv.apply_symm_apply] using H.symm
      exact H'.trans (hu i j)
    refine ⟨v,hv,?_⟩
    intro b
    have hL : L (∑ i,b i•v i)=∑ i,b i•u i := by simp [v]
    have H := h b
    rw [←hL,hQ,mul_assoc] at H
    exact le_of_mul_le_mul_left H hc
#print axioms robin_scale_trial
end RobinFull
