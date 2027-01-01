import RobinAxialMultiplier
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal InnerProductSpace Topology
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1000000
theorem robin_axial_weak_flux (K : CenteredRegion dim) (j : Fin dim) {β lam₁ lam₂ : ℝ}
    {u v : H1 K.region} (hu : WeakRobinEigen K β lam₁ u) (hv : WeakRobinEigen K β lam₂ v)
    (f : ℝ→ℝ) (hf : ContDiff ℝ 1 f)
    (C : ℝ) (hC : 0≤C) (h0 : ∀ t, |f t|≤C) (h1 : ∀ t, |deriv f t|≤C) :
    (∫ z,deriv f (z j)*
      (H1Mass K.region u z*partialMap K.region.carrier j v.val z -
        H1Mass K.region v z*partialMap K.region.carrier j u.val z) ∂BulkMeasure K.region.carrier) =
      (lam₂-lam₁)*(∫ z,f (z j)*H1Mass K.region u z*H1Mass K.region v z ∂BulkMeasure K.region.carrier) := by
  let m := axialMultiplier j f hf C hC h0 h1
  have H := robin_weak_flux K m hu hv
  have hF : ∀ i : Fin dim, bulkPartial i m.f=(fun z=>if i=j then deriv f (z j) else 0) := by
    intro i
    funext z
    exact bulk_partial_axial j i hf z
  simp_rw [mul_bulk_partial_inner] at H
  rw [mul_bulk_mass_inner] at H
  simp_rw [hF] at H
  have hz (i : Fin dim) : ((∫ z, (if i=j then deriv f (z j) else 0)*
      partialMap K.region.carrier i u.val z * H1Mass K.region v z ∂BulkMeasure K.region.carrier) -
      ∫ z, (if i=j then deriv f (z j) else 0)*
      partialMap K.region.carrier i v.val z * H1Mass K.region u z ∂BulkMeasure K.region.carrier) =
      if i=j then (∫ z,deriv f (z j)*partialMap K.region.carrier j u.val z*H1Mass K.region v z ∂BulkMeasure K.region.carrier) -
      (∫ z,deriv f (z j)*partialMap K.region.carrier j v.val z*H1Mass K.region u z ∂BulkMeasure K.region.carrier) else 0 := by
    by_cases h : i=j
    · subst i
      simp
    · simp [h]
  simp_rw [hz] at H
  rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ j)] at H
  change _ = (lam₁-lam₂)*(∫ z,f (z j)*H1Mass K.region u z*H1Mass K.region v z ∂BulkMeasure K.region.carrier) at H
  have hI1 : Integrable (fun z=>deriv f (z j)*partialMap K.region.carrier j u.val z*H1Mass K.region v z) (BulkMeasure K.region.carrier) := by
    have I := (Lp.memLp (mulBulkDerivative K.region m j (partialMap K.region.carrier j u.val))).integrable_mul (q:=2) (Lp.memLp (H1Mass K.region v))
    apply I.congr
    filter_upwards [robin_mul_ae (BulkMeasure K.region.carrier) (bulkPartial j m.f)
      (partial_continuous m.diff j).aestronglyMeasurable m.C m.nonneg (Eventually.of_forall (m.gradBound j)) (partialMap K.region.carrier j u.val)] with z hz
    change mulBulkDerivative K.region m j (partialMap K.region.carrier j u.val) z = _ at hz
    rw [Pi.mul_apply,hz,hF]
    simp
  have hI2 : Integrable (fun z=>deriv f (z j)*partialMap K.region.carrier j v.val z*H1Mass K.region u z) (BulkMeasure K.region.carrier) := by
    have I := (Lp.memLp (mulBulkDerivative K.region m j (partialMap K.region.carrier j v.val))).integrable_mul (q:=2) (Lp.memLp (H1Mass K.region u))
    apply I.congr
    filter_upwards [robin_mul_ae (BulkMeasure K.region.carrier) (bulkPartial j m.f)
      (partial_continuous m.diff j).aestronglyMeasurable m.C m.nonneg (Eventually.of_forall (m.gradBound j)) (partialMap K.region.carrier j v.val)] with z hz
    change mulBulkDerivative K.region m j (partialMap K.region.carrier j v.val) z = _ at hz
    rw [Pi.mul_apply,hz,hF]
    simp
  have he : (∫ z,deriv f (z j)*
      (H1Mass K.region u z*partialMap K.region.carrier j v.val z -
        H1Mass K.region v z*partialMap K.region.carrier j u.val z) ∂BulkMeasure K.region.carrier) =
      (∫ z,deriv f (z j)*partialMap K.region.carrier j v.val z*H1Mass K.region u z ∂BulkMeasure K.region.carrier) -
      (∫ z,deriv f (z j)*partialMap K.region.carrier j u.val z*H1Mass K.region v z ∂BulkMeasure K.region.carrier) := by
    rw [←integral_sub hI2 hI1]
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by ring
  rw [he]
  linarith only [H]
#print axioms robin_axial_weak_flux
end RobinFull
