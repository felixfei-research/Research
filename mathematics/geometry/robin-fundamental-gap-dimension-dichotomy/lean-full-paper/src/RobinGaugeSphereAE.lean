import RobinGaugeSphereDerivative

noncomputable section
open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Pointwise Topology
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]

theorem gauge_sphere_ae_diff (K : Region dim) {c : Point dim} (hc : c∈K.carrier) :
    ∀ᵐ θ : Sphere dim ∂sphereMeasure dim, DifferentiableAt ℝ (radialGauge K c) θ.val := by
  obtain ⟨C,hC⟩ := radial_gauge_lipschitz K hc
  have hA : ∀ᵐ x : Point dim ∂volume, DifferentiableAt ℝ (radialGauge K c) x :=
    hC.ae_differentiableAt
  let e := (homeomorphUnitSphereProd (Point dim)).toMeasurableEquiv
  have hp := (volume : Measure (Point dim)).measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace,Fintype.card_fin] at hp
  have hp' : MeasurePreserving e
      ((volume : Measure (Point dim)).comap (↑))
      ((sphereMeasure dim).prod (Measure.volumeIoiPow (dim-1))) := hp
  have hB : ∀ᵐ x : ({0}ᶜ : Set (Point dim)) ∂((volume : Measure (Point dim)).comap (↑)),
      DifferentiableAt ℝ (radialGauge K c) x.val :=
    (ae_restrict_iff_subtype (measurableSet_singleton (0 : Point dim)).compl).1
      (ae_restrict_of_ae hA)
  have hP := (hp'.symm e).quasiMeasurePreserving.ae hB
  have H : ∀ᵐ p : Sphere dim × Ioi (0:ℝ) ∂((sphereMeasure dim).prod (Measure.volumeIoiPow (dim-1))),
      DifferentiableAt ℝ (radialGauge K c) (p.2.val • p.1.val) := hP
  have H' := Measure.ae_ae_of_ae_prod H
  have hn : Measure.volumeIoiPow (dim-1) ≠ 0 := by
    intro hz
    have hh := Measure.volumeIoiPow_apply_Iio (dim-1) ⟨1,by norm_num⟩
    rw [hz] at hh
    simp at hh
    linarith [Nat.cast_nonneg (α:=ℝ) (dim-1)]
  letI : (ae (Measure.volumeIoiPow (dim-1))).NeBot := ae_neBot.mpr hn
  filter_upwards [H'] with θ hθ
  obtain ⟨r,hr⟩ := hθ.exists
  exact gauge_diff_of_radial_diff K c θ.val r.2 hr

#print axioms gauge_sphere_ae_diff
end RobinFull
