import RobinRadialGauge

noncomputable section
open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Pointwise Topology
namespace RobinFull
variable {dim : ℕ}
variable [Nontrivial (Point dim)]

abbrev sphereMeasure (dim : ℕ) : Measure (Sphere dim) :=
  (volume : Measure (Point dim)).toSphere

theorem polar_full_lintegral (c : Point dim) (F : Point dim → ℝ≥0∞) :
    (∫⁻ x, F x) =
      ∫⁻ p : Sphere dim × Ioi (0:ℝ), F (c+p.2.val • p.1.val)
        ∂((sphereMeasure dim).prod (Measure.volumeIoiPow (dim-1))) := by
  let e := homeomorphUnitSphereProd (Point dim)
  have hp := (volume : Measure (Point dim)).measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace,Fintype.card_fin] at hp
  calc
    (∫⁻ x,F x) = ∫⁻ x : Point dim,F (c+x) :=
      ((measurePreserving_add_left volume c).lintegral_comp_emb (MeasurableEquiv.addLeft c).measurableEmbedding F).symm
    _ = ∫⁻ x : ({0}ᶜ : Set (Point dim)), F (c+x.val) ∂((volume : Measure (Point dim)).comap (↑)) := by
      rw [lintegral_subtype_comap (μ:=volume) (measurableSet_singleton (0 : Point dim)).compl (fun x => F (c+x))]
      rw [restrict_compl_singleton]
    _ = _ := by
      have H := hp.lintegral_comp_emb (Homeomorph.measurableEmbedding _) (fun p => F (c+p.2.val • p.1.val))
      rw [← H]
      apply lintegral_congr
      intro x
      rw [show (e x).2.val • (e x).1.val = x.val by
        have h := congrArg Subtype.val (e.symm_apply_apply x)
        exact h]

theorem polar_region_lintegral (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    (F : Point dim → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x in K.carrier,F x) =
      ∫⁻ p : Sphere dim × Ioi (0:ℝ), (if p.2.val<radialRadius K c p.1 then F (c+p.2.val • p.1.val) else 0)
        ∂((sphereMeasure dim).prod (Measure.volumeIoiPow (dim-1))) := by
  rw [←lintegral_indicator K.open_carrier.measurableSet,polar_full_lintegral c]
  apply lintegral_congr
  intro p
  classical
  rw [indicator_apply,radial_mem_iff K hc p.1 p.2.2.le]

#print axioms polar_full_lintegral
#print axioms polar_region_lintegral
end RobinFull
