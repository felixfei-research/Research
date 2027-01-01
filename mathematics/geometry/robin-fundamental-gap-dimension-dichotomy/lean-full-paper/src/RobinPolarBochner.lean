import RobinPolarVolume
import RobinShellGreen
noncomputable section
open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Pointwise Topology
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]

theorem polar_full_integral (c : Point dim) (F : Point dim → ℝ) :
    (∫ x, F x) =
      ∫ p : Sphere dim × Ioi (0:ℝ), F (c+p.2.val • p.1.val)
        ∂((sphereMeasure dim).prod (Measure.volumeIoiPow (dim-1))) := by
  let e := homeomorphUnitSphereProd (Point dim)
  have hp := (volume : Measure (Point dim)).measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace,Fintype.card_fin] at hp
  calc
    (∫ x,F x) = ∫ x : Point dim,F (c+x) :=
      ((measurePreserving_add_left volume c).integral_comp (MeasurableEquiv.addLeft c).measurableEmbedding F).symm
    _ = ∫ x : ({0}ᶜ : Set (Point dim)), F (c+x.val) ∂((volume : Measure (Point dim)).comap (↑)) := by
      rw [integral_subtype_comap (μ:=volume) (measurableSet_singleton (0 : Point dim)).compl (fun x => F (c+x))]
      rw [restrict_compl_singleton]
    _ = _ := by
      have H := hp.integral_comp (Homeomorph.measurableEmbedding _) (fun p => F (c+p.2.val • p.1.val))
      rw [← H]
      apply integral_congr_ae
      filter_upwards with x
      rw [show (e x).2.val • (e x).1.val = x.val by
        have h := congrArg Subtype.val (e.symm_apply_apply x)
        exact h]
#print axioms polar_full_integral
end RobinFull
