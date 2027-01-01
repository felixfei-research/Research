import RobinCoreModePhysicalTrial
noncomputable section
open Set Filter Real
open scoped Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1100000
theorem physical_line_deriv_x (f : Point 2→ℝ) (x y:ℝ) :
    lineDeriv ℝ f (planeCart x y) (EuclideanSpace.single (0:Fin 2) 1)=deriv (fun t=>f (planeCart t y)) x := by
  let u : PlanarTest:=fun s t=>f (planeCart s t)
  have he:euclideanTrial u=f:=by funext z;unfold euclideanTrial u;rw [planeCart_reconstruct]
  have H:=euclideanTrial_dx u (planeCart x y)
  rw [he,planeCart_x,planeCart_y] at H
  exact H
theorem physical_line_deriv_y (f : Point 2→ℝ) (x y:ℝ) :
    lineDeriv ℝ f (planeCart x y) (EuclideanSpace.single (1:Fin 2) 1)=deriv (fun t=>f (planeCart x t)) y := by
  let u : PlanarTest:=fun s t=>f (planeCart s t)
  have he:euclideanTrial u=f:=by funext z;unfold euclideanTrial u;rw [planeCart_reconstruct]
  have H:=euclideanTrial_dy u (planeCart x y)
  rw [he,planeCart_x,planeCart_y] at H
  exact H
theorem core_trial_vertical_derivative (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β) {g:ℝ→ℝ}
    (hSupp:∀ x∉Icc (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ),g x=0)
    {x y:ℝ} (hx:x∈Ioo (0:ℝ) 1) (hy:y∈Ioo (K.floor x) (K.roof x)) :
    lineDeriv ℝ (physicalCoreTrial K β hβ g) (planeCart x y) (EuclideanSpace.single (1:Fin 2) 1)=
      deriv (fun t=>g x*sliceShiftMode (K.floor x) (K.roof x) β t) y := by
  rw [physical_line_deriv_y]
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Ioo_mem_nhds hy.1 hy.2] with t ht
  exact physical_core_trial_value K hβ hSupp hx (Ioo_subset_Icc_self ht)
theorem core_trial_axial_derivative (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β) {g:ℝ→ℝ}
    {x y:ℝ} (hx:x∈Ioo (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ))
    (hy:y∈Icc (-1:ℝ) 1) (hg:DifferentiableAt ℝ g x)
    (hk:DifferentiableAt ℝ (physicalCoreFrequency K β) x)
    (hc:DifferentiableAt ℝ (physicalCoreMidline K) x) :
    lineDeriv ℝ (physicalCoreTrial K β hβ g) (planeCart x y) (EuclideanSpace.single (0:Fin 2) 1)=
      deriv g x*cos (physicalCoreFrequency K β x*(y-physicalCoreMidline K x))-
      g x*sin (physicalCoreFrequency K β x*(y-physicalCoreMidline K x))*
        (deriv (physicalCoreFrequency K β) x*(y-physicalCoreMidline K x)-physicalCoreFrequency K β x*deriv (physicalCoreMidline K) x) := by
  rw [physical_line_deriv_x]
  exact (clamped_mode_hasDeriv_x hx hy hk.hasDerivAt hc.hasDerivAt hg.hasDerivAt).deriv
#print axioms physical_line_deriv_x
#print axioms physical_line_deriv_y
#print axioms core_trial_vertical_derivative
#print axioms core_trial_axial_derivative
end RobinFull
