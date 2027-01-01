import RobinHausdorffRadialConvergence
import RobinGaugeDerivatives
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 800000
theorem radial_gauge_convex_line (K : Region dim) {c : Point dim} (hc : c∈K.carrier) (x v : Point dim) :
    ConvexOn ℝ univ (fun t : ℝ=>radialGauge K c (x+t•v)) := by
  let S := SharpSteklov.steklovCentered (closure K.carrier) c
  have hCv : Convex ℝ S := SharpSteklov.steklov_centered_convex K.convex.closure c
  have hAbs : Absorbent ℝ S := absorbent_nhds_zero (SharpSteklov.steklov_centered_nhds (by rwa [K.interiorClosure]))
  refine ⟨convex_univ,?_⟩
  intro a _ b _ s t hs ht hst
  change gauge S (x+(s*a+t*b)•v)≤s*gauge S (x+a•v)+t*gauge S (x+b•v)
  have he : x+(s*a+t*b)•v=s•(x+a•v)+t•(x+b•v) := by
    rw [smul_add,smul_add,smul_smul,smul_smul,add_smul]
    have hx : s•x+t•x=x := by rw [←add_smul,hst,one_smul]
    nth_rw 1 [←hx]
    abel
  rw [he]
  exact (gauge_add_le hCv hAbs _ _).trans_eq (by rw [gauge_smul_of_nonneg hs,gauge_smul_of_nonneg ht];rfl)

theorem radial_gauge_has_deriv_line (K : Region dim) (c x v : Point dim)
    (hd : DifferentiableAt ℝ (radialGauge K c) x) :
    HasDerivAt (fun t : ℝ=>radialGauge K c (x+t•v)) (fderiv ℝ (radialGauge K c) x v) 0 := by
  have hL : HasDerivAt (fun t : ℝ=>x+t•v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have H0 : HasFDerivAt (radialGauge K c) (fderiv ℝ (radialGauge K c) x) (x+(0:ℝ)•v) := by
    simpa only [zero_smul,add_zero] using hd.hasFDerivAt
  have H := H0.comp_hasDerivAt (0:ℝ) hL
  simpa only [zero_smul,add_zero] using H

theorem hausdorff_gauge_directional (D : ℕ→Region dim) (K : Region dim) {c : Point dim}
    (hc : c∈K.carrier) (hcn : ∀ n,c∈(D n).carrier)
    (h : Tendsto (fun n=>hausdorffDist (closure (D n).carrier) (closure K.carrier)) atTop (𝓝 0))
    (x v : Point dim) (hδ : DifferentiableAt ℝ (radialGauge K c) x)
    (hδn : ∀ n,DifferentiableAt ℝ (radialGauge (D n) c) x) :
    Tendsto (fun n=>fderiv ℝ (radialGauge (D n) c) x v)
      atTop (𝓝 (fderiv ℝ (radialGauge K c) x v)) :=
  RobinSmoothing.convex_directional_derivative_limit
    (fun n t=>radialGauge (D n) c (x+t•v)) (fun t=>radialGauge K c (x+t•v))
    _ _ (fun n=>radial_gauge_convex_line (D n) (hcn n) x v)
    (fun n=>radial_gauge_has_deriv_line (D n) c x v (hδn n))
    (radial_gauge_has_deriv_line K c x v hδ)
    (fun t=>hausdorff_radial_gauge_tendsto D K hc hcn h (x+t•v))
#print axioms radial_gauge_convex_line
#print axioms radial_gauge_has_deriv_line
#print axioms hausdorff_gauge_directional
end RobinFull
