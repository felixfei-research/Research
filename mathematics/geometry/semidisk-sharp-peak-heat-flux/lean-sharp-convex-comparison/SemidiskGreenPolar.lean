import SemidiskPolarAngular
import SemidiskRadialComparison

noncomputable section
namespace SemidiskModel
open Set Filter MeasureTheory
open scoped Topology NNReal

/-- Collapse the tested Cartesian Green identity after the two-coordinate
polar change of variables. The inputs are the three raw energy-term
integrands, angular slice calculus, and the actual boundary measure pairing. -/
theorem green_angular_test
    (U : Point→ℝ) (Dr Dθ : ℝ→ℝ→ℝ) {k : ℝ} (φ φ₁ : ℝ→ℝ)
    (BoundaryTest : ℝ) (hBoundary : 0≤BoundaryTest)
    (hAngular : ∀ᵐ r ∂volume, (∫ θ in Ioo (0:ℝ) Real.pi,Dθ r θ*Real.cos θ)=angularMoment U r)
    (iR : Integrable (fun p : Point => (-(p.1*φ₁ p.1))*(Dr p.1 p.2*Real.sin p.2))
      (volume.prod (volume.restrict (Ioo (0:ℝ) Real.pi))))
    (iT : Integrable (fun p : Point => (-(φ p.1/p.1))*(Dθ p.1 p.2*Real.cos p.2))
      (volume.prod (volume.restrict (Ioo (0:ℝ) Real.pi))))
    (iU : Integrable (fun p : Point => (k^2*p.1*φ p.1)*(valuePolar U p.1 p.2*Real.sin p.2))
      (volume.prod (volume.restrict (Ioo (0:ℝ) Real.pi))))
    (weakGreen : BoundaryTest = ∫ p : Point,
      (-(p.1*φ₁ p.1))*(Dr p.1 p.2*Real.sin p.2)+
      (-(φ p.1/p.1))*(Dθ p.1 p.2*Real.cos p.2)+
      (k^2*p.1*φ p.1)*(valuePolar U p.1 p.2*Real.sin p.2)
      ∂(volume.prod (volume.restrict (Ioo (0:ℝ) Real.pi)))) :
    0≤∫ r, -(r*radialDerivativeMoment Dr r*φ₁ r)+(k^2*r-r⁻¹)*angularMoment U r*φ r := by
  let μ := volume.restrict (Ioo (0:ℝ) Real.pi)
  let F (p : Point) := (-(p.1*φ₁ p.1))*(Dr p.1 p.2*Real.sin p.2)+
      (-(φ p.1/p.1))*(Dθ p.1 p.2*Real.cos p.2)+
      (k^2*p.1*φ p.1)*(valuePolar U p.1 p.2*Real.sin p.2)
  have hI : Integrable F (volume.prod μ) := (iR.add iT).add iU
  rw [weakGreen] at hBoundary
  change 0≤∫ p,F p ∂volume.prod μ at hBoundary
  rw [integral_prod F hI] at hBoundary
  refine hBoundary.trans_eq ?_
  apply integral_congr_ae
  filter_upwards [iR.prod_right_ae,iT.prod_right_ae,iU.prod_right_ae,hAngular] with r hr ht hu hA
  unfold F
  have hs : Integrable (fun θ=>-(r*φ₁ r)*(Dr r θ*Real.sin θ)+
      -(φ r/r)*(Dθ r θ*Real.cos θ)) μ := hr.add ht
  rw [integral_add hs hu,integral_add hr ht]
  rw [integral_const_mul,integral_const_mul,integral_const_mul,hA]
  unfold angularMoment radialDerivativeMoment valuePolar
  rw [div_eq_mul_inv]
  ring

#print axioms green_angular_test
end SemidiskModel
