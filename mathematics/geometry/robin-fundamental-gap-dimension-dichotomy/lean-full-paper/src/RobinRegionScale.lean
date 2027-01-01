import RobinSurfaceIntrinsic
noncomputable section
open Set Metric Filter MeasureTheory
open scoped NNReal ENNReal Pointwise Topology ContDiff
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]

def scaledRegion (K : Region dim) (a : ℝ) (ha : 0<a) : Region dim where
  carrier := a • K.carrier
  open_carrier := by
    change IsOpen ((Homeomorph.smulOfNeZero a ha.ne' : Point dim ≃ₜ Point dim) '' K.carrier)
    exact (Homeomorph.smulOfNeZero a ha.ne').isOpenMap _ K.open_carrier
  bounded := K.bounded.smul₀ a
  convex := K.convex.smul a
  nonempty := K.nonempty.smul_set

def scaledCentered (K : CenteredRegion dim) (a : ℝ) (ha : 0<a) : CenteredRegion dim :=
  ⟨scaledRegion K.region a ha,a•K.center,smul_mem_smul_set K.inside⟩

theorem scaled_region_closure (K : Region dim) (a : ℝ) (ha : 0<a) :
    closure (scaledRegion K a ha).carrier = a•closure K.carrier := by
  change closure ((Homeomorph.smulOfNeZero a ha.ne' : Point dim ≃ₜ Point dim) '' K.carrier)=
    (Homeomorph.smulOfNeZero a ha.ne' : Point dim ≃ₜ Point dim) '' closure K.carrier
  exact ((Homeomorph.smulOfNeZero a ha.ne').image_closure _).symm

theorem scaled_centered_gauge_set (K : CenteredRegion dim) (a : ℝ) (ha : 0<a) :
    SharpSteklov.steklovCentered (closure (scaledRegion K.region a ha).carrier) (a•K.center) =
      a • SharpSteklov.steklovCentered (closure K.region.carrier) K.center := by
  unfold SharpSteklov.steklovCentered
  rw [scaled_region_closure,←smul_neg]
  ext z
  constructor
  · rintro ⟨p,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨-K.center+y,⟨y,hy,rfl⟩,by simp [smul_add]⟩
  · rintro ⟨p,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨a•y,⟨y,hy,rfl⟩,by simp [smul_add]⟩

theorem scaled_radial_gauge (K : CenteredRegion dim) (a : ℝ) (ha : 0<a) :
    radialGauge (scaledRegion K.region a ha) (a•K.center) = a⁻¹ • radialGauge K.region K.center := by
  unfold radialGauge SharpSteklov.steklovGauge
  rw [scaled_centered_gauge_set]
  exact gauge_smul_left_of_nonneg ha.le

theorem scaled_radial_radius (K : CenteredRegion dim) (a : ℝ) (ha : 0<a) (θ : Sphere dim) :
    radialRadius (scaledRegion K.region a ha) (a•K.center) θ=a*radialRadius K.region K.center θ := by
  unfold radialRadius
  rw [scaled_radial_gauge,Pi.smul_apply,smul_eq_mul,mul_inv_rev,inv_inv,mul_comm]

theorem scaled_radial_boundary (K : CenteredRegion dim) (a : ℝ) (ha : 0<a) (θ : Sphere dim) :
    radialBoundary (scaledRegion K.region a ha) (a•K.center) θ=a•radialBoundary K.region K.center θ := by
  unfold radialBoundary
  rw [scaled_radial_radius,smul_add,←smul_smul]

theorem scaled_radial_fderiv (K : CenteredRegion dim) (a : ℝ) (ha : 0<a) (x : Point dim)
    (hx : DifferentiableAt ℝ (radialGauge K.region K.center) x) :
    fderiv ℝ (radialGauge (scaledRegion K.region a ha) (a•K.center)) x=
      a⁻¹ • fderiv ℝ (radialGauge K.region K.center) x := by
  rw [scaled_radial_gauge]
  exact fderiv_const_smul (c:=a⁻¹) hx

#print axioms scaled_centered_gauge_set
#print axioms scaled_radial_gauge
#print axioms scaled_radial_boundary
end RobinFull
