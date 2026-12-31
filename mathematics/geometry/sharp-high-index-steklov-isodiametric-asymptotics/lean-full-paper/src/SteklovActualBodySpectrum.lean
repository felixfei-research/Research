import SteklovSimilarityNegative
import SteklovActualPhysicalIsodiametry
noncomputable section
open Set Filter Metric
open scoped Topology
namespace SharpSteklov
set_option maxHeartbeats 3000000

def steklovPhysicalEigenvalue (Ω : Set Plane) (n : ℕ) : ℝ :=
  sInf {t : ℝ | SteklovSmoothNegativePlane Ω t (n+1)}

theorem steklov_normalized_physical_eigenvalue (K : DiameterAlignedBody) (n : ℕ) :
    steklovPhysicalEigenvalue K.carrier n=steklovActualEigenvalue K n := by
  unfold steklovPhysicalEigenvalue
  have H : {t : ℝ | SteklovSmoothNegativePlane K.carrier t (n+1)}=Ioi (steklovActualEigenvalue K n) := by
    ext t; exact steklov_actual_negative_plane_iff K n t
  rw [H,csInf_Ioi]

theorem steklov_physical_similarity_covariance (K : ActualPlanarConvexBody)
    (B : DiameterAlignedBody) (F : Plane≃ₜ Plane) (hB : B.carrier=F '' K.carrier)
    (hF : ∀ x y : Plane,dist (F x) (F y)=dist x y/Metric.diam K.carrier) (n : ℕ) :
    steklovActualEigenvalue B n=Metric.diam K.carrier*steklovPhysicalEigenvalue K.carrier n := by
  let D:=Metric.diam K.carrier
  have hD : 0<D:=K.actual_diameter_positive
  have hF' (x y : Plane) : dist (F x) (F y)=D⁻¹*dist x y := by rw [hF,div_eq_mul_inv,mul_comm]
  have H (t : ℝ) : SteklovSmoothNegativePlane K.carrier t (n+1) ↔
      steklovActualEigenvalue B n / D<t := by
    have H0:=steklov_negative_similarity_iff (inv_pos.mpr hD) F hF' K.carrier (D*t) (n+1)
    rw [←hB,←mul_assoc,inv_mul_cancel₀ hD.ne',one_mul,steklov_actual_negative_plane_iff] at H0
    rw [div_lt_iff₀ hD,mul_comm t D]
    exact H0.symm
  have hSet : {t : ℝ|SteklovSmoothNegativePlane K.carrier t (n+1)}=Ioi (steklovActualEigenvalue B n/D) := by
    ext t;exact H t
  unfold steklovPhysicalEigenvalue
  rw [hSet,csInf_Ioi]
  change _=D*(_/D)
  field_simp [hD.ne']

theorem steklov_actual_body_scaling :
    ClassicalPlanarSteklovSimilarityScaling (fun K n=>steklovPhysicalEigenvalue K.carrier n) steklovActualEigenvalue :=
  steklov_physical_similarity_covariance
#print axioms steklov_normalized_physical_eigenvalue
#print axioms steklov_actual_body_scaling
end SharpSteklov
