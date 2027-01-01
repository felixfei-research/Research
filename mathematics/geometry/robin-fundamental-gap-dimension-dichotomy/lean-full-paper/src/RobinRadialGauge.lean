import RobinWeakH1Equivalence
import SteklovConvexGauge
import Mathlib.MeasureTheory.Constructions.HaarToSphere

noncomputable section
open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Pointwise Topology
namespace RobinFull
variable {dim : ℕ}

theorem Region.interiorClosure {n : ℕ} (D : Region n) : interior (closure D.carrier) = D.carrier := by
  rw [D.convex.interior_closure_eq_interior_of_nonempty_interior, D.open_carrier.interior_eq]
  rw [D.open_carrier.interior_eq]
  exact D.nonempty

abbrev Sphere (n : ℕ) := sphere (0 : Point n) 1

def radialGauge (D : Region dim) (c : Point dim) : Point dim → ℝ :=
  SharpSteklov.steklovGauge (closure D.carrier) c

def radialRadius (D : Region dim) (c : Point dim) (θ : Sphere dim) : ℝ :=
  (radialGauge D c θ.val)⁻¹

def radialBoundary (D : Region dim) (c : Point dim) (θ : Sphere dim) : Point dim :=
  c + radialRadius D c θ • θ.val

theorem sphere_norm (θ : Sphere dim) : ‖θ.val‖ = 1 := by
  simpa only [mem_sphere,dist_zero_right] using θ.property

theorem sphere_nonzero (θ : Sphere dim) : θ.val ≠ 0 := by
  intro h
  have H := sphere_norm θ
  rw [h,norm_zero] at H
  norm_num at H

theorem radial_gauge_pos (D : Region dim) {c : Point dim} (hc : c∈D.carrier) {x : Point dim} (hx : x≠0) :
    0<radialGauge D c x :=
  SharpSteklov.steklov_gauge_pos D.compactClosure (by rwa [D.interiorClosure]) hx

theorem radial_gauge_lipschitz (D : Region dim) {c : Point dim} (hc : c∈D.carrier) :
    ∃ C : ℝ≥0, LipschitzWith C (radialGauge D c) :=
  SharpSteklov.steklov_gauge_lipschitz D.convex.closure (by rwa [D.interiorClosure])

theorem radial_gauge_continuous (D : Region dim) {c : Point dim} (hc : c∈D.carrier) :
    Continuous (radialGauge D c) := by
  obtain ⟨C,hC⟩ := radial_gauge_lipschitz D hc
  exact hC.continuous

theorem radial_gauge_smul (D : Region dim) (c : Point dim) {r : ℝ} (hr : 0≤r) (x : Point dim) :
    radialGauge D c (r•x) = r*radialGauge D c x := by
  unfold radialGauge SharpSteklov.steklovGauge
  rw [gauge_smul_of_nonneg hr,smul_eq_mul]

theorem radial_radius_pos (D : Region dim) {c : Point dim} (hc : c∈D.carrier) (θ : Sphere dim) :
    0<radialRadius D c θ :=
  inv_pos.mpr (radial_gauge_pos D hc (sphere_nonzero θ))

theorem radial_radius_continuous (D : Region dim) {c : Point dim} (hc : c∈D.carrier) :
    Continuous (radialRadius D c) :=
  ((radial_gauge_continuous D hc).comp continuous_subtype_val).inv₀
    (fun θ => (radial_gauge_pos D hc (sphere_nonzero θ)).ne')

theorem radial_mem_iff (D : Region dim) {c : Point dim} (hc : c∈D.carrier)
    (θ : Sphere dim) {r : ℝ} (hr : 0≤r) :
    c+r•θ.val ∈ D.carrier ↔ r < radialRadius D c θ := by
  have H := SharpSteklov.steklov_gauge_interior D.convex.closure (by rwa [D.interiorClosure] : c∈interior (closure D.carrier))
    (z:=r•θ.val)
  rw [D.interiorClosure] at H
  rw [←H]
  change radialGauge D c (r•θ.val)<1 ↔ _
  rw [radial_gauge_smul D c hr,radialRadius]
  rw [←one_div]
  exact (lt_div_iff₀ (radial_gauge_pos D hc (sphere_nonzero θ))).symm

theorem radial_boundary_mem (D : Region dim) {c : Point dim} (hc : c∈D.carrier) (θ : Sphere dim) :
    radialBoundary D c θ ∈ frontier D.carrier := by
  have H := SharpSteklov.steklov_gauge_radial_mem D.convex.closure D.compactClosure
    (by rwa [D.interiorClosure] : c∈interior (closure D.carrier)) (sphere_nonzero θ)
  change radialBoundary D c θ ∈ closure (closure D.carrier) \ interior (closure D.carrier) at H
  rw [closure_closure,D.interiorClosure] at H
  change radialBoundary D c θ ∈ closure D.carrier \ interior D.carrier
  rwa [D.open_carrier.interior_eq]

#print axioms Region.interiorClosure
#print axioms radial_mem_iff
#print axioms radial_boundary_mem
end RobinFull
