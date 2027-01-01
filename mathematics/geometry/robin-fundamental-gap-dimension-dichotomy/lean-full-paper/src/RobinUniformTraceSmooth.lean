import RobinRadialTraceNorm
import RobinHausdorffSurfaceWeight
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1200000
def uniformTraceA (dim : ℕ) (r R : ℝ) : ℝ := 2*(R^dim*r⁻¹)/(r*(r/2)^(dim-1))
def uniformTraceB (dim : ℕ) (r R : ℝ) : ℝ := R^2*(R^dim*r⁻¹)/(r*(r/2)^(dim-1))
theorem uniform_smooth_trace_interpolation (K : CenteredRegion dim) {r R : ℝ} (hr : 0<r) (hR0 : 0≤R)
    (hb : ball K.center r⊆K.region.carrier) (hRadius : ∀ z∈K.region.carrier,‖z-K.center‖≤R)
    (u : Point dim→ℝ) (hu : ContDiff ℝ 1 u) (δ : ℝ) (hδ : 0<δ) (hδ2 : δ≤1/2) :
    ‖(surface_cont_memLp K hu.continuous).toLp u‖^2 ≤
      (uniformTraceA dim r R/δ)*‖massMap K.region.carrier (regionJet K.region u hu)‖^2+
      (uniformTraceB dim r R*δ)*(∑ i : Fin dim,‖partialMap K.region.carrier i (regionJet K.region u hu)‖^2) := by
  let m:=r
  let M:=R
  let C:=R^dim*r⁻¹
  have hm : 0<m:=hr
  have hC : 0≤C:=by dsimp [C]; positivity
  have hR (θ : Sphere dim) : m≤radialRadius K.region K.center θ ∧ radialRadius K.region K.center θ≤M :=
    ⟨radial_radius_uniform_lower K.region hr hb θ,radial_radius_uniform_upper K.region K.inside hRadius θ⟩
  have hW (θ : Sphere dim) : 0≤radialSurfaceWeight K.region K.center θ ∧ radialSurfaceWeight K.region K.center θ≤C :=
    radial_surface_weight_uniform_ball K.region hr hb hR0 hRadius θ
  let a := m*(m/2)^(dim-1)
  have ha : 0<a := by dsimp [a,m]; positivity
  change ((‖(surface_cont_memLp K hu.continuous).toLp u‖^2) ≤
      (2*C/a/δ)*‖massMap K.region.carrier (regionJet K.region u hu)‖^2+
      (M^2*C/a*δ)*(∑ i : Fin dim,‖partialMap K.region.carrier i (regionJet K.region u hu)‖^2))
  have H := radial_trace_lintegral_bound K hu hm hR hC (fun θ => (hW θ).2) hδ hδ2
  rw [←SharpSteklov.steklov_memLp_norm_lintegral (surface_cont_memLp K hu.continuous),
    ←SharpSteklov.steklov_memLp_norm_lintegral
      (cont_memLp_bounded_region K.region.compactClosure subset_closure K.region.open_carrier.measurableSet hu.continuous),
    smooth_energy_norm K.region hu] at H
  have hRhs : ENNReal.ofReal (2*C) * ENNReal.ofReal
      ‖(cont_memLp_bounded_region K.region.compactClosure subset_closure K.region.open_carrier.measurableSet hu.continuous).toLp u‖^2 +
      ENNReal.ofReal (δ^2*M^2*C) * ENNReal.ofReal
      (∑ i : Fin dim,‖partialMap K.region.carrier i (regionJet K.region u hu)‖^2) ≠ ⊤ := by finiteness
  have H' := ENNReal.toReal_mono hRhs H
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0≤δ*m*(m/2)^(dim-1)),
    ENNReal.toReal_pow,ENNReal.toReal_ofReal (norm_nonneg _),
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0≤2*C),
    ENNReal.toReal_pow,ENNReal.toReal_ofReal (norm_nonneg _),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0≤δ^2*M^2*C),
    ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _=>sq_nonneg _))] at H'
  rw [regionJet_mass]
  have hδa : 0<δ*a := mul_pos hδ ha
  apply (mul_le_mul_iff_right₀ hδa).mp
  calc
    _ ≤ 2*C*‖(cont_memLp_bounded_region K.region.compactClosure subset_closure K.region.open_carrier.measurableSet hu.continuous).toLp u‖^2 +
       δ^2*M^2*C*(∑ i : Fin dim, ‖partialMap K.region.carrier i (regionJet K.region u hu)‖^2) := by
         simpa only [a,mul_assoc,mul_comm,mul_left_comm] using H'
    _ = _ := by
      field_simp [ha.ne',hδ.ne']

#print axioms uniform_smooth_trace_interpolation
end RobinFull
