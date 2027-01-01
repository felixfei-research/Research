import RobinPolytopeGauge
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
set_option maxHeartbeats 900000
theorem active_wall_gauge_fderiv (K : Region dim) (hc : (0 : Point dim)∈K.carrier)
    (L : ι→Point dim→L[ℝ]ℝ) (b : ι→ℝ) (hb : ∀ j,0<b j)
    (hK : K.carrier={z | ∀ j,L j z<b j}) (z : Point dim)
    (hd : DifferentiableAt ℝ (radialGauge K 0) z) (j : ι)
    (hj : L j z/b j=radialGauge K 0 z) :
    fderiv ℝ (radialGauge K 0) z=(b j)⁻¹•L j := by
  let f := fun x=>radialGauge K 0 x-(b j)⁻¹*(L j x)
  have hmin : IsLocalMin f z := by
    apply Eventually.of_forall
    intro x
    change radialGauge K 0 z-(b j)⁻¹*L j z≤radialGauge K 0 x-(b j)⁻¹*L j x
    rw [←div_eq_inv_mul,←div_eq_inv_mul,hj,sub_self,sub_nonneg]
    rw [polytope_wall_gauge K hc L b hb hK x]
    exact wall_max_le L b x j
  have hfd : HasFDerivAt f (fderiv ℝ (radialGauge K 0) z-(b j)⁻¹•L j) z :=
    hd.hasFDerivAt.sub ((L j).hasFDerivAt.const_mul (b j)⁻¹)
  exact sub_eq_zero.mp (hmin.hasFDerivAt_eq_zero hfd)
theorem active_wall_radius (K : Region dim) (hc : (0 : Point dim)∈K.carrier)
    (L : ι→Point dim→L[ℝ]ℝ) (b : ι→ℝ) (hb : ∀ j,0<b j)
    (hK : K.carrier={z | ∀ j,L j z<b j}) (θ : Sphere dim) (j : ι)
    (hj : L j θ.val/b j=radialGauge K 0 θ.val) :
    0<L j θ.val ∧ radialRadius K 0 θ=b j/L j θ.val := by
  have hG := radial_gauge_pos K hc (sphere_nonzero θ)
  have hL : 0<L j θ.val := by
    have H : 0<L j θ.val/b j := by rwa [hj]
    have H' := (lt_div_iff₀ (hb j)).mp H
    simpa only [zero_mul] using H'
  refine ⟨hL,?_⟩
  unfold radialRadius
  rw [←hj,inv_div]
#print axioms active_wall_gauge_fderiv
#print axioms active_wall_radius
end RobinFull
