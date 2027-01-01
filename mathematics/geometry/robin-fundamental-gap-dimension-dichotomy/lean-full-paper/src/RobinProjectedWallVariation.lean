import RobinExpandedWallRegion
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
variable {dim m : ℕ} [Nontrivial (Point dim)] {ι : Type*} [Fintype ι] [Nonempty ι]
set_option maxHeartbeats 900000
def projectedWallVelocity (L : ι→Point dim→L[ℝ]ℝ) (T : Point m→L[ℝ]Point dim) (j : ι) : ℝ :=
  ‖(L j).comp T‖
def projectedRadialWeight (K : Region dim) (T : Point m→L[ℝ]Point dim) (θ : Sphere dim) : ℝ :=
  radialRadius K 0 θ^dim * ‖(fderiv ℝ (radialGauge K 0) θ.val).comp T‖
theorem projected_wall_volume_derivative (K : Region dim) (hc : (0:Point dim)∈K.carrier)
    (hd : 0<dim) (L : ι→Point dim→L[ℝ]ℝ) (b : ι→ℝ) (hb : ∀ j,0<b j)
    (hK : K.carrier={z | ∀ j,L j z<b j}) (T : Point m→L[ℝ]Point dim)
    {F : Point dim→ℝ} (hF : Continuous F) :
    Tendsto (fun t : ℝ=>
      ((∫ x in (expandedWallRegion K L b (projectedWallVelocity L T) hb (fun j=>norm_nonneg _) hK t).carrier,F x)-
      (∫ x in K.carrier,F x))/t) (𝓝[>](0:ℝ))
      (𝓝 (∫ θ : Sphere dim,projectedRadialWeight K T θ*F (radialRadius K 0 θ•θ.val) ∂sphereMeasure dim)) := by
  let v:=projectedWallVelocity L T
  let D:=expandedWallRegion K L b v hb (fun j=>norm_nonneg _) hK
  let S:=fun θ : Sphere dim=>‖(fderiv ℝ (radialGauge K 0) θ.val).comp T‖
  have hS : Measurable S := by
    apply measurable_norm.comp
    exact ((ContinuousLinearMap.compL ℝ (Point m) (Point dim) ℝ).flip T).continuous.measurable.comp
      ((measurable_fderiv ℝ (radialGauge K 0)).comp measurable_subtype_coe)
  have ha : ∀ᵐ θ : Sphere dim ∂sphereMeasure dim,∀ j,L j θ.val/b j=radialGauge K 0 θ.val→v j/b j=S θ := by
    filter_upwards [gauge_sphere_ae_diff K hc] with θ hθ j hj
    dsimp [S,v,projectedWallVelocity]
    rw [active_wall_gauge_fderiv K hc L b hb hK θ.val hθ j hj,smul_comp,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hb j)),div_eq_mul_inv,mul_comm]
  have hD (t : ℝ) : (0:Point dim)∈(D t).carrier := expanded_wall_origin L b v hb (fun j=>norm_nonneg _) t
  have hDc : ∀ᶠ t : ℝ in 𝓝[>] 0,(D t).carrier={z | ∀ j,L j z<b j+t*v j} := by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
    change expandedWallSet L b v t=_
    simp [expandedWallSet,max_eq_left (le_of_lt (show (0:ℝ)<t from ht))]
  exact weighted_wall_volume_derivative K hc hd D hD L b v hb hK (fun j=>norm_nonneg _) hDc S hS ha hF
#print axioms projected_wall_volume_derivative
end RobinFull
