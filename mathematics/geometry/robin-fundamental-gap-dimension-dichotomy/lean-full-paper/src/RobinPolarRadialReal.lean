import RobinPolarIntegrable
noncomputable section
open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Pointwise Topology
namespace RobinFull
variable {dim : ℕ}

theorem polar_radial_real (F : ℝ→ℝ) :
    (∫ r : Ioi (0:ℝ),F r.val ∂Measure.volumeIoiPow (dim-1)) =
      ∫ r in Ioi (0:ℝ), r^(dim-1)*F r := by
  unfold Measure.volumeIoiPow
  have hm : Measurable (fun r : Ioi (0:ℝ)=>ENNReal.ofReal (r.val^(dim-1))) :=
    ENNReal.measurable_ofReal.comp (measurable_subtype_coe.pow_const _)
  rw [integral_withDensity_eq_integral_toReal_smul (μ:=volume.comap Subtype.val) hm
    (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  have H : (fun r : Ioi (0:ℝ) => (ENNReal.ofReal (r.val^(dim-1))).toReal • F r.val) =
      fun r : Ioi (0:ℝ)=>r.val^(dim-1)*F r.val := by
    funext r
    rw [ENNReal.toReal_ofReal (pow_nonneg r.property.le _),smul_eq_mul]
  rw [H,integral_subtype_comap measurableSet_Ioi (fun r : ℝ=>r^(dim-1)*F r)]

theorem polar_shell_interval (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    [Nontrivial (Point dim)] (θ : Sphere dim) {ε : ℝ} (hε1 : ε<1) (F : Point dim→ℝ) :
    (∫ r : Ioi (0:ℝ),
      {x : Point dim | 1-ε<centeredGauge K c x ∧ centeredGauge K c x<1}.indicator F
        (c+r.val • θ.val) ∂Measure.volumeIoiPow (dim-1)) =
      ∫ r in Ioo ((1-ε)*radialRadius K c θ) (radialRadius K c θ),
        r^(dim-1)*F (c+r•θ.val) := by
  rw [polar_radial_real (fun r=>{x : Point dim | 1-ε<centeredGauge K c x ∧ centeredGauge K c x<1}.indicator F
        (c+r • θ.val))]
  let R := radialRadius K c θ
  have hR : 0<R := radial_radius_pos K hc θ
  have hpos : 0<(1-ε)*R := mul_pos (sub_pos.mpr hε1) hR
  have H (r : ℝ) (hr : 0<r) :
      (1-ε<centeredGauge K c (c+r•θ.val) ∧ centeredGauge K c (c+r•θ.val)<1) ↔
        r∈Ioo ((1-ε)*R) R := by
    have hx : centeredGauge K c (c+r•θ.val)=r/R := by
      rw [centeredGauge,add_sub_cancel_left,radial_gauge_smul K c hr.le]
      change r*radialGauge K c θ.val=r/R
      simp [R,radialRadius,div_eq_mul_inv,radial_gauge_pos K hc (sphere_nonzero θ)]
    rw [hx]
    exact and_congr (lt_div_iff₀ hR) (by rw [div_lt_iff₀ hR,one_mul])
  have hsub : Ioo ((1-ε)*R) R ⊆ Ioi (0:ℝ) := fun r hr=>hpos.trans hr.1
  rw [←Measure.restrict_restrict_of_subset hsub,←integral_indicator measurableSet_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change r^(dim-1)*{x : Point dim | 1-ε<centeredGauge K c x ∧ centeredGauge K c x<1}.indicator F (c+r•θ.val) = _
  by_cases hm : r∈Ioo ((1-ε)*R) R
  · rw [indicator_of_mem hm,indicator_of_mem (show c+r•θ.val∈{x : Point dim | 1-ε<centeredGauge K c x ∧ centeredGauge K c x<1} from (H r hr).2 hm)]
  · rw [indicator_of_notMem hm,indicator_of_notMem (show c+r•θ.val∉{x : Point dim | 1-ε<centeredGauge K c x ∧ centeredGauge K c x<1} from fun hh=>(hm ((H r hr).1 hh))),mul_zero]

#print axioms polar_radial_real
#print axioms polar_shell_interval
end RobinFull
