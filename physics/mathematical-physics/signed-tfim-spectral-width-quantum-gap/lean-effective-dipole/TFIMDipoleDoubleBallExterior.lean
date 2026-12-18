import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add

namespace SignedTFIM

/-- The exact axial primitive for the Coulomb potential of a uniform exterior ball,
after integrating the two transverse disk coordinates. -/
theorem coulombBall_axial_integral (a r : ℝ) (hr : 0 < r) (ha : r < a) :
    (∫ t in -r..r, Real.sqrt (a^2+r^2-2*a*t)-(a-t)) = 2*r^3/(3*a) := by
  have ha0 : 0 < a := hr.trans ha
  let q := fun t : ℝ => a^2+r^2-2*a*t
  let F := fun t : ℝ => -(q t*Real.sqrt (q t))/(3*a)-a*t+t^2/2
  have hqpos (t : ℝ) (ht : t ≤ r) : 0 < q t := by
    unfold q
    nlinarith [sq_pos_of_pos (sub_pos.mpr ha),mul_nonneg ha0.le (sub_nonneg.mpr ht)]
  have hF (t : ℝ) (ht : t ∈ Set.uIcc (-r) r) :
      HasDerivAt F (Real.sqrt (q t)-(a-t)) t := by
    have ht' : t ≤ r := by
      rw [Set.uIcc_of_le (by linarith)] at ht
      exact ht.2
    have hq : HasDerivAt q (-(2*a)) t := by
      unfold q
      simpa only [mul_one,zero_sub] using
        (hasDerivAt_const t (a^2+r^2)).sub ((hasDerivAt_id t).const_mul (2*a))
    have h := ((((hq.mul (hq.sqrt (hqpos t ht').ne')).neg.div_const (3*a)).sub
      ((hasDerivAt_id t).const_mul a)).add (((hasDerivAt_id t).pow 2).div_const 2))
    have he : Real.sqrt (q t) ≠ 0 := (Real.sqrt_pos.mpr (hqpos t ht')).ne'
    have hsq : (Real.sqrt (q t))^2=q t := Real.sq_sqrt (hqpos t ht').le
    convert h using 1 <;> simp only [id_eq, mul_one, pow_one]
    rw [← hsq,Real.sqrt_sq (Real.sqrt_nonneg (q t))]
    field_simp [ha0.ne',he]
    <;> ring
  have hfi : IntervalIntegrable (fun t => Real.sqrt (q t)-(a-t)) MeasureTheory.volume (-r) r := by
    apply Continuous.intervalIntegrable
    unfold q
    fun_prop
  change (∫ t in -r..r, Real.sqrt (q t)-(a-t)) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hfi]
  unfold F q
  rw [show a^2+r^2-2*a*r=(a-r)^2 by ring,
    show a^2+r^2-2*a*(-r)=(a+r)^2 by ring,
    Real.sqrt_sq (sub_nonneg.mpr ha.le),Real.sqrt_sq (by positivity)]
  field_simp [ha0.ne']
  <;> ring
#print axioms coulombBall_axial_integral
/-- Exact integration of the radial transverse disk profile, before the angular factor. -/
theorem coulombBall_disk_radial (b ρ : ℝ) (hb : 0 < b) :
    (∫ s in 0..ρ, s / Real.sqrt (b^2+s^2)) = Real.sqrt (b^2+ρ^2)-b := by
  have hp (s : ℝ) : 0 < b^2+s^2 := by positivity
  have H (s : ℝ) (hs : s ∈ Set.uIcc 0 ρ) :
      HasDerivAt (fun t => Real.sqrt (b^2+t^2)) (s/Real.sqrt (b^2+s^2)) s := by
    have hq : HasDerivAt (fun t : ℝ => b^2+t^2) (2*s) s := by
      simpa only [Nat.cast_ofNat, id_eq,show 2-1=(1:ℕ) by decide,pow_one,mul_one,zero_add] using
        (hasDerivAt_const s (b^2)).add ((hasDerivAt_id s).pow 2)
    convert hq.sqrt (hp s).ne' using 1
    field_simp [(Real.sqrt_pos.mpr (hp s)).ne']
    <;> ring
  have hi : IntervalIntegrable (fun s => s/Real.sqrt (b^2+s^2)) MeasureTheory.volume 0 ρ := by
    apply Continuous.intervalIntegrable
    apply continuous_id.div
    · fun_prop
    · intro s; exact (Real.sqrt_pos.mpr (hp s)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt H hi,zero_pow (by decide : (2:ℕ)≠0),add_zero,
    Real.sqrt_sq hb.le]
#print axioms coulombBall_disk_radial
end SignedTFIM

namespace SignedTFIM
open MeasureTheory Metric Set
open scoped ENNReal BigOperators Topology
abbrev RadialDisk := EuclideanSpace ℝ (Fin 2)
noncomputable def radialDiskUnitArea : ℝ := volume.real (closedBall (0:RadialDisk) 1)

theorem radialDisk_area_scale (r : ℝ) (hr : 0≤r) :
    volume (closedBall (0:RadialDisk) r) = ENNReal.ofReal (radialDiskUnitArea*r^2) := by
  rw [Measure.addHaar_closedBall' volume 0 hr]
  simp only [finrank_euclideanSpace,Fintype.card_fin,radialDiskUnitArea,Measure.real]
  rw [mul_comm, ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]

theorem densityRadialDisk_integral_constant (u : ℝ) (hu : 0≤u) :
    (∫ t in Icc (0:ℝ) u, 2*radialDiskUnitArea*t) = radialDiskUnitArea*u^2 := by
  simp_rw [integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le hu]
  have hd (t : ℝ) (_ : t ∈ uIcc (0:ℝ) u) :
      HasDerivAt (fun t : ℝ => radialDiskUnitArea*t^2) (2*radialDiskUnitArea*t) t := by
    convert ((hasDerivAt_id t).pow 2).const_mul radialDiskUnitArea using 1
    norm_num
    ring
  have hi : IntervalIntegrable (fun t : ℝ => 2*radialDiskUnitArea*t) volume 0 u :=
    (by fun_prop : Continuous (fun t : ℝ => 2*radialDiskUnitArea*t)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  ring

/-- Exact 2D radial law derived from scaling of disk area, not polar coordinates.
Keeping the unit area symbolic avoids any need for a preloaded spherical integral. -/
theorem volume_closedDisk_map_norm (R : ℝ) (hR : 0≤R) :
    Measure.map (fun x : RadialDisk => ‖x‖) (volume.restrict (closedBall 0 R)) =
      (volume.restrict (Icc (0:ℝ) R)).withDensity (fun t => ENNReal.ofReal (2*radialDiskUnitArea*t)) := by
  haveI : IsFiniteMeasure (volume.restrict (closedBall (0:RadialDisk) R)) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  haveI : IsFiniteMeasure (Measure.map (fun x : RadialDisk => ‖x‖)
      (volume.restrict (closedBall 0 R))) := inferInstance
  apply Measure.ext_of_Iic
  intro r
  rw [Measure.map_apply continuous_norm.measurable measurableSet_Iic,
    Measure.restrict_apply (continuous_norm.measurable measurableSet_Iic)]
  rw [withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  by_cases hr : 0≤r
  · have hpre : (fun x : RadialDisk => ‖x‖) ⁻¹' Iic r ∩ closedBall 0 R =
        closedBall 0 (min r R) := by
      ext x
      simp [mem_closedBall_zero_iff,le_min_iff]
    have hint : Iic r ∩ Icc (0:ℝ) R = Icc 0 (min r R) := by
      ext t
      simp only [mem_inter_iff,mem_Iic,mem_Icc,le_min_iff]
      tauto
    rw [hpre,hint,radialDisk_area_scale _ (le_min hr hR)]
    have hi : IntegrableOn (fun t => 2*radialDiskUnitArea*t) (Icc (0:ℝ) (min r R)) :=
      (by fun_prop : Continuous (fun t : ℝ => 2*radialDiskUnitArea*t)).continuousOn.integrableOn_compact isCompact_Icc
    have hnon : 0 ≤ᵐ[volume.restrict (Icc (0:ℝ) (min r R))] fun t => 2*radialDiskUnitArea*t :=
      (ae_restrict_mem measurableSet_Icc).mono (fun t ht =>
        mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) ht.1)
    rw [← ofReal_integral_eq_lintegral_ofReal hi hnon,densityRadialDisk_integral_constant _ (le_min hr hR)]
  · have h0 : (fun x : RadialDisk => ‖x‖) ⁻¹' Iic r ∩ closedBall 0 R = ∅ := by
      ext x
      simp only [mem_inter_iff,mem_preimage,mem_Iic,mem_empty_iff_false,iff_false]
      intro hx
      exact hr ((norm_nonneg x).trans hx.1)
    have h1 : Iic r ∩ Icc (0:ℝ) R = ∅ := by
      ext t
      simp only [mem_inter_iff,mem_Iic,mem_Icc,mem_empty_iff_false,iff_false]
      intro hx
      exact hr (hx.2.1.trans hx.1)
    rw [h0,h1,measure_empty,Measure.restrict_empty,lintegral_zero_measure]

#print axioms volume_closedDisk_map_norm

theorem radialDisk_open_integral (R : ℝ) {b : ℝ} (hR : 0≤R) (hb : 0<b) :
    (∫ x in ball (0:RadialDisk) R, (Real.sqrt (b^2+‖x‖^2))⁻¹) =
      (2*radialDiskUnitArea)*(Real.sqrt (b^2+R^2)-b) := by
  let F := fun t : ℝ => (Real.sqrt (b^2+t^2))⁻¹
  have hM : Measurable F := by unfold F; fun_prop
  have hset : ball (0:RadialDisk) R =ᵐ[volume] closedBall 0 R := by
    rw [ae_eq_set]
    constructor
    · rw [diff_eq_empty.mpr ball_subset_closedBall,measure_empty]
    · rw [closedBall_diff_ball,Measure.addHaar_sphere volume _ _]
  rw [setIntegral_congr_set hset]
  change (∫ x, F ‖x‖ ∂volume.restrict (closedBall 0 R)) = _
  rw [← integral_map continuous_norm.measurable.aemeasurable hM.aestronglyMeasurable,
    volume_closedDisk_map_norm R hR]
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) F]
  have hn : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) R), 0≤2*radialDiskUnitArea*t :=
    (ae_restrict_mem measurableSet_Icc).mono (fun t ht =>
      mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) ht.1)
  have he : (fun t => (ENNReal.ofReal (2*radialDiskUnitArea*t)).toReal • F t)
      =ᵐ[volume.restrict (Icc (0:ℝ) R)] (fun t => (2*radialDiskUnitArea)*(t/Real.sqrt (b^2+t^2))) := by
    filter_upwards [hn] with t ht
    rw [ENNReal.toReal_ofReal ht,smul_eq_mul]
    unfold F
    ring
  rw [integral_congr_ae he,integral_const_mul,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hR,
    coulombBall_disk_radial b R hb]

#print axioms radialDisk_open_integral

end SignedTFIM

namespace SignedTFIM
open MeasureTheory Metric
open scoped RealInnerProductSpace
abbrev BallAxisSpace := EuclideanSpace ℝ (Fin 3)

theorem euclidean_isometry_volume (L : BallAxisSpace ≃ₗᵢ[ℝ] BallAxisSpace) :
    MeasurePreserving L volume volume := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let c := b.map L
  have hb := b.measurePreserving_repr
  have hc := c.measurePreserving_repr_symm
  have hEq (x : BallAxisSpace) : c.repr.symm (b.repr x) = L x := by
    apply c.repr.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    apply WithLp.ofLp_injective
    funext i
    change b.repr x i = c.repr (L x) i
    rw [b.repr_apply_apply,c.repr_apply_apply]
    change ⟪b i,x⟫=⟪L (b i),L x⟫
    exact (L.inner_map_map _ _).symm
  have heq : (fun x => c.repr.symm (b.repr x))=L := funext hEq
  simpa only [Function.comp_apply,heq] using hc.comp hb

/-- Rotational reduction of the actual 3D exterior-ball integral. The remaining
axial integral is evaluated with two transverse polar coordinates. -/
theorem coulombBall_integral_axis (x : BallAxisSpace) (r : ℝ) :
    (∫ y in ball (0 : BallAxisSpace) r, ‖x-y‖⁻¹) =
      ∫ y in ball (0 : BallAxisSpace) r, ‖EuclideanSpace.single (0:Fin 3) ‖x‖-y‖⁻¹ := by
  let c := EuclideanSpace.single (0:Fin 3) ‖x‖
  let L := (ℝ ∙ (x-c))ᗮ.reflection
  have hcx : ‖x‖=‖c‖ := by simp [c]
  have hL : L x=c := Submodule.reflection_sub hcx
  let e := L.toHomeomorph.toMeasurableEquiv
  have hp : MeasurePreserving e volume volume := euclidean_isometry_volume L
  let f := (ball (0 : BallAxisSpace) r).indicator (fun y => ‖c-y‖⁻¹)
  have hfun (y) : f (e y) = (ball (0 : BallAxisSpace) r).indicator (fun z => ‖x-z‖⁻¹) y := by
    have he : e y=L y := rfl
    have hm : e y ∈ ball (0 : BallAxisSpace) r ↔ y ∈ ball (0 : BallAxisSpace) r := by
      rw [he,mem_ball_zero_iff,mem_ball_zero_iff,L.norm_map]
    by_cases hy : y ∈ ball (0 : BallAxisSpace) r
    · unfold f
      rw [Set.indicator_of_mem (hm.mpr hy),Set.indicator_of_mem hy,he,← hL,← map_sub,L.norm_map]
    · unfold f
      rw [Set.indicator_of_notMem (fun hz => hy (hm.mp hz)),Set.indicator_of_notMem hy]
  rw [← integral_indicator isOpen_ball.measurableSet,← integral_indicator isOpen_ball.measurableSet]
  change (∫ y, (ball (0 : BallAxisSpace) r).indicator (fun z => ‖x-z‖⁻¹) y) = ∫ y, f y
  simpa only [hfun] using hp.integral_comp' f

#print axioms coulombBall_integral_axis
end SignedTFIM

namespace SignedTFIM
open MeasureTheory Metric
open scoped BigOperators
abbrev AxisSpace := EuclideanSpace ℝ (Fin 3)
noncomputable def axisCoordinates : AxisSpace ≃ᵐ (ℝ × (Fin 2 → ℝ)) :=
  (EuclideanSpace.measurableEquiv (Fin 3)).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)

theorem axisCoordinates_volume : MeasurePreserving axisCoordinates volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
    (EuclideanSpace.volume_preserving_measurableEquiv _)

theorem axisCoordinates_apply (y : AxisSpace) :
    axisCoordinates y = (y 0, fun i : Fin 2 => y i.succ) := by
  rfl

theorem axisCoordinates_norm (y : AxisSpace) :
    ‖y‖^2 = (axisCoordinates y).1^2 + ∑ i, ((axisCoordinates y).2 i)^2 := by
  rw [axisCoordinates_apply,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
  simp only [Real.norm_eq_abs,sq_abs]

theorem axisCoordinates_kernel (a : ℝ) (y : AxisSpace) :
    ‖EuclideanSpace.single (0:Fin 3) a-y‖⁻¹ =
      (Real.sqrt ((a-(axisCoordinates y).1)^2+∑ i, ((axisCoordinates y).2 i)^2))⁻¹ := by
  rw [axisCoordinates_apply]
  have H : ‖EuclideanSpace.single (0:Fin 3) a-y‖^2 =
      (a-y 0)^2 + ∑ i : Fin 2, (y i.succ)^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
    simp [EuclideanSpace.single_apply,Real.norm_eq_abs,sq_abs,Pi.single_apply]
  rw [← H,Real.sqrt_sq (norm_nonneg _)]

/-- Exact product-coordinate and radial cross-section conversion for the
exterior ball. No use of a 3D harmonic mean-value theorem. -/
theorem coulombAxis_integral_product (a r : ℝ) (hr : 0≤r) :
    (∫ y in ball (0 : AxisSpace) r, ‖EuclideanSpace.single (0:Fin 3) a-y‖⁻¹) =
      ∫ p : ℝ × (Fin 2 → ℝ),
        (if p.1^2+(∑ i, (p.2 i)^2) < r^2 then
          (Real.sqrt ((a-p.1)^2+∑ i, (p.2 i)^2))⁻¹ else 0) := by
  let F := fun p : ℝ × (Fin 2 → ℝ) =>
    if p.1^2+(∑ i, (p.2 i)^2) < r^2 then (Real.sqrt ((a-p.1)^2+∑ i, (p.2 i)^2))⁻¹ else 0
  have hf (y : AxisSpace) : F (axisCoordinates y) =
    (ball (0 : AxisSpace) r).indicator (fun z => ‖EuclideanSpace.single (0:Fin 3) a-z‖⁻¹) y := by
    unfold F
    rw [← axisCoordinates_norm]
    have he : ‖y‖^2 < r^2 ↔ y ∈ ball (0 : AxisSpace) r := by
      rw [mem_ball_zero_iff]
      exact (sq_lt_sq₀ (norm_nonneg y) hr)
    by_cases h : y ∈ ball (0 : AxisSpace) r
    · rw [if_pos (he.mpr h),Set.indicator_of_mem h,axisCoordinates_kernel]
    · rw [if_neg (fun hb => h (he.mp hb)),Set.indicator_of_notMem h]
  rw [← integral_indicator isOpen_ball.measurableSet]
  simpa only [hf] using axisCoordinates_volume.integral_comp' F

#print axioms coulombAxis_integral_product
end SignedTFIM

namespace SignedTFIM
open MeasureTheory
open scoped BigOperators

noncomputable def axialBallIntegrand (a r : ℝ) (p : ℝ × (Fin 2 → ℝ)) : ℝ :=
  if p.1^2+(∑ i, (p.2 i)^2) < r^2 then
    (Real.sqrt ((a-p.1)^2+∑ i, (p.2 i)^2))⁻¹ else 0

theorem axialBallIntegrand_integrable (a r : ℝ) (hr : 0<r) (ha : r<a) :
    Integrable (axialBallIntegrand a r) := by
  let s : Set (ℝ × (Fin 2 → ℝ)) :=
    (Set.Icc (-r) r) ×ˢ (Set.pi Set.univ (fun _ => Set.Icc (-r) r))
  have hsc : IsCompact s :=
    isCompact_Icc.prod (isCompact_univ_pi (fun _ => isCompact_Icc))
  have hS : MeasurableSet s := hsc.measurableSet
  have hT : Integrable (s.indicator fun _ => (a-r)⁻¹) :=
    (integrableOn_const (μ:=volume) (s:=s) (C:=(a-r)⁻¹) hsc.measure_lt_top.ne).integrable_indicator hS
  apply hT.mono'
  · have hm (i : Fin 2) : Measurable (fun p : ℝ × (Fin 2 → ℝ) => p.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    have hf : Measurable (fun p : ℝ × (Fin 2 → ℝ) => p.1^2+(∑ i, (p.2 i)^2)) := by fun_prop
    have hg : Measurable (fun p : ℝ × (Fin 2 → ℝ) =>
      (Real.sqrt ((a-p.1)^2+∑ i, (p.2 i)^2))⁻¹) := by fun_prop
    exact (hg.ite (measurableSet_lt hf measurable_const) measurable_const).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro p
    unfold axialBallIntegrand
    split
    · rename_i hp
      have hSum : 0 ≤ ∑ i, (p.2 i)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have hx : |p.1| < r := by
        apply (sq_lt_sq₀ (abs_nonneg _) hr.le).mp
        rw [sq_abs]
        linarith
      have hpi (i : Fin 2) : |p.2 i|<r := by
        apply (sq_lt_sq₀ (abs_nonneg _) hr.le).mp
        rw [sq_abs]
        have hh := Finset.single_le_sum (s:=Finset.univ) (f:=fun j : Fin 2 => (p.2 j)^2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        linarith [sq_nonneg p.1]
      have hm : p ∈ s := by
        change p.1 ∈ Set.Icc (-r) r ∧ p.2 ∈ Set.pi Set.univ (fun _ => Set.Icc (-r) r)
        exact ⟨⟨(abs_lt.mp hx).1.le,(abs_lt.mp hx).2.le⟩,
          fun i _ => ⟨(abs_lt.mp (hpi i)).1.le,(abs_lt.mp (hpi i)).2.le⟩⟩
      have hq : a-r ≤ Real.sqrt ((a-p.1)^2+∑ i, (p.2 i)^2) := by
        calc
          _ ≤ a-p.1 := by linarith [(abs_lt.mp hx).2]
          _ = Real.sqrt ((a-p.1)^2) := (Real.sqrt_sq (by linarith [(abs_lt.mp hx).2])).symm
          _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right hSum)
      rw [Set.indicator_of_mem hm,Real.norm_of_nonneg (by positivity)]
      exact (inv_le_inv₀ ((sub_pos.mpr ha).trans_le hq) (sub_pos.mpr ha)).mpr hq
    · by_cases hs : p ∈ s
      · rw [Set.indicator_of_mem hs,_root_.norm_zero]; exact inv_nonneg.mpr (sub_nonneg.mpr ha.le)
      · rw [Set.indicator_of_notMem hs,_root_.norm_zero]

theorem axialBallIntegrand_slices (a r : ℝ) (hr : 0<r) (ha : r<a) :
    (∫ p : ℝ × (Fin 2 → ℝ), axialBallIntegrand a r p) =
      ∫ t in -r..r, (∫ z : Fin 2 → ℝ,
        if (∑ i,(z i)^2) < r^2-t^2 then
          (Real.sqrt ((a-t)^2+∑ i,(z i)^2))⁻¹ else 0) := by
  have h := axialBallIntegrand_integrable a r hr ha
  change (∫ p : ℝ × (Fin 2 → ℝ), axialBallIntegrand a r p ∂(volume.prod volume)) = _
  rw [integral_prod _ h,intervalIntegral.integral_of_le (by linarith)]
  rw [← integral_Icc_eq_integral_Ioc]
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  by_cases ht : t ∈ Set.Icc (-r) r
  · rw [Set.indicator_of_mem ht]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro z
    unfold axialBallIntegrand
    have hI : (t^2+∑ i,(z i)^2 < r^2) ↔ (∑ i,(z i)^2 < r^2-t^2) := by constructor <;> intro hh <;> linarith [hh]
    simp only [hI]
  · rw [Set.indicator_of_notMem ht]
    apply integral_eq_zero_of_ae
    apply Filter.Eventually.of_forall
    intro z
    unfold axialBallIntegrand
    apply if_neg
    intro hz
    have hsum : 0 ≤ ∑ i, (z i)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hh : |t| < r := by
      apply (sq_lt_sq₀ (abs_nonneg _) hr.le).mp
      rw [sq_abs]
      linarith
    exact ht ⟨(abs_lt.mp hh).1.le,(abs_lt.mp hh).2.le⟩

#print axioms axialBallIntegrand_slices
end SignedTFIM

namespace SignedTFIM
open MeasureTheory Metric Set
open scoped BigOperators

theorem coulombAxis_slice_radial (a r t : ℝ) (ha : r<a) (hr : 0<r) (ht : t ∈ Icc (-r) r) :
    (∫ z : Fin 2 → ℝ, if (∑ i,(z i)^2) < r^2-t^2 then
        (Real.sqrt ((a-t)^2+∑ i,(z i)^2))⁻¹ else 0) =
      (2*radialDiskUnitArea)*(Real.sqrt (a^2+r^2-2*a*t)-(a-t)) := by
  let ρ := Real.sqrt (r^2-t^2)
  have hN : 0≤r^2-t^2 := by
    have h1 := abs_le.mpr ht
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at hsq
    linarith
  have hρ : ρ^2=r^2-t^2 := Real.sq_sqrt hN
  have hρ0 : 0≤ρ := Real.sqrt_nonneg _
  have ht' : 0<a-t := sub_pos.mpr (ht.2.trans_lt ha)
  rw [← (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)).integral_comp']
  have hf (z : RadialDisk) :
      (if (∑ i,(z i)^2) < r^2-t^2 then
        (Real.sqrt ((a-t)^2+∑ i,(z i)^2))⁻¹ else 0) =
      (ball 0 ρ).indicator (fun y : RadialDisk => (Real.sqrt ((a-t)^2+‖y‖^2))⁻¹) z := by
    have hh : (∑ i,(z i)^2)=‖z‖^2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs,sq_abs]
    rw [hh,← hρ]
    have he : ‖z‖^2<ρ^2 ↔ z∈ball (0:RadialDisk) ρ := by
      rw [mem_ball_zero_iff]
      exact sq_lt_sq₀ (norm_nonneg _) hρ0
    by_cases hz : z∈ball (0:RadialDisk) ρ
    · rw [if_pos (he.mpr hz),indicator_of_mem hz]
    · rw [if_neg (fun h => hz (he.mp h)),indicator_of_notMem hz]
  change (∫ z : RadialDisk, if (∑ i,(z i)^2) < r^2-t^2 then
        (Real.sqrt ((a-t)^2+∑ i,(z i)^2))⁻¹ else 0) = _
  simp_rw [hf]
  rw [integral_indicator isOpen_ball.measurableSet,radialDisk_open_integral ρ hρ0 ht',hρ,
    show (a-t)^2+(r^2-t^2)=a^2+r^2-2*a*t by ring]

theorem uniformBall_exterior_coulomb_integral (x : BallAxisSpace) (r : ℝ) (hr : 0<r) (hxr : r<‖x‖) :
    (∫ y in ball (0 : BallAxisSpace) r, ‖x-y‖⁻¹) =
      (4*radialDiskUnitArea*r^3)/(3*‖x‖) := by
  rw [coulombBall_integral_axis,coulombAxis_integral_product ‖x‖ r hr.le]
  change (∫ p : ℝ × (Fin 2 → ℝ), axialBallIntegrand ‖x‖ r p) = _
  rw [axialBallIntegrand_slices ‖x‖ r hr hxr]
  have hI : (∫ t in -r..r, (∫ z : Fin 2 → ℝ, if (∑ i,(z i)^2) < r^2-t^2 then
      (Real.sqrt ((‖x‖-t)^2+∑ i,(z i)^2))⁻¹ else 0)) =
      ∫ t in -r..r, (2*radialDiskUnitArea)*(Real.sqrt (‖x‖^2+r^2-2*‖x‖*t)-(‖x‖-t)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    exact coulombAxis_slice_radial ‖x‖ r t hxr hr ht
  rw [hI,intervalIntegral.integral_const_mul,coulombBall_axial_integral ‖x‖ r hr hxr]
  ring

#print axioms uniformBall_exterior_coulomb_integral
end SignedTFIM

namespace SignedTFIM
open MeasureTheory Metric Set Filter
open scoped Topology

theorem uniformBall_exterior_coulomb_integrable (x : BallAxisSpace) (r : ℝ)
    (hxr : r<‖x‖) :
    IntegrableOn (fun y : BallAxisSpace => ‖x-y‖⁻¹) (ball 0 r) := by
  have hcont : ContinuousOn (fun y : BallAxisSpace => ‖x-y‖⁻¹) (closedBall 0 r) := by
    apply (continuous_const.sub continuous_id).norm.continuousOn.inv₀
    intro y hy
    have h : ‖y‖ ≤ r := mem_closedBall_zero_iff.mp hy
    have hp : 0 < ‖x-y‖ := by linarith [norm_sub_norm_le x y]
    exact hp.ne'
  have hi : IntegrableOn (fun y : BallAxisSpace => ‖x-y‖⁻¹) (closedBall 0 r) :=
    ContinuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall 0 r) hcont
  exact hi.mono_set ball_subset_closedBall

theorem uniformBall_coulomb_bounds (x : BallAxisSpace) (r : ℝ) (hr : 0<r) (hxr : r<‖x‖) :
    volume.real (ball (0:BallAxisSpace) r)/(‖x‖+r) ≤
      (∫ y in ball (0:BallAxisSpace) r, ‖x-y‖⁻¹) ∧
    (∫ y in ball (0:BallAxisSpace) r, ‖x-y‖⁻¹) ≤ volume.real (ball (0:BallAxisSpace) r)/(‖x‖-r) := by
  have hI := uniformBall_exterior_coulomb_integrable x r hxr
  have hc (C : ℝ) : IntegrableOn (fun _ : BallAxisSpace => C) (ball 0 r) :=
    integrableOn_const measure_ball_lt_top.ne
  constructor
  · calc
      _ = ∫ _ in ball (0:BallAxisSpace) r, (‖x‖+r)⁻¹ := by
        rw [setIntegral_const,smul_eq_mul,div_eq_mul_inv]
      _ ≤ _ := setIntegral_mono_on (hc _) hI isOpen_ball.measurableSet (fun y hy => by
        have h : ‖y‖ < r := mem_ball_zero_iff.mp hy
        have h1 : ‖x-y‖≤‖x‖+r := (norm_sub_le _ _).trans (add_le_add_left h.le _)
        have h2 : 0 < ‖x-y‖ := by linarith [norm_sub_norm_le x y]
        exact (inv_le_inv₀ (by positivity) h2).mpr h1)
  · calc
      _ ≤ ∫ _ in ball (0:BallAxisSpace) r, (‖x‖-r)⁻¹ :=
        setIntegral_mono_on hI (hc _) isOpen_ball.measurableSet (fun y hy => by
          have h : ‖y‖ < r := mem_ball_zero_iff.mp hy
          have h1 : ‖x‖-r≤‖x-y‖ := by linarith [norm_sub_norm_le x y]
          exact (inv_le_inv₀ ((sub_pos.mpr hxr).trans_le h1) (sub_pos.mpr hxr)).mpr h1)
      _ = _ := by rw [setIntegral_const,smul_eq_mul,div_eq_mul_inv]

theorem uniformBall_area_volume_coherence (r : ℝ) (hr : 0<r) :
    volume.real (ball (0:BallAxisSpace) r) = 4*radialDiskUnitArea*r^3/3 := by
  let C := 4*radialDiskUnitArea*r^3/3
  let V := volume.real (ball (0:BallAxisSpace) r)
  have hBoth (a : ℝ) (ha : r<a) : V≤C+C*r/a ∧ C≤V+C*r/a := by
    let x := EuclideanSpace.single (0:Fin 3) a
    have hap : 0<a := hr.trans ha
    have hn : ‖x‖=a := by simp [x,abs_of_pos hap]
    have hh := uniformBall_coulomb_bounds x r hr (by simpa [hn] using ha)
    rw [uniformBall_exterior_coulomb_integral x r hr (by simpa [hn] using ha),hn] at hh
    have hc : 4*radialDiskUnitArea*r^3/(3*a)=C/a := by unfold C; ring
    rw [hc] at hh
    change V/(a+r)≤C/a ∧ C/a≤V/(a-r) at hh
    have h0 := (div_le_div_iff₀ (show 0<a+r by positivity) hap).mp hh.1
    have h1 := (div_le_div_iff₀ hap (sub_pos.mpr ha)).mp hh.2
    constructor
    · calc
        V ≤ C*(a+r)/a := (le_div_iff₀ hap).mpr h0
        _ = C+C*r/a := by field_simp [hap.ne'] <;> ring
    · have hh : C*(a-r)/a ≤ V := (div_le_iff₀ hap).mpr h1
      calc
        C = C*(a-r)/a+C*r/a := by field_simp [hap.ne'] <;> ring
        _ ≤ V+C*r/a := add_le_add_right hh _
  have hsmall : Tendsto (fun a : ℝ => C*r/a) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using tendsto_inv_atTop_zero.const_mul (C*r)
  have hleft : ∀ᶠ a : ℝ in atTop, V≤C+C*r/a := (eventually_gt_atTop r).mono (fun a ha => (hBoth a ha).1)
  have hright : ∀ᶠ a : ℝ in atTop, C≤V+C*r/a := (eventually_gt_atTop r).mono (fun a ha => (hBoth a ha).2)
  have hTC : Tendsto (fun a : ℝ => C+C*r/a) atTop (𝓝 C) := by simpa using hsmall.const_add C
  have hTV : Tendsto (fun a : ℝ => V+C*r/a) atTop (𝓝 V) := by simpa using hsmall.const_add V
  exact le_antisymm (ge_of_tendsto hTC hleft) (ge_of_tendsto hTV hright)

theorem uniformBall_exterior_coulomb_mean (x : BallAxisSpace) (r : ℝ) (hr : 0<r) (hxr : r<‖x‖) :
    (∫ y in ball (0:BallAxisSpace) r, ‖x-y‖⁻¹) = volume.real (ball (0:BallAxisSpace) r)/‖x‖ := by
  rw [uniformBall_exterior_coulomb_integral x r hr hxr,uniformBall_area_volume_coherence r hr]
  ring

theorem uniformBall_double_coulomb_mean (x : BallAxisSpace) (r : ℝ) (hr : 0<r) (hx : 2*r<‖x‖) :
    (∫ y in ball (0:BallAxisSpace) r,
      ∫ z in ball (0:BallAxisSpace) r, ‖(x-y)-z‖⁻¹) =
      (volume.real (ball (0:BallAxisSpace) r))^2/‖x‖ := by
  let V := volume.real (ball (0:BallAxisSpace) r)
  calc
    _ = ∫ y in ball (0:BallAxisSpace) r, V*‖x-y‖⁻¹ := by
      apply setIntegral_congr_fun isOpen_ball.measurableSet
      intro y hy
      have hy' : ‖y‖<r := mem_ball_zero_iff.mp hy
      have hyx : r<‖x-y‖ := by linarith [norm_sub_norm_le x y]
      change (∫ z in ball (0:BallAxisSpace) r, ‖(x-y)-z‖⁻¹) = V*‖x-y‖⁻¹
      unfold V
      rw [uniformBall_exterior_coulomb_mean (x-y) r hr hyx,div_eq_mul_inv]
    _ = _ := by
      rw [integral_const_mul]
      have hxr : r<‖x‖ := by linarith
      rw [uniformBall_exterior_coulomb_mean x r hr hxr]
      unfold V
      ring

#print axioms uniformBall_double_coulomb_mean
end SignedTFIM

namespace SignedTFIM
open scoped RealInnerProductSpace Topology
abbrev PointDipoleSpace := EuclideanSpace ℝ (Fin 3)

theorem pointDipole_norm_along (x u : PointDipoleSpace) (hx : x≠0) :
    HasDerivAt (fun t : ℝ => ‖x+t • u‖) (⟪x,u⟫/‖x‖) 0 := by
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h : HasDerivAt (fun t : ℝ => x+t • u) u 0 := by
    simpa only [one_smul,zero_add] using HasDerivAt.add (hasDerivAt_const (0:ℝ) x) ((hasDerivAt_id (0:ℝ)).smul_const u)
  have hn := h.norm_sq
  have hh := hn.sqrt (show ‖x+(0:ℝ) • u‖^2 ≠ 0 by simpa using pow_ne_zero 2 hp.ne')
  simp only [zero_smul,add_zero,Real.sqrt_sq (norm_nonneg _)] at hh
  convert hh using 1
  field_simp [hp.ne']
  <;> ring

theorem pointCoulomb_first (x u : PointDipoleSpace) (hx : x≠0) :
    deriv (fun t : ℝ => ‖x+t • u‖⁻¹) 0 = -⟪x,u⟫/‖x‖^3 := by
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h := (pointDipole_norm_along x u hx).fun_inv (by simpa using hp.ne')
  rw [h.deriv]
  simp only [zero_smul,add_zero]
  field_simp [hp.ne']
  <;> ring

theorem pointCoulomb_second_explicit (x u v : PointDipoleSpace) (hx : x≠0) :
    deriv (fun t : ℝ => -⟪x+t • v,u⟫/‖x+t • v‖^3) 0 =
      3*⟪x,u⟫*⟪x,v⟫/‖x‖^5 - ⟪v,u⟫/‖x‖^3 := by
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa only [one_smul,zero_add] using HasDerivAt.add (hasDerivAt_const (0:ℝ) x) ((hasDerivAt_id (0:ℝ)).smul_const v)
  have hl : HasDerivAt (fun t : ℝ => ⟪x+t • v,u⟫) ⟪v,u⟫ 0 := by
    simpa only [inner_zero_right,add_zero,zero_add] using h.inner ℝ (hasDerivAt_const (0:ℝ) u)
  have hn := (pointDipole_norm_along x v hx).pow 3
  have hn0 : ‖x+(0:ℝ) • v‖^3 ≠ 0 := by simpa using pow_ne_zero 3 hp.ne'
  change deriv ((-fun t : ℝ => ⟪x+t • v,u⟫) / (fun t : ℝ => ‖x+t • v‖)^3) 0 = _
  rw [(hl.neg.div hn hn0).deriv]
  simp only [zero_smul,add_zero,Pi.neg_apply]
  norm_num
  field_simp [hp.ne']
  <;> ring

/-- Mixed second directional derivative of the actual unsmoothed 3D Coulomb potential. -/
theorem pointCoulomb_hessian (x u v : PointDipoleSpace) (hx : x≠0) :
    deriv (fun t : ℝ => deriv (fun s : ℝ => ‖(x+t • v)+s • u‖⁻¹) 0) 0 =
      3*⟪x,u⟫*⟪x,v⟫/‖x‖^5 - ⟪v,u⟫/‖x‖^3 := by
  have hC : Continuous (fun t : ℝ => x+t • v) := by fun_prop
  have hN : { t : ℝ | x+t • v ≠ 0 } ∈ nhds 0 :=
    (isOpen_ne.preimage hC).mem_nhds (by simpa using hx)
  have he : (fun t : ℝ => deriv (fun s : ℝ => ‖(x+t • v)+s • u‖⁻¹) 0) =ᶠ[nhds 0]
      (fun t : ℝ => -⟪x+t • v,u⟫/‖x+t • v‖^3) :=
    Filter.Eventually.mono hN (fun t ht => pointCoulomb_first (x+t • v) u ht)
  rw [he.deriv_eq]
  exact pointCoulomb_second_explicit x u v hx

#print axioms pointCoulomb_hessian

theorem pointCoulomb_hessian_trace (x : PointDipoleSpace) (hx : x≠0) :
    (∑ i : Fin 3,
      deriv (fun t : ℝ => deriv (fun s : ℝ =>
        ‖(x+t • EuclideanSpace.single i 1)+s • EuclideanSpace.single i 1‖⁻¹) 0) 0) = 0 := by
  simp_rw [pointCoulomb_hessian _ _ _ hx]
  have he (i : Fin 3) : ⟪x,EuclideanSpace.single i 1⟫ = x i := by
    rw [real_inner_comm,EuclideanSpace.inner_single_left]
    simp
  have he' (i : Fin 3) : ⟪EuclideanSpace.single i (1:ℝ),EuclideanSpace.single i 1⟫ = (1:ℝ) := by
    rw [EuclideanSpace.inner_single_left]
    simp
  simp_rw [he,he',Finset.sum_sub_distrib,← Finset.sum_div]
  simp_rw [show ∀ i : Fin 3, 3*x i*x i = 3*(x i)^2 by intro; ring,← Finset.mul_sum]
  have hn : (∑ i : Fin 3, (x i)^2) = ‖x‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs]
  rw [hn]
  norm_num [Finset.sum_const]
  field_simp [norm_ne_zero_iff.mpr hx]
  <;> ring

theorem pointCoulomb_hessian_abs (x u v : PointDipoleSpace) (hx : x≠0) :
    |deriv (fun t : ℝ => deriv (fun s : ℝ => ‖(x+t • v)+s • u‖⁻¹) 0) 0| ≤
      4*(‖u‖*‖v‖)/‖x‖^3 := by
  have hn : 0<‖x‖ := norm_pos_iff.mpr hx
  rw [pointCoulomb_hessian _ _ _ hx]
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_neg]
  simp only [abs_div,abs_mul,abs_of_nonneg (show (0:ℝ)≤3 by norm_num),abs_pow,abs_norm]
  have hU := abs_real_inner_le_norm x u
  have hV := abs_real_inner_le_norm x v
  have hUV := abs_real_inner_le_norm v u
  have h1 : 3*|⟪x,u⟫| * |⟪x,v⟫| / ‖x‖^5 ≤
      3*(‖u‖*‖v‖)/‖x‖^3 := by
    calc
      _ ≤ 3*(‖x‖*‖u‖)*(‖x‖*‖v‖)/‖x‖^5 := by gcongr
      _ = _ := by field_simp [hn.ne'] <;> ring
  have h2 : |⟪v,u⟫|/‖x‖^3 ≤ (‖u‖*‖v‖)/‖x‖^3 :=
    div_le_div_of_nonneg_right (by simpa only [mul_comm] using hUV) (by positivity)
  exact (add_le_add h1 h2).trans_eq (by ring)

#print axioms pointCoulomb_hessian_trace
#print axioms pointCoulomb_hessian_abs

theorem separatedDipoleBalls_distance (R : ℝ) (hR : 0<R)
    (a b x y : PointDipoleSpace) (hSep : R≤‖a-b‖)
    (hx : ‖x‖<R/3) (hy : ‖y‖<R/3) :
    R/3<‖(a+x)-(b+y)‖ := by
  have h := norm_add_le (((a+x)-(b+y))+y) (-x)
  have h' := norm_add_le ((a+x)-(b+y)) y
  rw [show (((a+x)-(b+y))+y)+(-x)=a-b by abel,_root_.norm_neg] at h
  linarith

/-- Actual point Hessian uniformly dominated on the product of two disjoint
smearing balls, at the exact radius R/3 used in the paper. -/
theorem separatedDipoleBalls_hessian_bound (R : ℝ) (hR : 0<R)
    (a b x y u v : PointDipoleSpace) (hSep : R≤‖a-b‖)
    (hx : ‖x‖<R/3) (hy : ‖y‖<R/3) :
    |deriv (fun t : ℝ => deriv (fun s : ℝ =>
      ‖(((a+x)-(b+y))+t • v)+s • u‖⁻¹) 0) 0| ≤
      4*(‖u‖*‖v‖)/(R/3)^3 := by
  let z := (a+x)-(b+y)
  have hdist : R/3<‖z‖ := separatedDipoleBalls_distance R hR a b x y hSep hx hy
  have hz : z≠0 := norm_pos_iff.mp (lt_trans (show 0<R/3 by positivity) hdist)
  change |deriv (fun t : ℝ => deriv (fun s : ℝ => ‖(z+t • v)+s • u‖⁻¹) 0) 0| ≤ _
  refine (pointCoulomb_hessian_abs z u v hz).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) hdist.le _)

#print axioms separatedDipoleBalls_hessian_bound
end SignedTFIM

namespace SignedTFIM
open MeasureTheory Metric Filter
open scoped Topology RealInnerProductSpace
noncomputable def doubleBallPotential (r : ℝ) (x : BallAxisSpace) : ℝ :=
  ∫ y in ball (0:BallAxisSpace) r, ∫ z in ball (0:BallAxisSpace) r, ‖(x-y)-z‖⁻¹

/-- The mixed Hessian of the actual double-smeared scalar potential is the
point-dipole kernel times the two ball volumes on the separated region. -/
theorem uniformBall_double_hessian (x u v : BallAxisSpace) (r : ℝ)
    (hr : 0<r) (hx : 2*r<‖x‖) :
    deriv (fun t : ℝ => deriv (fun s : ℝ => doubleBallPotential r ((x+t • v)+s • u)) 0) 0 =
      (volume.real (ball (0:BallAxisSpace) r))^2 *
        (3*⟪x,u⟫*⟪x,v⟫/‖x‖^5-⟪v,u⟫/‖x‖^3) := by
  let C := (volume.real (ball (0:BallAxisSpace) r))^2
  have ht : {t : ℝ | 2*r<‖x+t • v‖} ∈ nhds 0 := by
    have hC : Continuous (fun t : ℝ => ‖x+t • v‖) := by fun_prop
    exact (isOpen_lt continuous_const hC).mem_nhds (by simpa using hx)
  have hE : (fun t : ℝ => deriv (fun s : ℝ => doubleBallPotential r ((x+t • v)+s • u)) 0)
      =ᶠ[nhds 0] (fun t : ℝ => C*deriv (fun s : ℝ => ‖(x+t • v)+s • u‖⁻¹) 0) := by
    filter_upwards [ht] with t ht'
    have hC : Continuous (fun s : ℝ => ‖(x+t • v)+s • u‖) := by fun_prop
    have hs : {s : ℝ | 2*r<‖(x+t • v)+s • u‖} ∈ nhds 0 :=
      (isOpen_lt continuous_const hC).mem_nhds (by simpa using ht')
    have hFs : (fun s : ℝ => doubleBallPotential r ((x+t • v)+s • u)) =ᶠ[nhds 0]
        (fun s : ℝ => C*‖(x+t • v)+s • u‖⁻¹) := by
      filter_upwards [hs] with s hs'
      unfold doubleBallPotential C
      rw [uniformBall_double_coulomb_mean _ r hr hs',div_eq_mul_inv]
    rw [hFs.deriv_eq,deriv_const_mul_field]
  rw [hE.deriv_eq,deriv_const_mul_field,pointCoulomb_hessian x u v
    (norm_pos_iff.mp (lt_trans (show 0<2*r by positivity) hx))]

#print axioms uniformBall_double_hessian
end SignedTFIM
