import BornInfeldVariationalThreshold
import Mathlib.Analysis.Calculus.Deriv.Slope

open MeasureTheory Set Filter
noncomputable section
namespace BornInfeldAtomicCaps
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A positive actual left derivative at the critical scaling point yields
a strictly smaller energy with scale t<1 (and t>0). -/
theorem positive_left_scaling_derivative {F : ℝ → ℝ} {Q b : ℝ}
    (hb : b<Q) (hD : HasDerivWithinAt F (2*(Q-b)) (Iio 1) 1) :
    ∃ t : ℝ, 0<t ∧ t<1 ∧ F t<F 1 := by
  have h := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (1:ℝ) ∉ Iio 1)).1 hD
  have hp : ∀ᶠ t in nhdsWithin (1:ℝ) (Iio 1), 0<slope F 1 t :=
    h.eventually (Ioi_mem_nhds (by linarith : 0<2*(Q-b)))
  have ht : ∀ᶠ t in nhdsWithin (1:ℝ) (Iio 1), 0<t :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0:ℝ)<1))
  haveI : (nhdsWithin (1:ℝ) (Iio 1)).NeBot := nhdsWithin_Iio_neBot le_rfl
  obtain ⟨t, hs, hpos, hlt⟩ := (hp.and (ht.and eventually_mem_nhdsWithin)).exists
  have hlt' : t<1 := hlt
  rw [slope_def_field] at hs
  refine ⟨t,hpos,hlt',?_⟩
  by_contra! hh
  exact (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh) (by linarith))) hs

/-- Eq. (convexity-defect), exact identity for actual Born--Infeld
kinetic function, tilt and displacement. -/
theorem actual_mollifier_defect_identity (p q : E) (hq : ‖q‖<1) :
    kinetic p-kinetic q-inner ℝ (displacement q) (p-q) =
      (Real.sqrt (1-‖q‖^2))⁻¹-inner ℝ (displacement q) p-
        Real.sqrt (1-‖p‖^2) := by
  have hqs : 0<1-‖q‖^2 := by nlinarith [norm_nonneg q]
  have hs := Real.sqrt_pos.2 hqs
  have hs2 := Real.sq_sqrt hqs.le
  unfold kinetic displacement
  rw [inner_sub_right,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  field_simp [hs.ne']
  nlinarith

/-- Exact norm bound |Dq|≤wq away from the light set. -/
theorem displacement_tilt_bound (q : E) (hq : ‖q‖<1) :
    ‖displacement q‖≤(Real.sqrt (1-‖q‖^2))⁻¹ := by
  have hqs : 0<1-‖q‖^2 := by nlinarith [norm_nonneg q]
  have hs := inv_pos.mpr (Real.sqrt_pos.2 hqs)
  unfold displacement
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs]
  simpa using mul_le_mul_of_nonneg_left hq.le hs.le

/-- The off-segment lower bound B_j ≥ δ w_j -1 of the mollifier argument. -/
theorem off_axis_defect_lower (p q : E) (δ : ℝ)
    (hq : ‖q‖<1) (hp : ‖p‖≤1-δ) :
    δ*(Real.sqrt (1-‖q‖^2))⁻¹-1 ≤
      kinetic p-kinetic q-inner ℝ (displacement q) (p-q) := by
  rw [actual_mollifier_defect_identity p q hq]
  have h1 := real_inner_le_norm (displacement q) p
  have h2 := displacement_tilt_bound q hq
  have hqs : 0<1-‖q‖^2 := by nlinarith [norm_nonneg q]
  have hs := inv_pos.mpr (Real.sqrt_pos.2 hqs)
  have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg p)
  have h4 := mul_le_mul_of_nonneg_left hp hs.le
  have h5 : Real.sqrt (1-‖p‖^2)≤1 := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · norm_num
    · nlinarith
  linarith

/-- Equality in the norm domination and axial scalar component forces
alignment of the defect in the unit axial direction. -/
theorem axial_defect_alignment (e D : E) (W : ℝ)
    (hW : 0≤W) (he : ‖e‖=1) (hD : ‖D‖≤W) (h : inner ℝ e D=W) :
    D=W • e := by
  have hn : ‖D-W • e‖^2≤0 := by
    rw [norm_sub_sq_real, inner_smul_right,real_inner_comm e D,h,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg hW,he]
    nlinarith [norm_nonneg D]
  have hz : ‖D-W • e‖=0 := by nlinarith [norm_nonneg (D-W • e)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

/-- A linear small-ball mass bound excludes every singleton atom, including
the two tips, for a genuine locally finite measure. -/
theorem no_atom_of_linear_ball_growth {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (x : X) (C : ℝ) (hC : 0≤C)
    (hGrowth : ∀ r : ℝ, 0<r → r<1 → μ (Metric.ball x r)≤ENNReal.ofReal (C*r)) :
    μ {x}=0 := by
  have hsmall (r : ℝ) (hr : 0<r) (hr1 : r<1) :
      μ {x}≤ENNReal.ofReal (C*r) := by
    apply (measure_mono ?_).trans (hGrowth r hr hr1)
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    simpa only [Metric.mem_ball,dist_self] using hr
  have hfin : μ {x}≠⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (hsmall (1/2) (by norm_num) (by norm_num))
  by_contra hn
  have hmass : 0<(μ {x}).toReal := ENNReal.toReal_pos hn hfin
  let r := min (1/2:ℝ) ((μ {x}).toReal/(2*(C+1)))
  have hr : 0<r := lt_min (by norm_num) (div_pos hmass (by linarith))
  have hr1 : r<1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hr2 : r≤(μ {x}).toReal/(2*(C+1)) := min_le_right _ _
  have hmul := (le_div_iff₀ (by linarith : 0<2*(C+1))).mp hr2
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsmall r hr hr1)
  rw [ENNReal.toReal_ofReal (mul_nonneg hC hr.le)] at hh
  nlinarith

#print axioms positive_left_scaling_derivative
#print axioms actual_mollifier_defect_identity
#print axioms displacement_tilt_bound
#print axioms off_axis_defect_lower
#print axioms axial_defect_alignment
#print axioms no_atom_of_linear_ball_growth
end BornInfeldAtomicCaps

