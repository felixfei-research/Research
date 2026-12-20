import FermionicReservoir.GridSlopes
import FermionicReservoir.ScalarLocalPrimitive

/-!
# Actual cosine grid line as a locally integrable derivative plus base value

The only breakpoints of the genuine window are ±1. Its already checked
derivative away from those two points gives the primitive across every
interval by elementary endpoint-aware FTC, including intervals crossing
the corners. Thus the actual lattice factor, not an assumed smoothing, has
the explicit affine-coordinate derivative primitive required to multiply
a recovered weak-H¹ line.
-/

open Set MeasureTheory Filter
open scoped BigOperators

namespace FermionicReservoir

theorem cosineWindowSlope_measurable : Measurable cosineWindowSlope := by
  unfold cosineWindowSlope
  exact Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const)
    (measurable_const.mul (Real.continuous_sin.measurable.comp (measurable_const.mul measurable_id)))
    measurable_const

theorem cosineWindowSlope_abs_le (t : ℝ) : |cosineWindowSlope t| ≤ Real.pi/2 := by
  unfold cosineWindowSlope
  split_ifs
  · rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ Real.pi/2)]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)).trans_eq (mul_one _)
  · rw [abs_zero]
    positivity

private theorem cosineWindowSlope_intervalIntegrable (l r : ℝ) :
    IntervalIntegrable cosineWindowSlope volume l r := by
  rw [intervalIntegrable_iff]
  have hC : IntegrableOn (fun _ : ℝ => Real.pi/2) (uIcc l r) volume :=
    integrableOn_const isCompact_uIcc.measure_lt_top.ne
  refine (hC.mono_set uIoc_subset_uIcc).mono' cosineWindowSlope_measurable.aestronglyMeasurable ?_
  exact Eventually.of_forall (fun t => by
    simpa only [Real.norm_eq_abs] using cosineWindowSlope_abs_le t)

private theorem cosineWindowSlope_ftc_between_breaks {l r : ℝ} (hlr : l ≤ r)
    (hNo : ∀ t ∈ Ioo l r, |t| ≠ 1) :
    (∫ t in l..r, cosineWindowSlope t) = cosineWindow r - cosineWindow l :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlr cosineWindow_continuous.continuousOn
    (fun t ht => cosineWindow_hasDerivAt (hNo t ht)) (cosineWindowSlope_intervalIntegrable l r)

private theorem cosineWindowSlope_ftc_inner {l r : ℝ} (hlr : l ≤ r)
    (hl : -1 ≤ l) (hr : r ≤ 1) :
    (∫ t in l..r, cosineWindowSlope t) = cosineWindow r - cosineWindow l :=
  cosineWindowSlope_ftc_between_breaks hlr (fun t ht =>
    (abs_lt.mpr ⟨hl.trans_lt ht.1, ht.2.trans_le hr⟩).ne)

private theorem cosineWindowSlope_ftc_right {l r : ℝ} (hlr : l ≤ r) (hl : 1 ≤ l) :
    (∫ t in l..r, cosineWindowSlope t) = cosineWindow r - cosineWindow l := by
  apply cosineWindowSlope_ftc_between_breaks hlr
  intro t ht
  have h₁ : 1 < t := hl.trans_lt ht.1
  exact ((lt_of_lt_of_le h₁ (le_abs_self t)).ne).symm

private theorem cosineWindowSlope_ftc_left {l r : ℝ} (hlr : l ≤ r) (hr : r ≤ -1) :
    (∫ t in l..r, cosineWindowSlope t) = cosineWindow r - cosineWindow l := by
  apply cosineWindowSlope_ftc_between_breaks hlr
  intro t ht
  have h₁ : t < -1 := ht.2.trans_le hr
  have h₂ : 1 < -t := by linarith
  exact ((lt_of_lt_of_le h₂ (neg_le_abs t)).ne).symm

theorem cosineWindow_eq_primitive (t : ℝ) :
    cosineWindow t = cosineWindow 0 + ∫ r in (0:ℝ)..t, cosineWindowSlope r := by
  by_cases ht : 0 ≤ t
  · by_cases h1 : t ≤ 1
    · linarith only [cosineWindowSlope_ftc_inner ht (by norm_num : (-1:ℝ)≤0) h1]
    · have h1t : (1:ℝ) ≤ t := le_of_not_ge h1
      linarith only [cosineWindowSlope_ftc_inner (by norm_num : (0:ℝ)≤1)
          (by norm_num : (-1:ℝ)≤0) (le_refl (1:ℝ)),
        cosineWindowSlope_ftc_right h1t (le_refl (1:ℝ)),
        intervalIntegral.integral_add_adjacent_intervals
          (cosineWindowSlope_intervalIntegrable (0:ℝ) 1) (cosineWindowSlope_intervalIntegrable 1 t)]
  · rw [intervalIntegral.integral_symm (f := cosineWindowSlope) t (0:ℝ)]
    by_cases h1 : -1 ≤ t
    · linarith only [cosineWindowSlope_ftc_inner (le_of_not_ge ht) h1 (by norm_num : (0:ℝ)≤1)]
    · have ht1 : t ≤ -1 := le_of_not_ge h1
      linarith only [cosineWindowSlope_ftc_left ht1 (le_refl (-1:ℝ)),
        cosineWindowSlope_ftc_inner (by norm_num : (-1:ℝ)≤0) (le_refl (-1:ℝ))
          (by norm_num : (0:ℝ)≤1),
        intervalIntegral.integral_add_adjacent_intervals
          (cosineWindowSlope_intervalIntegrable t (-1)) (cosineWindowSlope_intervalIntegrable (-1) 0)]

theorem cosineWindowSlope_integral_eq_diff (l r : ℝ) :
    (∫ t in l..r, cosineWindowSlope t) = cosineWindow r - cosineWindow l := by
  linarith only [cosineWindow_eq_primitive l, cosineWindow_eq_primitive r,
    intervalIntegral.integral_add_adjacent_intervals
      (cosineWindowSlope_intervalIntegrable 0 l) (cosineWindowSlope_intervalIntegrable l r)]

section Grid

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem gridSingle_zero (i : ι) : EuclideanSpace.single i (0 : ℝ) = 0 := by
  apply PiLp.ext
  intro j
  simp [EuclideanSpace.single_apply]

private noncomputable def unchangedGridProduct (s : ℝ) (k : ι → ℤ)
    (x : EuclideanSpace ℝ ι) (i : ι) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, cosineWindow (x j/s-(k j:ℝ))

noncomputable def actualGridLineSlope (s : ℝ) (k : ι → ℤ)
    (x : EuclideanSpace ℝ ι) (i : ι) (t : ℝ) : ℝ :=
  (unchangedGridProduct s k x i / s) * cosineWindowSlope ((x i+t)/s-(k i:ℝ))

private theorem gridWeight_line_factor (s : ℝ) (k : ι → ℤ)
    (x : EuclideanSpace ℝ ι) (i : ι) (t : ℝ) :
    gridWeight s k (x + EuclideanSpace.single i t) =
      cosineWindow ((x i+t)/s-(k i:ℝ)) * unchangedGridProduct s k x i := by
  unfold unchangedGridProduct gridWeight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [PiLp.add_apply, EuclideanSpace.single_apply, if_pos rfl]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp [(Finset.mem_erase.mp hj).1]

/-- Exact local primitive of the concrete one-coordinate lattice cutoff. -/
theorem gridWeight_coordinate_line_primitive
    {s : ℝ} (hs : 0 < s) (k : ι → ℤ) (x : EuclideanSpace ℝ ι) (i : ι) (t : ℝ) :
    gridWeight s k (x + EuclideanSpace.single i t) =
      gridWeight s k x + weakLocalPrimitive (actualGridLineSlope s k x i) t := by
  let p := unchangedGridProduct s k x i
  let c := x i / s-(k i:ℝ)
  have harg (r : ℝ) : (x i+r)/s-(k i:ℝ) = r/s+c := by rw [add_div]; dsimp [c]; ring
  have hX : gridWeight s k x = cosineWindow c * p := by
    simpa only [gridSingle_zero, add_zero, c, p] using gridWeight_line_factor s k x i 0
  have hShift : (∫ r in (0:ℝ)..t, cosineWindowSlope (r/s+c)) =
      s * ∫ r in c..t/s+c, cosineWindowSlope r := by
    calc
      _ = s * ∫ r in (0:ℝ)/s..t/s, cosineWindowSlope (r+c) := by
        simpa only [smul_eq_mul] using
          intervalIntegral.integral_comp_div (a := 0) (b := t)
            (fun r => cosineWindowSlope (r+c)) hs.ne'
      _ = _ := by rw [intervalIntegral.integral_comp_add_right, zero_div, zero_add]
  rw [gridWeight_line_factor, hX, harg, weakLocalPrimitive]
  simp_rw [actualGridLineSlope, harg]
  rw [intervalIntegral.integral_const_mul, hShift, cosineWindowSlope_integral_eq_diff]
  change cosineWindow (t/s+c)*p = cosineWindow c*p + (p/s)*(s*(cosineWindow (t/s+c)-cosineWindow c))
  field_simp [hs.ne']
  <;> ring

theorem gridPartial_eq_actualGridLineSlope
    (s : ℝ) (k : ι → ℤ) (x : EuclideanSpace ℝ ι) (i : ι) (t : ℝ) :
    gridPartial s k (x + EuclideanSpace.single i t) i = actualGridLineSlope s k x i t := by
  let f (j : ι) := if j=i then
    cosineWindowSlope ((x + EuclideanSpace.single i t) j/s-(k j:ℝ))
    else cosineWindow ((x + EuclideanSpace.single i t) j/s-(k j:ℝ))
  change (∏ j, f j)/s = _
  rw [← Finset.mul_prod_erase _ f (Finset.mem_univ i)]
  have hProd : (∏ j ∈ Finset.univ.erase i, f j) = unchangedGridProduct s k x i := by
    unfold unchangedGridProduct
    apply Finset.prod_congr rfl
    intro j hj
    simp [f, (Finset.mem_erase.mp hj).1, PiLp.add_apply, EuclideanSpace.single_apply]
  have hi : (x + EuclideanSpace.single i t) i = x i+t := by
    simp [PiLp.add_apply, EuclideanSpace.single_apply]
  have hf : f i = cosineWindowSlope ((x i+t)/s-(k i:ℝ)) := by simp [f, hi]
  rw [hf, hProd]
  unfold actualGridLineSlope
  ring

theorem gridPartial_measurable (s : ℝ) (k : ι → ℤ) (i : ι) :
    Measurable (fun x : EuclideanSpace ℝ ι => gridPartial s k x i) := by
  change Measurable (fun x : EuclideanSpace ℝ ι =>
    (∏ j, if j=i then cosineWindowSlope (x j/s-(k j:ℝ))
      else cosineWindow (x j/s-(k j:ℝ))) / s)
  apply Measurable.div_const
  apply Finset.measurable_fun_prod
  intro j _
  have hM : Measurable (fun x : EuclideanSpace ℝ ι => x j/s-(k j:ℝ)) :=
    ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) j).measurable.div_const _).sub_const _
  by_cases h : j = i
  · simpa [h] using cosineWindowSlope_measurable.comp hM
  · simpa [h] using cosineWindow_continuous.measurable.comp hM

theorem actualGridLineSlope_abs_le {s : ℝ} (hs : 0 < s)
    (k : ι → ℤ) (x : EuclideanSpace ℝ ι) (i : ι) (t : ℝ) :
    |actualGridLineSlope s k x i t| ≤ (Real.pi/2)/s := by
  have hc0 : 0 ≤ unchangedGridProduct s k x i :=
    Finset.prod_nonneg (fun _ _ => cosineWindow_nonneg _)
  have hc1 : unchangedGridProduct s k x i ≤ 1 :=
    Finset.prod_le_one (fun _ _ => cosineWindow_nonneg _) (fun _ _ => cosineWindow_le_one _)
  rw [actualGridLineSlope, abs_mul, abs_div, abs_of_nonneg hc0, abs_of_pos hs]
  let r : ℝ := (x i+t)/s-(k i:ℝ)
  change (unchangedGridProduct s k x i/s)*|cosineWindowSlope r| ≤ (Real.pi/2)/s
  have h := mul_le_mul (div_le_div_of_nonneg_right hc1 hs.le) (cosineWindowSlope_abs_le r)
    (abs_nonneg (cosineWindowSlope r)) (by positivity : 0 ≤ (1:ℝ)/s)
  exact h.trans_eq (by ring)

theorem gridPartial_abs_le {s : ℝ} (hs : 0 < s)
    (k : ι → ℤ) (x : EuclideanSpace ℝ ι) (i : ι) :
    |gridPartial s k x i| ≤ (Real.pi/2)/s := by
  simpa only [← gridPartial_eq_actualGridLineSlope, gridSingle_zero, add_zero] using
    actualGridLineSlope_abs_le hs k x i 0

end Grid
end FermionicReservoir
