import NeutralFrohlichActualFixedRadialCutoff

/-! The concrete C¹ cutoff has a genuine bounded second derivative
off its two piecewise-polynomial breakpoints. At the breakpoints
the explicitly chosen profile representative is zero; later radius
derivative identity is almost everywhere, not asserted there. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace NeutralFrohlichGram

def cutoffBumpSlope (t:ℝ):ℝ :=
  if cutoffA<t ∧ t<cutoffB then cutoffA+cutoffB-2*t else 0

def cutoffSecond (t:ℝ):ℝ := -cutoffBumpSlope t/cutoffMass

lemma cutoff_bump_slope_measurable : Measurable cutoffBumpSlope := by
  unfold cutoffBumpSlope
  exact Measurable.ite (measurableSet_Ioo : MeasurableSet (Ioo cutoffA cutoffB)) (by fun_prop) measurable_const

lemma cutoff_second_measurable : Measurable cutoffSecond := by
  unfold cutoffSecond
  exact cutoff_bump_slope_measurable.neg.div_const _

theorem actual_cutoff_bump_derivative_of_regular (t:ℝ) (ha:t≠cutoffA) (hb:t≠cutoffB):
    HasDerivAt cutoffBump (cutoffBumpSlope t) t := by
  by_cases hL:t<cutoffA
  · have he:cutoffBump=ᶠ[𝓝 t] (fun _=>0):=(gt_mem_nhds hL).mono fun u hu=>cutoff_bump_before u hu.le
    have hs:cutoffBumpSlope t=0:=by unfold cutoffBumpSlope;simp [not_lt_of_ge hL.le]
    rw [hs]
    exact (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq he
  by_cases hR:cutoffB<t
  · have he:cutoffBump=ᶠ[𝓝 t] (fun _=>0):=(lt_mem_nhds hR).mono fun u hu=>cutoff_bump_after u hu.le
    have hs:cutoffBumpSlope t=0:=by unfold cutoffBumpSlope;simp [not_lt_of_ge hR.le]
    rw [hs]
    exact (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq he
  have h1:cutoffA<t:=lt_of_le_of_ne (le_of_not_gt hL) ha.symm
  have h2:t<cutoffB:=lt_of_le_of_ne (le_of_not_gt hR) hb
  have he:cutoffBump=ᶠ[𝓝 t] (fun u=>(u-cutoffA)*(cutoffB-u)):=by
    filter_upwards [lt_mem_nhds h1,gt_mem_nhds h2] with u hu hv
    exact max_eq_right (mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr hv.le))
  unfold cutoffBumpSlope
  rw [if_pos ⟨h1,h2⟩]
  have h := ((hasDerivAt_id t).sub_const cutoffA).mul ((hasDerivAt_id t).const_sub cutoffB)
  have h' : HasDerivAt (fun u=>(u-cutoffA)*(cutoffB-u)) (cutoffA+cutoffB-2*t) t := by
    convert h using 1 <;> simp [id_eq] <;> ring
  exact h'.congr_of_eventuallyEq he

theorem actual_cutoff_second_derivative_of_regular (t:ℝ) (ha:t≠cutoffA) (hb:t≠cutoffB):
    HasDerivAt (deriv actualUnitCutoff) (cutoffSecond t) t := by
  have he : deriv actualUnitCutoff = (fun q=>-cutoffBump q/cutoffMass) :=
    funext fun u=>(actual_unit_cutoff_bump_derivative u).deriv
  rw [he]
  exact (actual_cutoff_bump_derivative_of_regular t ha hb).neg.div_const _

lemma cutoff_bump_slope_abs_bound (t:ℝ):|cutoffBumpSlope t|≤1 := by
  unfold cutoffBumpSlope
  split
  · rename_i h
    have h1:=h.1
    have h2:=h.2
    norm_num [cutoffA,cutoffB] at h1 h2 ⊢
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · simp

theorem cutoff_second_abs_bound (t:ℝ):|cutoffSecond t|≤cutoffMass⁻¹ := by
  unfold cutoffSecond
  rw [abs_div,abs_neg,abs_of_nonneg cutoff_mass_pos.le]
  exact (div_le_div_of_nonneg_right (cutoff_bump_slope_abs_bound t) cutoff_mass_pos.le).trans_eq (one_div _)

theorem cutoff_second_exterior (t:ℝ) (ht:cutoffB≤t) : cutoffSecond t=0 := by
  simp [cutoffSecond,cutoffBumpSlope,not_lt_of_ge ht]

theorem cutoff_second_inner (t:ℝ) (ht:t≤cutoffA) : cutoffSecond t=0 := by
  simp [cutoffSecond,cutoffBumpSlope,not_lt_of_ge ht]

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_cutoff_bump_derivative_of_regular
#print axioms NeutralFrohlichGram.actual_cutoff_second_derivative_of_regular
#print axioms NeutralFrohlichGram.cutoff_second_abs_bound
#print axioms NeutralFrohlichGram.cutoff_second_exterior
#print axioms NeutralFrohlichGram.cutoff_second_inner
