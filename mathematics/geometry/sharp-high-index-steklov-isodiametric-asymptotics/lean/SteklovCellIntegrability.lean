import SteklovCellEnergy
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
The actual transported-cell bulk comparison needs no assumed
integrability of its derivatives. On the fixed flat rectangle the
pullback is an explicit, measurable nonnegative integrand dominated
almost everywhere by the smooth flat energy density. Fubini and the
exact one-dimensional affine substitution give all integral finiteness.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Interval Topology NNReal

namespace SharpSteklov

def flatCellDx (u : PlanarTest) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x => u x p.2) p.1

def flatCellDy (u : PlanarTest) (p : ℝ × ℝ) : ℝ :=
  deriv (u p.1) p.2

theorem continuous_flatCellPartials (u : PlanarTest)
    (hu : ContDiff ℝ 1 (fun p : ℝ × ℝ => u p.1 p.2)) :
    Continuous (flatCellDx u) ∧ Continuous (flatCellDy u) := by
  let U (p : ℝ × ℝ) := u p.1 p.2
  have hD : Continuous (fderiv ℝ U) := hu.continuous_fderiv le_rfl
  have hx (p : ℝ × ℝ) : flatCellDx u p = fderiv ℝ U p (1,0) := by
    have hF := (hu.differentiable (by norm_num) : Differentiable ℝ U) p
    have hG : HasDerivAt (fun x : ℝ => (x,p.2)) (1,0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact (hF.hasFDerivAt.comp_hasDerivAt p.1 hG).deriv
  have hy (p : ℝ × ℝ) : flatCellDy u p = fderiv ℝ U p (0,1) := by
    have hF := (hu.differentiable (by norm_num) : Differentiable ℝ U) p
    have hG : HasDerivAt (fun y : ℝ => (p.1,y)) (0,1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact (hF.hasFDerivAt.comp_hasDerivAt p.2 hG).deriv
  simp_rw [show flatCellDx u = fun p => fderiv ℝ U p (1,0) from funext hx,
    show flatCellDy u = fun p => fderiv ℝ U p (0,1) from funext hy]
  exact ⟨hD.clm_apply continuous_const,hD.clm_apply continuous_const⟩

theorem continuous_flatCellEnergyDensity (u : PlanarTest)
    (hu : ContDiff ℝ 1 (fun p : ℝ × ℝ => u p.1 p.2)) :
    Continuous (fun p : ℝ × ℝ => probeEnergyDensity u p.1 p.2) := by
  obtain ⟨hx,hy⟩ := continuous_flatCellPartials u hu
  exact (hx.pow 2).add (hy.pow 2)

def affinePulledEnergy (a c : ℝ → ℝ) (u : PlanarTest) (p : ℝ × ℝ) : ℝ :=
  a p.1 * ((flatCellDx u p - ((deriv c p.1 + deriv a p.1*p.2)/a p.1)*flatCellDy u p)^2 +
    (flatCellDy u p/a p.1)^2)

theorem affinePulledEnergy_eq_actual (a c : ℝ → ℝ) (u : PlanarTest) (p : ℝ × ℝ)
    (ha : DifferentiableAt ℝ a p.1) (hc : DifferentiableAt ℝ c p.1)
    (hu : DifferentiableAt ℝ (fun v : ℝ × ℝ => u v.1 v.2) p) (hpos : a p.1 ≠ 0) :
    affinePulledEnergy a c u p =
      a p.1 * probeEnergyDensity (affineVerticalTest a c u) p.1 (a p.1*p.2+c p.1) := by
  let x := p.1
  let y := p.2
  let z := a x*y+c x
  have hx0 : a x ≠ 0 := hpos
  have e : (z-c x)/a x = y := by
    dsimp only [z]
    rw [add_sub_cancel_right]
    exact (div_eq_iff hx0).2 (mul_comm _ _)
  have hU : DifferentiableAt ℝ (fun v : ℝ × ℝ => u v.1 v.2) (x,(z-c x)/a x) := by
    rw [e]
    exact hu
  have hX := deriv_affineVerticalTest_x (z := z) ha.hasDerivAt hc.hasDerivAt hpos hU.hasFDerivAt
  have hY0 : DifferentiableAt ℝ (u x) ((z-c x)/a x) :=
    (hU.hasFDerivAt.comp_hasDerivAt ((z-c x)/a x)
      ((hasDerivAt_const _ x).prodMk (hasDerivAt_id _))).differentiableAt
  have hY := deriv_affineVerticalTest_y (a := a) (c := c) (x := x) (z := z) hY0
  rw [e] at hX hY
  change a x * ((flatCellDx u (x,y) - ((deriv c x+deriv a x*y)/a x)*flatCellDy u (x,y))^2 +
    (flatCellDy u (x,y)/a x)^2) = a x * probeEnergyDensity (affineVerticalTest a c u) x z
  rw [probeEnergyDensity,hX,hY]
  rfl

theorem affinePulledEnergy_aemeasurable {l r h : ℝ} {a c : ℝ → ℝ} {u : PlanarTest}
    (ha : ContinuousOn a (Icc l r))
    (hu : ContDiff ℝ 1 (fun p : ℝ × ℝ => u p.1 p.2)) :
    AEMeasurable (affinePulledEnergy a c u)
      ((volume.restrict (Icc l r)).prod (volume.restrict (Icc (-h) h))) := by
  obtain ⟨hx,hy⟩ := continuous_flatCellPartials u hu
  have ha' := (ha.aemeasurable (μ := volume) measurableSet_Icc).comp_fst
    (ν := volume.restrict (Icc (-h) h))
  have hfst : Measurable (Prod.fst : ℝ × ℝ → ℝ) := measurable_fst
  have hsnd : Measurable (Prod.snd : ℝ × ℝ → ℝ) := measurable_snd
  have had : Measurable (fun p : ℝ × ℝ => deriv a p.1) := (measurable_deriv a).comp hfst
  have hcd : Measurable (fun p : ℝ × ℝ => deriv c p.1) := (measurable_deriv c).comp hfst
  have S : Measurable (fun p : ℝ × ℝ => deriv c p.1+deriv a p.1*p.2) := hcd.add (had.mul hsnd)
  unfold affinePulledEnergy
  have hx' := (hx.measurable.aemeasurable.sub
    ((S.aemeasurable.div ha').mul hy.measurable.aemeasurable)).pow_const (2 : ℕ)
  have hy' := (hy.measurable.aemeasurable.div ha').pow_const (2 : ℕ)
  exact ha'.mul (hx'.add hy')

private theorem setIntegral_Icc_interval {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    (∫ x in Icc a b, f x) = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

theorem steklov_true_cell_bulk_comparison_smooth_probe
    {l r h η : ℝ} {a c : ℝ → ℝ} {u : PlanarTest} {Ka Kc : ℝ≥0}
    (hlr : l ≤ r) (hh : 0 < h) (hη : 0 ≤ η) (hsmall : η ≤ 1/2)
    (ha : LipschitzOnWith Ka a (Icc l r)) (hc : LipschitzOnWith Kc c (Icc l r))
    (hu : ContDiff ℝ 1 (fun p : ℝ × ℝ => u p.1 p.2))
    (hNear : ∀ᵐ x ∂volume.restrict (Icc l r), 1-η ≤ a x ∧ a x ≤ 1+η ∧
      (∀ y ∈ Icc (-h) h, |deriv c x+deriv a x*y| ≤ η)) :
    (∫ x in l..r, physicalCellVerticalEnergy a c u h x) ≤
      (1+4*η)*(∫ x in l..r, flatCellVerticalEnergy u h x) := by
  let μ := volume.restrict (Icc l r)
  let ν := volume.restrict (Icc (-h) h)
  let B (p : ℝ × ℝ) := (1+4*η)*probeEnergyDensity u p.1 p.2
  let F (p : ℝ × ℝ) := a p.1 * probeEnergyDensity
      (affineVerticalTest a c u) p.1 (a p.1*p.2+c p.1)
  have huv : Differentiable ℝ (fun p : ℝ × ℝ => u p.1 p.2) := hu.differentiable (by norm_num)
  have hBI : Integrable B (μ.prod ν) := by
    have hBc : Continuous B := continuous_const.mul (continuous_flatCellEnergyDensity u hu)
    dsimp [μ,ν]
    rw [Measure.prod_restrict]
    exact hBc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hd : ∀ᵐ x ∂μ, DifferentiableAt ℝ a x ∧ DifferentiableAt ℝ c x ∧
      1-η ≤ a x ∧ a x ≤ 1+η ∧ ∀ y ∈ Icc (-h) h, |deriv c x+deriv a x*y| ≤ η := by
    filter_upwards [ae_diffAt_Icc_of_lipschitzOn ha,ae_diffAt_Icc_of_lipschitzOn hc,hNear]
      with x hax hcx hB using ⟨hax,hcx,hB⟩
  have hp : ∀ᵐ p : ℝ × ℝ ∂μ.prod ν, DifferentiableAt ℝ a p.1 ∧ DifferentiableAt ℝ c p.1 ∧
      1-η ≤ a p.1 ∧ a p.1 ≤ 1+η ∧ |deriv c p.1+deriv a p.1*p.2| ≤ η := by
    have hν : ∀ᵐ y ∂ν, y ∈ Icc (-h) h := ae_restrict_mem measurableSet_Icc
    have hXp := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae hd
    have hYp := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae hν
    filter_upwards [hXp,hYp]
      with p hX hY using ⟨hX.1,hX.2.1,hX.2.2.1,hX.2.2.2.1,hX.2.2.2.2 p.2 hY⟩
  have hEq : affinePulledEnergy a c u =ᵐ[μ.prod ν] F := by
    filter_upwards [hp] with p hdab
    have hPos : 0 < a p.1 := by linarith [hdab.2.2.1]
    exact affinePulledEnergy_eq_actual a c u p hdab.1 hdab.2.1 (huv p) hPos.ne'
  have hFmeas : AEStronglyMeasurable F (μ.prod ν) :=
    (affinePulledEnergy_aemeasurable (l := l) (r := r) (h := h) ha.continuousOn hu).aestronglyMeasurable.congr hEq
  have hFI : Integrable F (μ.prod ν) := by
    apply hBI.mono' hFmeas
    filter_upwards [hp] with p hAB
    have hPos : 0 < a p.1 := by linarith [hAB.2.2.1]
    have hNonneg : 0 ≤ F p := by
      dsimp only [F,probeEnergyDensity]
      exact mul_nonneg hPos.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [Real.norm_eq_abs,abs_of_nonneg hNonneg]
    exact steklov_cell_energy_density_compare hAB.1.hasDerivAt hAB.2.1.hasDerivAt (huv p)
      hη hsmall hAB.2.2.1 hAB.2.2.2.1 hAB.2.2.2.2
  have hPI : IntervalIntegrable (physicalCellVerticalEnergy a c u h) volume l r := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hlr).2
    apply hFI.integral_prod_left.congr
    filter_upwards [hd] with x hx
    have ha0 : 0 < a x := by linarith [hx.2.2.1]
    change (∫ y in Icc (-h) h, F (x,y)) = physicalCellVerticalEnergy a c u h x
    rw [setIntegral_Icc_interval (neg_le_self hh.le),physicalCellVerticalEnergy]
    simp only [F,intervalIntegral.integral_const_mul]
    calc
      _ = ∫ z in a x*(-h)+c x..a x*h+c x,
          probeEnergyDensity (affineVerticalTest a c u) x (a x*((z-c x)/a x)+c x) :=
        (affine_vertical_interval_integral (a x) (c x) h ha0.ne' (fun y =>
          probeEnergyDensity (affineVerticalTest a c u) x (a x*y+c x))).symm
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro z _
        have e : a x*((z-c x)/a x)+c x = z := by field_simp [ha0.ne'] <;> ring
        change probeEnergyDensity (affineVerticalTest a c u) x (a x*((z-c x)/a x)+c x) =
          probeEnergyDensity (affineVerticalTest a c u) x z
        rw [e]
  have hBouter : IntervalIntegrable (fun x => (1+4*η)*flatCellVerticalEnergy u h x) volume l r := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hlr).2
    apply hBI.integral_prod_left.congr
    filter_upwards with x
    change (∫ y in Icc (-h) h, B (x,y)) = (1+4*η)*flatCellVerticalEnergy u h x
    rw [setIntegral_Icc_interval (neg_le_self hh.le),flatCellVerticalEnergy]
    simp only [B,intervalIntegral.integral_const_mul]
  have hV : ∀ᵐ x ∂μ,
      IntervalIntegrable (fun y : ℝ => a x *
        probeEnergyDensity (affineVerticalTest a c u) x (a x*y+c x)) volume (-h) h ∧
      IntervalIntegrable (fun y => (1+4*η)*probeEnergyDensity u x y) volume (-h) h := by
    filter_upwards [hFI.prod_right_ae,hBI.prod_right_ae] with x h₁ h₂
    exact ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le (neg_le_self hh.le)).2 h₁,
      (intervalIntegrable_iff_integrableOn_Icc_of_le (neg_le_self hh.le)).2 h₂⟩
  exact steklov_true_cell_bulk_comparison hlr hh hη hsmall ha hc huv hNear hV hPI hBouter

#print axioms steklov_true_cell_bulk_comparison_smooth_probe

end SharpSteklov
