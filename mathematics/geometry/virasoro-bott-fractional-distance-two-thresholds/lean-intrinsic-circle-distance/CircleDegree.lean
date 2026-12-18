import CircleFamily
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open Real MeasureTheory Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace VirasoroCircleLift
abbrev turn : ℝ := 2*Real.pi

theorem lift_degree_one {f : Circle → Circle} (hf : Injective f)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hm : StrictMono φ)
    (hlift : ∀ x, Circle.exp (φ x) = f (Circle.exp x)) (x : ℝ) :
    φ (x+turn) = φ x+turn := by
  have hp : 0 < turn := by unfold turn; positivity
  have he : Circle.exp (φ (x+turn)) = Circle.exp (φ x) := by
    rw [hlift,hlift,Circle.periodic_exp x]
  obtain ⟨m,hm'⟩ := Circle.exp_eq_exp.mp he
  have hlt : φ x < φ (x+turn) := hm (by linarith)
  have hmPos : 0 < m := by
    by_contra! h
    have hc : (m:ℝ) ≤ 0 := Int.cast_nonpos.mpr h
    change φ (x+turn) = φ x+(m:ℝ)*turn at hm'
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hc hp.le]
  have hmle : m ≤ 1 := by
    by_contra! h
    have hc : (1:ℝ)<m := by exact_mod_cast h
    change φ (x+turn) = φ x+(m:ℝ)*turn at hm'
    have hlt' : φ x+turn < φ (x+turn) := by
      nlinarith [mul_pos (sub_pos.mpr hc) hp]
    have hmem : φ x+turn ∈ Icc (φ x) (φ (x+turn)) := ⟨by linarith,hlt'.le⟩
    obtain ⟨y,hy,hyE⟩ := (intermediate_value_Icc
      (show x ≤ x+turn by linarith) hφ.continuousOn) hmem
    have hxy : x<y := lt_of_le_of_ne hy.1 (by
      intro hh; subst y; linarith)
    have hyx : y<x+turn := lt_of_le_of_ne hy.2 (by
      intro hh; rw [hh] at hyE; linarith)
    have Hex : Circle.exp (φ y)=Circle.exp (φ x) := by
      rw [hyE,Circle.periodic_exp (φ x)]
    have He : Circle.exp y = Circle.exp x := hf (by simpa only [hlift] using Hex)
    obtain ⟨j,hj⟩ := Circle.exp_eq_exp.mp He
    change y = x+(j:ℝ)*turn at hj
    have hj1 : 0 < j := by
      by_contra! H
      have H' : (j:ℝ) ≤ 0 := Int.cast_nonpos.mpr H
      nlinarith [mul_nonpos_of_nonpos_of_nonneg H' hp.le]
    have hj2 : j < 1 := by
      by_contra! H
      have H' : (1:ℝ) ≤ j := by exact_mod_cast H
      nlinarith [mul_nonneg (sub_nonneg.mpr H') hp.le]
    omega
  have hm1 : m = 1 := by omega
  simpa [hm1] using hm'

theorem familyAngle_pos_deriv {f : ℝ → Circle → Circle} (hRe : ContDiff ℝ ∞ (sphereRe f))
    (hIm : ContDiff ℝ ∞ (sphereIm f)) (t x : ℝ) :
    HasDerivAt (fun y => familyAngle f (t,y)) (familySpeed f (t,x)) x := by
  have hC : Continuous (fun y => familySpeed f (t,y)) :=
    (familySpeed_smooth hRe hIm).continuous.comp (continuous_const.prodMk continuous_id)
  change HasDerivAt (fun y => baseAngle f t + ∫ z in (0:ℝ)..y, familySpeed f (t,z)) _ _
  exact (intervalIntegral.integral_hasDerivAt_right (hC.intervalIntegrable 0 x)
    hC.aestronglyMeasurable.stronglyMeasurableAtFilter hC.continuousAt).const_add _

theorem familyAngle_degree_one {f : ℝ → Circle → Circle} (hRe : ContDiff ℝ ∞ (sphereRe f))
    (hIm : ContDiff ℝ ∞ (sphereIm f)) (hi : ∀ t, Injective (f t))
    (hp : ∀ t x, 0 < familySpeed f (t,x)) (t x : ℝ) :
    familyAngle f (t,x+turn) = familyAngle f (t,x)+turn := by
  have hm : StrictMono (fun y => familyAngle f (t,y)) := strictMono_of_deriv_pos
    (fun y => by rw [(familyAngle_pos_deriv hRe hIm t y).deriv]; exact hp _ _)
  exact lift_degree_one (hi t) ((familyAngle_smooth hRe hIm).continuous.comp
    (continuous_const.prodMk continuous_id)) hm (familyAngle_lifts hRe hIm t) x

#print axioms familyAngle_degree_one
