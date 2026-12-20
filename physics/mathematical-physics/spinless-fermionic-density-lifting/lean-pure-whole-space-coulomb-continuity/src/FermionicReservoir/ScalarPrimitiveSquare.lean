import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Literal differentiating-the-square identity for an L¹ primitive

This identity uses the two triangles of the product of an interval with
itself and no differentiability of the integrable derivative, individual
slice, or original Sobolev amplitude. The diagonal is handled by the
atomless measure, not treated pointwise as empty.
-/

open Filter Set MeasureTheory

namespace FermionicReservoir

theorem intervalIntegral_primitive_square {a b : ℝ} (hab : a ≤ b) (j : ℝ → ℝ)
    (hj : IntervalIntegrable j volume a b) :
    (∫ t in a..b, j t)^2 = 2 * ∫ t in a..b, j t * (∫ s in a..t, j s) := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  have hI : Integrable j μ := hj.1
  let K : ℝ × ℝ → ℝ := { z : ℝ × ℝ | z.2 ≤ z.1 }.indicator (fun z => j z.1 * j z.2)
  have hK : Integrable K (μ.prod μ) :=
    (hI.mul_prod hI).indicator (measurableSet_le measurable_snd measurable_fst)
  let G (t : ℝ) := j t * (∫ s in Iic t, j s ∂μ)
  let GR (s : ℝ) := j s * (∫ t in Ici s, j t ∂μ)
  let M : ℝ := ∫ t, j t ∂μ
  have hg (t : ℝ) : (∫ s, K (t,s) ∂μ) = G t := by
    unfold G
    rw [← integral_const_mul, ← integral_indicator measurableSet_Iic]
    apply integral_congr_ae
    filter_upwards with s
    by_cases h : s ≤ t <;> simp [K, h]
  have hgr (s : ℝ) : (∫ t, K (t,s) ∂μ) = GR s := by
    unfold GR
    rw [← integral_const_mul, ← integral_indicator measurableSet_Ici]
    apply integral_congr_ae
    filter_upwards with t
    by_cases h : s ≤ t <;> simp [K, h, mul_comm]
  have hGI : Integrable G μ := hK.integral_prod_left.congr (Eventually.of_forall hg)
  have hswap : (∫ t, G t ∂μ) = ∫ s, GR s ∂μ := by
    calc
      _ = ∫ t, ∫ s, K (t,s) ∂μ ∂μ :=
        integral_congr_ae (Eventually.of_forall fun t => (hg t).symm)
      _ = ∫ s, ∫ t, K (t,s) ∂μ ∂μ :=
        integral_integral_swap (f := fun t s => K (t,s))
          (show Integrable (Function.uncurry (fun t s => K (t,s))) (μ.prod μ) from hK)
      _ = _ := integral_congr_ae (Eventually.of_forall hgr)
  have hcompl (s : ℝ) : ∫ t in Ici s, j t ∂μ = M - ∫ t in Iic s, j t ∂μ := by
    rw [setIntegral_congr_set (Ioi_ae_eq_Ici (μ := μ) (a := s)).symm]
    simpa only [compl_Iic] using
      (setIntegral_compl (s := Iic s) measurableSet_Iic hI)
  have hrev (s : ℝ) : GR s = M * j s - G s := by
    unfold G GR
    rw [hcompl]
    ring
  have hsq : (∫ t, G t ∂μ) = M^2 - ∫ t, G t ∂μ := by
    calc
      (∫ t, G t ∂μ) = ∫ t, GR t ∂μ := hswap
      _ = M^2 - ∫ t, G t ∂μ := by
        simp_rw [hrev]
        rw [integral_sub (hI.const_mul M) hGI, integral_const_mul, pow_two]
  have hG_eq : (∫ t, G t ∂μ) = ∫ t in a..b, j t * (∫ s in a..t, j s) := by
    rw [intervalIntegral.integral_of_le hab]
    change _ = ∫ t, j t * (∫ s in a..t, j s) ∂μ
    refine integral_congr_ae ?_
    have hmem : ∀ᵐ t ∂μ, t ∈ Ioc a b := ae_restrict_mem measurableSet_Ioc
    filter_upwards [hmem] with t ht
    have hSet : Iic t ∩ Ioc a b = Ioc a t := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans ht.2⟩⟩
    have hMeas : μ.restrict (Iic t) = (volume : Measure ℝ).restrict (Ioc a t) := by
      change ((volume : Measure ℝ).restrict (Ioc a b)).restrict (Iic t) =
        (volume : Measure ℝ).restrict (Ioc a t)
      rw [Measure.restrict_restrict measurableSet_Iic, hSet]
    unfold G
    rw [intervalIntegral.integral_of_le ht.1.le, hMeas]
  rw [intervalIntegral.integral_of_le hab, ← hG_eq]
  change M^2 = _
  linarith

end FermionicReservoir
