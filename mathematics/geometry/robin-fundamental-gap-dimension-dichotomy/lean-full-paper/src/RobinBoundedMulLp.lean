import RobinMeasurePullLp
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology
namespace RobinFull
variable {X : Type*} [MeasurableSpace X]
def robinMulLp (m : Measure X) (c : X→ℝ) (hc : AEStronglyMeasurable c m) (C : ℝ) (hC : 0≤C)
    (h : ∀ᵐ z ∂m,|c z|≤C) (u : Lp ℝ 2 m) : Lp ℝ 2 m :=
  let H : MemLp (fun z=>c z*u z) 2 m :=
    ((Lp.memLp u).const_smul C).of_le (hc.mul (Lp.aestronglyMeasurable u)) (by
      filter_upwards [h] with z hz
      simp only [Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right hz (abs_nonneg _))
  H.toLp _
theorem robin_mul_ae (m : Measure X) (c : X→ℝ) (hc : AEStronglyMeasurable c m) (C : ℝ) (hC : 0≤C)
    (h : ∀ᵐ z ∂m,|c z|≤C) (u : Lp ℝ 2 m) :
    (robinMulLp m c hc C hC h u : X→ℝ)=ᵐ[m] fun z=>c z*u z := by
  unfold robinMulLp
  exact MemLp.coeFn_toLp _
theorem robin_mul_norm_le (m : Measure X) (c : X→ℝ) (hc : AEStronglyMeasurable c m) (C : ℝ) (hC : 0≤C)
    (h : ∀ᵐ z ∂m,|c z|≤C) (u : Lp ℝ 2 m) :
    ‖robinMulLp m c hc C hC h u‖≤C*‖u‖ := by
  have H : ‖robinMulLp m c hc C hC h u‖≤‖C•u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [robin_mul_ae m c hc C hC h u,Lp.coeFn_smul C u,h] with z hz hu hh
    rw [hz,hu]
    simp only [Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)
  simpa [norm_smul,Real.norm_eq_abs,abs_of_nonneg hC] using H

def robinMulLinear (m : Measure X) (c : X→ℝ) (hc : AEStronglyMeasurable c m) (C : ℝ) (hC : 0≤C)
    (h : ∀ᵐ z ∂m,|c z|≤C) : Lp ℝ 2 m →ₗ[ℝ] Lp ℝ 2 m where
  toFun := robinMulLp m c hc C hC h
  map_add' u v := by
    apply Lp.ext
    filter_upwards [robin_mul_ae m c hc C hC h (u+v),robin_mul_ae m c hc C hC h u,
      robin_mul_ae m c hc C hC h v,Lp.coeFn_add u v,
      Lp.coeFn_add (robinMulLp m c hc C hC h u) (robinMulLp m c hc C hC h v)] with z h0 h1 h2 h3 h4
    rw [h0,h4,h3,Pi.add_apply,Pi.add_apply,h1,h2,mul_add]
  map_smul' a u := by
    apply Lp.ext
    filter_upwards [robin_mul_ae m c hc C hC h (a•u),robin_mul_ae m c hc C hC h u,
      Lp.coeFn_smul a u,Lp.coeFn_smul a (robinMulLp m c hc C hC h u)] with z h0 h1 h2 h3
    rw [RingHom.id_apply,h0,h3,h2,Pi.smul_apply,Pi.smul_apply,h1,smul_eq_mul,smul_eq_mul]
    ring
def robinMulCLM (m : Measure X) (c : X→ℝ) (hc : AEStronglyMeasurable c m) (C : ℝ) (hC : 0≤C)
    (h : ∀ᵐ z ∂m,|c z|≤C) : Lp ℝ 2 m →L[ℝ] Lp ℝ 2 m :=
  (robinMulLinear m c hc C hC h).mkContinuous C (robin_mul_norm_le m c hc C hC h)
#print axioms robin_mul_ae
#print axioms robinMulCLM
end RobinFull
