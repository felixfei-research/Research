import FBMKernelTensor
import FBMKernelRectangleClosure
import Mathlib.Analysis.Normed.Operator.Compact

/-! An L² endpoint kernel yields a norm limit of finite-rank rectangle
operators, hence a compact operator on the literal endpoint L² space. -/

noncomputable section
set_option maxHeartbeats 950000
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (m : Measure X) (n : Measure Y) [IsFiniteMeasure m] [IsFiniteMeasure n]

def endpointTestIndicator {A : Set X} (hA : MeasurableSet A) : Lp ℝ 2 m :=
  indicatorConstLp 2 hA (measure_ne_top m A) 1

theorem endpointTestIndicator_inner {A : Set X} (hA : MeasurableSet A) (f : Lp ℝ 2 m) :
    ⟪endpointTestIndicator m hA,f⟫_ℝ = ∫ x in A, f x ∂m := by
  rw [L2.inner_def,← integral_indicator hA]
  apply integral_congr_ae
  have hAeq : ((endpointTestIndicator m hA : Lp ℝ 2 m) : X → ℝ) =ᵐ[m]
      A.indicator (fun _ ↦ 1) := indicatorConstLp_coeFn
  filter_upwards [hAeq] with x hx
  rw [hx]
  by_cases he : x ∈ A <;> simp [he]

theorem realL2_tensor_endpointIndicators {A : Set X} {B : Set Y} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    realL2_tensor m n (endpointTestIndicator m hA) (endpointTestIndicator n hB) =
      rectangleKernel m n hA hB := by
  apply Lp.ext
  have ha : ((endpointTestIndicator m hA : Lp ℝ 2 m) : X → ℝ) =ᵐ[m]
      A.indicator (fun _ ↦ 1) := indicatorConstLp_coeFn
  have hb : ((endpointTestIndicator n hB : Lp ℝ 2 n) : Y → ℝ) =ᵐ[n]
      B.indicator (fun _ ↦ 1) := indicatorConstLp_coeFn
  have hr : ((rectangleKernel m n hA hB : Lp ℝ 2 (m.prod n)) : X × Y → ℝ) =ᵐ[m.prod n]
      (A ×ˢ B).indicator (fun _ ↦ 1) := indicatorConstLp_coeFn
  filter_upwards [ae_realL2_tensor m n (endpointTestIndicator m hA) (endpointTestIndicator n hB),
    (quasiMeasurePreserving_fst (μ := m) (ν := n)).ae_eq_comp ha,
    (quasiMeasurePreserving_snd (μ := m) (ν := n)).ae_eq_comp hb,hr] with z hT h1 h2 h3
  change endpointTestIndicator m hA z.1 = A.indicator (fun _ ↦ 1) z.1 at h1
  change endpointTestIndicator n hB z.2 = B.indicator (fun _ ↦ 1) z.2 at h2
  rw [hT,h1,h2,h3]
  by_cases hz₁ : z.1 ∈ A <;> by_cases hz₂ : z.2 ∈ B <;> simp [hz₁,hz₂,Set.mem_prod]

theorem realKernelOp_rectangle_pair {A : Set X} {B : Set Y} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (f : Lp ℝ 2 m) (g : Lp ℝ 2 n) :
    ⟪f,realKernelOp m n (rectangleKernel m n hA hB) g⟫_ℝ =
      ⟪endpointTestIndicator m hA,f⟫_ℝ*⟪endpointTestIndicator n hB,g⟫_ℝ := by
  rw [realKernelOp_pair]
  have hc : ⟪realL2_tensor m n f g,rectangleKernel m n hA hB⟫_ℝ =
      ⟪rectangleKernel m n hA hB,realL2_tensor m n f g⟫_ℝ :=
    real_inner_comm _ _
  rw [hc,rectangleKernel_inner,endpointTestIndicator_inner,endpointTestIndicator_inner]
  calc
    _ = ∫ z in A ×ˢ B, f z.1*g z.2 ∂m.prod n :=
      integral_congr_ae (ae_restrict_of_ae (ae_realL2_tensor m n f g))
    _ = _ := setIntegral_prod_mul f g A B

theorem realKernelOp_rectangle_apply {A : Set X} {B : Set Y} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (g : Lp ℝ 2 n) :
    realKernelOp m n (rectangleKernel m n hA hB) g =
      ⟪endpointTestIndicator n hB,g⟫_ℝ • endpointTestIndicator m hA := by
  apply ext_inner_left ℝ
  intro f
  rw [realKernelOp_rectangle_pair,real_inner_smul_right,
    real_inner_comm f (endpointTestIndicator m hA),mul_comm]

theorem realKernelOp_rectangle_compact {A : Set X} {B : Set Y} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    IsCompactOperator (realKernelOp m n (rectangleKernel m n hA hB)) := by
  have hId : IsCompactOperator (fun x : ℝ ↦ x) :=
    ⟨Metric.closedBall 0 1,isCompact_closedBall 0 1,Metric.closedBall_mem_nhds 0 zero_lt_one⟩
  let through : Lp ℝ 2 n →L[ℝ] ℝ := innerSL ℝ (endpointTestIndicator n hB)
  have hThrough : IsCompactOperator through := hId.comp_clm through
  have hPost : Continuous (fun c : ℝ ↦ c • endpointTestIndicator m hA) :=
    continuous_id.smul continuous_const
  have hCompact := hThrough.continuous_comp hPost
  have hEq : (realKernelOp m n (rectangleKernel m n hA hB) : Lp ℝ 2 n → Lp ℝ 2 m) =
      (fun c : ℝ ↦ c • endpointTestIndicator m hA) ∘ through :=
    funext (realKernelOp_rectangle_apply m n hA hB)
  rw [hEq]
  exact hCompact

theorem realKernelOp_compact (k : Lp ℝ 2 (m.prod n)) :
    IsCompactOperator (realKernelOp m n k) := by
  let T := realKernelOpCLM m n
  let C := compactOperator (RingHom.id ℝ) (Lp ℝ 2 n) (Lp ℝ 2 m)
  let W := C.comap T.toLinearMap
  have hW : IsClosed (W : Set (Lp ℝ 2 (m.prod n))) := by
    change IsClosed (T ⁻¹' {f : Lp ℝ 2 n →L[ℝ] Lp ℝ 2 m | IsCompactOperator f})
    exact isClosed_setOf_isCompactOperator.preimage T.continuous
  have hSpan : rectangleKernelSpan m n ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨A,B,hA,hB,rfl⟩
    exact realKernelOp_rectangle_compact m n hA hB
  have hTop := (rectangleKernelSpan m n).topologicalClosure_minimal hSpan hW
  rw [rectangleKernelSpan_dense] at hTop
  exact hTop (show k ∈ (⊤ : Submodule ℝ (Lp ℝ 2 (m.prod n))) from trivial)

#print axioms realKernelOp_rectangle_compact
#print axioms realKernelOp_compact

end PositiveHurstFBM
