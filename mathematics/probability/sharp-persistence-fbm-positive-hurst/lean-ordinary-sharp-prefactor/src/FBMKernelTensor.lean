import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
Tensor tests and the operator attached to an L² kernel on the exact
product of endpoint laws. The construction does not require samples
from the product measure to lie in any coefficient Hilbert space.
-/

noncomputable section
set_option maxHeartbeats 950000
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (m : Measure X) (n : Measure Y) [SFinite m] [SFinite n]

theorem realL2_square (f : Lp ℝ 2 m) : ‖f‖^2 = ∫ x, (f x)^2 ∂m := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp [pow_two]

theorem realL2_tensor_mem (f : Lp ℝ 2 m) (g : Lp ℝ 2 n) :
    MemLp (fun z : X × Y ↦ f z.1*g z.2) 2 (m.prod n) := by
  have hMeas : AEStronglyMeasurable (fun z : X × Y ↦ f z.1*g z.2) (m.prod n) :=
    (Lp.aestronglyMeasurable f).comp_fst.mul (Lp.aestronglyMeasurable g).comp_snd
  have hf := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  have hg := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)
  exact (memLp_two_iff_integrable_sq hMeas).2 (by simpa only [mul_pow] using hf.mul_prod hg)

def realL2_tensor (f : Lp ℝ 2 m) (g : Lp ℝ 2 n) : Lp ℝ 2 (m.prod n) :=
  (realL2_tensor_mem m n f g).toLp (fun z : X × Y ↦ f z.1*g z.2)

theorem ae_realL2_tensor (f : Lp ℝ 2 m) (g : Lp ℝ 2 n) :
    (realL2_tensor m n f g : X × Y → ℝ) =ᵐ[m.prod n] fun z ↦ f z.1*g z.2 :=
  (realL2_tensor_mem m n f g).coeFn_toLp

theorem realL2_tensor_norm (f : Lp ℝ 2 m) (g : Lp ℝ 2 n) :
    ‖realL2_tensor m n f g‖ = ‖f‖*‖g‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [realL2_square (m.prod n),mul_pow,realL2_square m,realL2_square n]
  calc
    _ = ∫ z : X × Y, (f z.1)^2*(g z.2)^2 ∂m.prod n := by
      apply integral_congr_ae
      filter_upwards [ae_realL2_tensor m n f g] with z hz
      rw [hz,mul_pow]
    _ = _ := integral_prod_mul (fun x ↦ (f x)^2) (fun y ↦ (g y)^2)

theorem realL2_tensor_add_left (f₁ f₂ : Lp ℝ 2 m) (g : Lp ℝ 2 n) :
    realL2_tensor m n (f₁+f₂) g = realL2_tensor m n f₁ g + realL2_tensor m n f₂ g := by
  apply Lp.ext
  have hP := (quasiMeasurePreserving_fst (μ := m) (ν := n)).ae_eq_comp (Lp.coeFn_add f₁ f₂)
  filter_upwards [ae_realL2_tensor m n (f₁+f₂) g,ae_realL2_tensor m n f₁ g,
    ae_realL2_tensor m n f₂ g,Lp.coeFn_add (realL2_tensor m n f₁ g) (realL2_tensor m n f₂ g),hP]
    with z h0 h1 h2 ha hb
  change (f₁+f₂) z.1 = f₁ z.1 + f₂ z.1 at hb
  simp only [Pi.add_apply] at ha
  rw [h0,ha,h1,h2,hb,add_mul]

theorem realL2_tensor_smul_left (c : ℝ) (f : Lp ℝ 2 m) (g : Lp ℝ 2 n) :
    realL2_tensor m n (c • f) g = c • realL2_tensor m n f g := by
  apply Lp.ext
  have hP := (quasiMeasurePreserving_fst (μ := m) (ν := n)).ae_eq_comp (Lp.coeFn_smul c f)
  filter_upwards [ae_realL2_tensor m n (c • f) g,ae_realL2_tensor m n f g,
    Lp.coeFn_smul c (realL2_tensor m n f g),hP] with z h0 h1 hc hb
  change (c • f) z.1 = c*f z.1 at hb
  simp only [Pi.smul_apply,smul_eq_mul] at hc
  rw [h0,hc,h1,hb,mul_assoc]

theorem realL2_tensor_add_right (f : Lp ℝ 2 m) (g₁ g₂ : Lp ℝ 2 n) :
    realL2_tensor m n f (g₁+g₂) = realL2_tensor m n f g₁ + realL2_tensor m n f g₂ := by
  apply Lp.ext
  have hP := (quasiMeasurePreserving_snd (μ := m) (ν := n)).ae_eq_comp (Lp.coeFn_add g₁ g₂)
  filter_upwards [ae_realL2_tensor m n f (g₁+g₂),ae_realL2_tensor m n f g₁,
    ae_realL2_tensor m n f g₂,Lp.coeFn_add (realL2_tensor m n f g₁) (realL2_tensor m n f g₂),hP]
    with z h0 h1 h2 ha hb
  change (g₁+g₂) z.2 = g₁ z.2 + g₂ z.2 at hb
  simp only [Pi.add_apply] at ha
  rw [h0,ha,h1,h2,hb,mul_add]

theorem realL2_tensor_smul_right (c : ℝ) (f : Lp ℝ 2 m) (g : Lp ℝ 2 n) :
    realL2_tensor m n f (c • g) = c • realL2_tensor m n f g := by
  apply Lp.ext
  have hP := (quasiMeasurePreserving_snd (μ := m) (ν := n)).ae_eq_comp (Lp.coeFn_smul c g)
  filter_upwards [ae_realL2_tensor m n f (c • g),ae_realL2_tensor m n f g,
    Lp.coeFn_smul c (realL2_tensor m n f g),hP] with z h0 h1 hc hb
  change (c • g) z.2 = c*g z.2 at hb
  simp only [Pi.smul_apply,smul_eq_mul] at hc
  rw [h0,hc,h1,hb]
  ring

private def realTensorTestLinear (g : Lp ℝ 2 n) : Lp ℝ 2 m →ₗ[ℝ] Lp ℝ 2 (m.prod n) where
  toFun f := realL2_tensor m n f g
  map_add' f h := realL2_tensor_add_left m n f h g
  map_smul' c f := realL2_tensor_smul_left m n c f g

def realTensorTest (g : Lp ℝ 2 n) : Lp ℝ 2 m →L[ℝ] Lp ℝ 2 (m.prod n) :=
  (realTensorTestLinear m n g).mkContinuous ‖g‖ (fun f ↦ by
    change ‖realL2_tensor m n f g‖ ≤ ‖g‖*‖f‖
    rw [realL2_tensor_norm,mul_comm])

theorem realTensorTest_norm_le (g : Lp ℝ 2 n) : ‖realTensorTest m n g‖ ≤ ‖g‖ := by
  unfold realTensorTest
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) (fun f ↦ by
    change ‖realL2_tensor m n f g‖ ≤ ‖g‖*‖f‖
    rw [realL2_tensor_norm,mul_comm])

def realKernelAct (k : Lp ℝ 2 (m.prod n)) (g : Lp ℝ 2 n) : Lp ℝ 2 m :=
  (realTensorTest m n g).adjoint k

theorem realKernelAct_pair (k : Lp ℝ 2 (m.prod n)) (f : Lp ℝ 2 m) (g : Lp ℝ 2 n) :
    ⟪f,realKernelAct m n k g⟫_ℝ = ⟪realL2_tensor m n f g,k⟫_ℝ := by
  rw [realKernelAct,ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem realKernelAct_norm_le (k : Lp ℝ 2 (m.prod n)) (g : Lp ℝ 2 n) :
    ‖realKernelAct m n k g‖ ≤ ‖k‖*‖g‖ := by
  calc
    _ ≤ ‖(realTensorTest m n g).adjoint‖*‖k‖ := (realTensorTest m n g).adjoint.le_opNorm k
    _ = ‖realTensorTest m n g‖*‖k‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ ‖k‖*‖g‖ := by
      rw [mul_comm ‖k‖]
      exact mul_le_mul_of_nonneg_right (realTensorTest_norm_le m n g) (norm_nonneg _)

private def realKernelOpLinear (k : Lp ℝ 2 (m.prod n)) : Lp ℝ 2 n →ₗ[ℝ] Lp ℝ 2 m where
  toFun := realKernelAct m n k
  map_add' g h := by
    apply ext_inner_left ℝ
    intro f
    rw [inner_add_right,realKernelAct_pair,realKernelAct_pair,realKernelAct_pair,
      realL2_tensor_add_right,inner_add_left]
  map_smul' c g := by
    apply ext_inner_left ℝ
    intro f
    change ⟪f,realKernelAct m n k (c • g)⟫_ℝ = ⟪f,c • realKernelAct m n k g⟫_ℝ
    rw [real_inner_smul_right,realKernelAct_pair,realKernelAct_pair,realL2_tensor_smul_right,real_inner_smul_left]

def realKernelOp (k : Lp ℝ 2 (m.prod n)) : Lp ℝ 2 n →L[ℝ] Lp ℝ 2 m :=
  (realKernelOpLinear m n k).mkContinuous ‖k‖ (realKernelAct_norm_le m n k)

theorem realKernelOp_norm_le (k : Lp ℝ 2 (m.prod n)) : ‖realKernelOp m n k‖ ≤ ‖k‖ := by
  unfold realKernelOp
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) (realKernelAct_norm_le m n k)

theorem realKernelOp_pair (k : Lp ℝ 2 (m.prod n)) (f : Lp ℝ 2 m) (g : Lp ℝ 2 n) :
    ⟪f,realKernelOp m n k g⟫_ℝ = ⟪realL2_tensor m n f g,k⟫_ℝ :=
  realKernelAct_pair m n k f g

def realKernelOpCLM : Lp ℝ 2 (m.prod n) →L[ℝ] (Lp ℝ 2 n →L[ℝ] Lp ℝ 2 m) :=
  ({toFun := realKernelOp m n
    map_add' k l := by
      apply ContinuousLinearMap.ext
      intro g
      change realKernelAct m n (k+l) g = realKernelAct m n k g + realKernelAct m n l g
      simp only [realKernelAct,map_add]
    map_smul' c k := by
      apply ContinuousLinearMap.ext
      intro g
      change realKernelAct m n (c • k) g = c • realKernelAct m n k g
      simp only [realKernelAct,map_smul]} : _ →ₗ[ℝ] _).mkContinuous 1
    (fun k ↦ by simpa only [one_mul] using realKernelOp_norm_le m n k)

#print axioms realL2_tensor_norm
#print axioms realKernelOp_pair
#print axioms realKernelOp_norm_le

end PositiveHurstFBM
