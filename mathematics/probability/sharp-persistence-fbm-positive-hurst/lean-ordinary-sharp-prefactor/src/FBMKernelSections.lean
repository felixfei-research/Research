import FBMKernelCompact
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
For the genuine killed endpoint kernel, identify the Hilbert-space
operator with its row integrals, including their a.e. strict positivity
on the negative observation domain. Start from the L² kernel already
constructed by rectangle operator-norm closure, not a pointwise
transition kernel on an arbitrary state's null set.
-/

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

variable {X : Type*} [MeasurableSpace X]
variable (m : Measure X) [IsProbabilityMeasure m]

private theorem real_kernel_integrable_multiply_terminal {k : X × X → ℝ}
    (hk : MemLp k 2 (m.prod m)) (g : Lp ℝ 2 m) :
    Integrable (fun z : X × X ↦ k z*g z.2) (m.prod m) := by
  have hg : MemLp (fun z : X × X ↦ g z.2) 2 (m.prod m) :=
    (Lp.memLp g).comp_measurePreserving (measurePreserving_snd (μ := m) (ν := m))
  exact hk.integrable_mul hg

theorem ae_realKernelOp_sections {k : X × X → ℝ} (hk : MemLp k 2 (m.prod m)) (g : Lp ℝ 2 m) :
    (realKernelOp m m (hk.toLp k) g : X → ℝ) =ᵐ[m] fun x ↦ ∫ y, k (x,y)*g y ∂m := by
  let w (x : X) := ∫ y, k (x,y)*g y ∂m
  let K := realKernelOp m m (hk.toLp k)
  have hKG := real_kernel_integrable_multiply_terminal m hk g
  have hW : Integrable w m := hKG.integral_prod_left
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ ((Lp.memLp (K g)).integrable (by norm_num)) hW
  intro A hA _
  let e := endpointTestIndicator m hA
  have eEq : (e : X → ℝ) =ᵐ[m] A.indicator (fun _ ↦ 1) := indicatorConstLp_coeFn
  have hProdA := hA.prod (MeasurableSet.univ : MeasurableSet (univ : Set X))
  have hFiber :
      (∫ z in A ×ˢ (univ : Set X), k z*g z.2 ∂m.prod m) = ∫ x in A, w x ∂m := by
    rw [setIntegral_prod _ hKG.integrableOn]
    simp only [Measure.restrict_univ,w]
  calc
    (∫ x in A, K g x ∂m) = ⟪e,K g⟫_ℝ := (endpointTestIndicator_inner m hA (K g)).symm
    _ = ⟪realL2_tensor m m e g,hk.toLp k⟫_ℝ := realKernelOp_pair m m _ _ _
    _ = ∫ z in A ×ˢ (univ : Set X), k z*g z.2 ∂m.prod m := by
      rw [L2.inner_def,← integral_indicator hProdA]
      apply integral_congr_ae
      filter_upwards [ae_realL2_tensor m m e g,hk.coeFn_toLp,
        (quasiMeasurePreserving_fst (μ := m) (ν := m)).ae_eq_comp eEq] with z hz ht he
      change e z.1 = A.indicator (fun _ ↦ 1) z.1 at he
      rw [RCLike.inner_apply',RCLike.conj_to_real,hz,ht,he]
      by_cases hzA : z.1 ∈ A
      · simp [hzA,Set.mem_prod,mul_comm]
      · simp [hzA,Set.mem_prod]
    _ = ∫ x in A, w x ∂m := hFiber

theorem realKernelOp_nonnegative {k : X × X → ℝ} (hk : MemLp k 2 (m.prod m))
    (hk₀ : ∀ z, 0 ≤ k z) (g : Lp ℝ 2 m) (hg : ∀ᵐ x ∂m, 0 ≤ g x) :
    ∀ᵐ x ∂m, 0 ≤ realKernelOp m m (hk.toLp k) g x := by
  filter_upwards [ae_realKernelOp_sections m hk g] with x hx
  rw [hx]
  exact integral_nonneg_of_ae (hg.mono fun y hy ↦ mul_nonneg (hk₀ (x,y)) hy)

theorem realKernelOp_strict_on_support {D : Set X} (hD : MeasurableSet D)
    {k : X × X → ℝ} (hk : MemLp k 2 (m.prod m)) (hk₀ : ∀ z, 0 ≤ k z)
    (hkPos : ∀ᵐ z ∂(m.prod m).restrict (D ×ˢ D), 0 < k z)
    (g : Lp ℝ 2 m) (hg₀ : ∀ᵐ x ∂m, 0 ≤ g x)
    (hgSupp : 0 < m.restrict D (Function.support (g : X → ℝ))) :
    ∀ᵐ x ∂m.restrict D, 0 < realKernelOp m m (hk.toLp k) g x := by
  have hProd : ∀ᵐ z ∂(m.restrict D).prod (m.restrict D), 0 < k z := by
    simpa only [Measure.prod_restrict] using hkPos
  have hB : ∀ᵐ x ∂m.restrict D, ∀ᵐ y ∂m.restrict D, 0 < k (x,y) :=
    Measure.ae_ae_of_ae_prod (μ := m.restrict D) (ν := m.restrict D)
      (p := fun z : X × X ↦ 0 < k z) hProd
  have hI := real_kernel_integrable_multiply_terminal m hk g
  filter_upwards [ae_restrict_of_ae (s := D) (ae_realKernelOp_sections m hk g),
    ae_restrict_of_ae (s := D) hI.prod_right_ae,hB] with x hx hSlice hPos
  have hu : 0 ≤ᵐ[m] (fun y ↦ k (x,y)*g y) := hg₀.mono (fun y hy ↦ mul_nonneg (hk₀ (x,y)) hy)
  have hSuppEq : Function.support (fun y ↦ k (x,y)*g y) =ᵐ[m.restrict D]
      Function.support (g : X → ℝ) := by
    filter_upwards [hPos] with y hy
    apply propext
    exact ⟨fun h hzero ↦ h (by simp [hzero]),fun h ↦ mul_ne_zero hy.ne' h⟩
  have hIntPos : 0 < ∫ y in D, k (x,y)*g y ∂m := by
    rw [integral_pos_iff_support_of_nonneg_ae (ae_restrict_of_ae hu) hSlice.restrict,
      measure_congr hSuppEq]
    exact hgSupp
  rw [hx]
  exact hIntPos.trans_le (setIntegral_le_integral hSlice hu)

#print axioms ae_realKernelOp_sections
#print axioms realKernelOp_nonnegative
#print axioms realKernelOp_strict_on_support

end PositiveHurstFBM
