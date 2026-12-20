import FBMKernelSections
import FBMPositivePowerResolvent

/-! The adjoint is the exact swapped density kernel on the same L²
stationary state measure. Only the mask is self-adjoint; the genuine
positive-Hurst fBM killed operator is not assumed reversible. -/

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

variable {X : Type*} [MeasurableSpace X]
variable (m : Measure X) [IsProbabilityMeasure m]

theorem realKernelOp_pair_integral {k : X × X → ℝ} (hk : MemLp k 2 (m.prod m))
    (f g : Lp ℝ 2 m) :
    ⟪f,realKernelOp m m (hk.toLp k) g⟫_ℝ =
      ∫ z, f z.1*g z.2*k z ∂m.prod m := by
  rw [realKernelOp_pair,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ae_realL2_tensor m m f g,hk.coeFn_toLp] with z hz hkz
  rw [RCLike.inner_apply',RCLike.conj_to_real,hz,hkz] <;> ring

theorem kernel_swap_memLp {k : X × X → ℝ} (hk : MemLp k 2 (m.prod m)) :
    MemLp (k ∘ Prod.swap) 2 (m.prod m) :=
  hk.comp_measurePreserving (measurePreserving_swap (μ := m) (ν := m))

theorem realKernelOp_adjoint_eq_swap {k : X × X → ℝ} (hk : MemLp k 2 (m.prod m)) :
    (realKernelOp m m (hk.toLp k)).adjoint =
      realKernelOp m m ((kernel_swap_memLp m hk).toLp (k ∘ Prod.swap)) := by
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_left ℝ
  intro f
  have hc : ⟪realKernelOp m m (hk.toLp k) f,g⟫_ℝ =
      ⟪g,realKernelOp m m (hk.toLp k) f⟫_ℝ := real_inner_comm _ _
  rw [ContinuousLinearMap.adjoint_inner_right,hc,
    realKernelOp_pair_integral m hk,realKernelOp_pair_integral m (kernel_swap_memLp m hk)]
  rw [← integral_prod_swap (fun z : X × X ↦ g z.1*f z.2*k z)]
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ by
    change g z.2*f z.1*k z.swap = f z.1*g z.2*k z.swap
    ring

theorem positivePowerGrowth_adjoint (T : Lp ℝ 2 m →L[ℝ] Lp ℝ 2 m) :
    positivePowerGrowth T.adjoint = positivePowerGrowth T := by
  have h (n : ℕ) : ‖(T.adjoint)^n‖ = ‖T^n‖ := by
    change ‖(star T)^n‖ = ‖T^n‖
    rw [← star_pow,ContinuousLinearMap.star_eq_adjoint]
    exact ContinuousLinearMap.adjoint.norm_map _
  unfold positivePowerGrowth
  congr 1
  ext b
  simp only [positivePowerGrowthSet,mem_setOf_eq,h]

theorem kernel_swap_positive_on_domain {D : Set X} {k : X × X → ℝ}
    (hP : ∀ᵐ z ∂(m.prod m).restrict (D ×ˢ D), 0 < k z) :
    ∀ᵐ z ∂(m.prod m).restrict (D ×ˢ D), 0 < (k ∘ Prod.swap) z := by
  rw [← Measure.prod_restrict D D] at hP ⊢
  exact (measurePreserving_swap (μ := m.restrict D) (ν := m.restrict D)).quasiMeasurePreserving.ae hP

#print axioms realKernelOp_adjoint_eq_swap
#print axioms positivePowerGrowth_adjoint

end PositiveHurstFBM
