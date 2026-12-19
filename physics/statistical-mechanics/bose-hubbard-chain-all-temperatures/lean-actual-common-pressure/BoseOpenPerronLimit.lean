import BoseActualEndpointSupports
import BosePressureLimit

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Real InnerProductSpace Topology Matrix Matrix.Norms.Operator
noncomputable section
namespace BoseTransfer
open Classical

structure PositiveKernelPerronData {A : Type*} [MeasurableSpace A] (m : Measure A)
    (S : Set A) (T : HistL2 m →L[ℝ] HistL2 m) where
  r : ℝ
  r_pos : 0 < r
  P : HistL2 m →L[ℝ] HistL2 m
  u : HistL2 m
  v : HistL2 m
  u_nonneg : ∀ᵐ x ∂m, 0 ≤ u x
  v_nonneg : ∀ᵐ x ∂m, 0 ≤ v x
  u_support : ∀ᵐ x ∂m, 0 < u x ↔ x ∈ S
  v_support : ∀ᵐ x ∂m, 0 < v x ↔ x ∈ S
  uv_norm : ⟪v,u⟫_ℝ = 1
  rank_one : ∀ f : HistL2 m, P f = ⟪f,u⟫_ℝ • v
  power_limit : Tendsto (fun n : ℕ => ((r^n)⁻¹) • T^n) atTop (𝓝 P)

/-- The classical Jentzsch–Perron theorem and normalized-power consequence for a
square-integrable strictly positive kernel on a measurable sector. The kernel is
zero outside that sector. This interface does not mention chains or pressure. -/
def ClassicalPositiveKernelPerron : Prop :=
  ∀ {A : Type} [MeasurableSpace A] (m : Measure A) [SigmaFinite m]
    (S : Set A), MeasurableSet S → 0 < m S →
      ∀ K : HistL2 (m.prod m),
      (∀ᵐ z ∂m.prod m, 0 ≤ K z) →
      (∀ᵐ z ∂m.prod m, (0 < K z ↔ z.1 ∈ S ∧ z.2 ∈ S)) →
      Nonempty (PositiveKernelPerronData m S (actualKernelTransfer m K))

noncomputable def actualSectorPerron (classicalPerron : ClassicalPositiveKernelPerron)
    (β U μ J : ℝ) (hβ : 0 < β) (hU : 0 < U) (hJ : 0 < J) (w : ℤ) :
    PositiveKernelPerronData bondMeasure (historySector w) (boseSectorTransfer β U μ J hβ hU hJ.le w) := by
  letI : SigmaFinite bondMeasure := bondMeasure_sigmaFinite
  let K := boseSectorKernelL2 β U μ J hβ hU hJ.le w
  have hK := MemLp.coeFn_toLp (blockReal_memLp β U μ J hβ hU hJ.le w)
  have hnn : ∀ᵐ z ∂historyProduct, 0 ≤ K z := by
    filter_upwards [hK] with z hz
    change K z = blockRealKernel β U μ J w z at hz
    rw [hz]
    exact ENNReal.toReal_nonneg
  have hsup : ∀ᵐ z ∂historyProduct, (0 < K z ↔ z.1 ∈ historySector w ∧ z.2 ∈ historySector w) := by
    filter_upwards [hK,boseSectorKernel_positive_ae β U μ J hβ hU hJ w] with z hz hp
    change K z = blockRealKernel β U μ J w z at hz
    rw [hz]
    exact hp
  exact Classical.choice (classicalPerron bondMeasure (historySector w)
    (historySector_measurable w) (actual_historySector_mass_pos w) K hnn hsup)

theorem actual_sector_Perron_overlap (classicalPerron : ClassicalPositiveKernelPerron)
    (β U μ J : ℝ) (hβ : 0 < β) (hU : 0 < U) (hJ : 0 < J) (w : ℤ) :
    let p := actualSectorPerron classicalPerron β U μ J hβ hU hJ w
    0 < ⟪p.P (boseEndpointL2 β U μ J hβ hU hJ.le (-w) true),boseEndpointL2 β U μ J hβ hU hJ.le w false⟫_ℝ := by
  dsimp only
  let p := actualSectorPerron classicalPerron β U μ J hβ hU hJ w
  let f := boseEndpointL2 β U μ J hβ hU hJ.le (-w) true
  let g := boseEndpointL2 β U μ J hβ hU hJ.le w false
  change 0 < ⟪p.P f,g⟫_ℝ
  rw [p.rank_one,real_inner_smul_left]
  exact mul_pos
    (positive_sector_L2_overlap w f p.u (boseEndpointL2_ae_nonnegative β U μ J hβ hU hJ.le (-w) true)
      p.u_nonneg (actual_endpoint_l2_support_ae β U μ J hβ hU hJ w true) p.u_support)
    (positive_sector_L2_overlap w p.v g p.v_nonneg
      (boseEndpointL2_ae_nonnegative β U μ J hβ hU hJ.le w false)
      p.v_support (actual_endpoint_l2_support_ae β U μ J hβ hU hJ w false))

theorem actual_charged_power_coefficient (classicalPerron : ClassicalPositiveKernelPerron)
    (β U μ J : ℝ) (hβ : 0 < β) (hU : 0 < U) (hJ : 0 < J) (w : ℤ) :
    let p := actualSectorPerron classicalPerron β U μ J hβ hU hJ w
    let T := boseSectorTransfer β U μ J hβ hU hJ.le w
    let f := boseEndpointL2 β U μ J hβ hU hJ.le (-w) true
    let g := boseEndpointL2 β U μ J hβ hU hJ.le w false
    ∃ c > 0, Tendsto (fun n : ℕ => ⟪(T^n) f,g⟫_ℝ / p.r^n) atTop (𝓝 c) := by
  dsimp only
  let p := actualSectorPerron classicalPerron β U μ J hβ hU hJ w
  let f := boseEndpointL2 β U μ J hβ hU hJ.le (-w) true
  let g := boseEndpointL2 β U μ J hβ hU hJ.le w false
  refine ⟨⟪p.P f,g⟫_ℝ,actual_sector_Perron_overlap classicalPerron β U μ J hβ hU hJ w,?_⟩
  have hc : Continuous (fun v : HistL2 bondMeasure => ⟪v,g⟫_ℝ) := continuous_id.inner continuous_const
  have hh := (hc.tendsto (p.P f)).comp
    (((ContinuousLinearMap.apply ℝ (HistL2 bondMeasure) f).continuous.tendsto p.P).comp p.power_limit)
  refine hh.congr' (Filter.Eventually.of_forall fun n => ?_)
  simp [Function.comp_def,ContinuousLinearMap.apply_apply,real_inner_smul_left,div_eq_mul_inv,mul_comm,p,f,g]

#print axioms actual_sector_Perron_overlap
#print axioms actual_charged_power_coefficient
end BoseTransfer
