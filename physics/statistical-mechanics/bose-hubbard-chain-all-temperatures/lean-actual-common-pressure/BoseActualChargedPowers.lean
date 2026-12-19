import BoseKernelChainPair

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Real InnerProductSpace
noncomputable section
namespace BoseTransfer
open Classical

def boseEndpointL2 (β U μ J : ℝ) (hβ : 0 < β) (hU : 0 < U) (hJ : 0 ≤ J)
    (r : ℤ) (s : Bool) : HistL2 bondMeasure :=
  (actual_endpoint_memLp (μ:=μ) hβ hU hJ r s).toLp (realEndpointKernel β U μ J r s)

theorem boseEndpointL2_ae (β U μ J : ℝ) (hβ : 0 < β) (hU : 0 < U) (hJ : 0 ≤ J)
    (r : ℤ) (s : Bool) :
    (boseEndpointL2 β U μ J hβ hU hJ r s : BondHistory → ℝ) =ᵐ[bondMeasure]
       realEndpointKernel β U μ J r s :=
  MemLp.coeFn_toLp (actual_endpoint_memLp (μ:=μ) hβ hU hJ r s)

theorem boseEndpointL2_ae_nonnegative (β U μ J : ℝ) (hβ : 0 < β) (hU : 0 < U) (hJ : 0 ≤ J)
    (r : ℤ) (s : Bool) :
    ∀ᵐ a ∂bondMeasure, 0 ≤ boseEndpointL2 β U μ J hβ hU hJ r s a := by
  filter_upwards [boseEndpointL2_ae β U μ J hβ hU hJ r s] with a ha
  rw [ha]
  exact ENNReal.toReal_nonneg

theorem boseEndpointL2_represents (β U μ J : ℝ) (hβ : 0 < β) (hU : 0 < U) (hJ : 0 ≤ J)
    (r : ℤ) (s : Bool) :
    ennEndpointKernel β U μ J r s =ᵐ[bondMeasure]
      fun a => ENNReal.ofReal (boseEndpointL2 β U μ J hβ hU hJ r s a) := by
  filter_upwards [boseEndpointL2_ae β U μ J hβ hU hJ r s,ennEndpoint_finite_ae (μ:=μ) hβ hU hJ r s] with a ha hf
  rw [ha,realEndpointKernel,ENNReal.ofReal_toReal hf]

theorem infiniteBondKernel_measurable (β U μ J : ℝ) :
    Measurable (fun z : BondHistory×BondHistory => infiniteBondKernel β U μ J z.1 z.2) :=
  Measurable.iSup fun Q => (actual_bond_kernel_measurable Q β U μ J).ennreal_ofReal

theorem actual_bose_charged_powers {n : ℕ} (hn : 1 ≤ n)
    (β U μ J : ℝ) (hβ : 0 < β) (hU : 0 < U) (hJ : 0 ≤ J) (w : ℤ) :
    (⨆ Q : ℕ, ENNReal.ofReal (BoseWinding.chargedZ (n+2) Q (by omega) β U μ J w)) =
      ENNReal.ofReal ⟪((boseActualTransfer β U μ J hβ hU hJ)^n)
        (boseEndpointL2 β U μ J hβ hU hJ (-w) true), boseEndpointL2 β U μ J hβ hU hJ w false⟫_ℝ := by
  letI : SigmaFinite bondMeasure := bondMeasure_sigmaFinite
  let K := boseActualKernelL2 β U μ J hβ hU hJ
  let f := boseEndpointL2 β U μ J hβ hU hJ (-w) true
  let g := boseEndpointL2 β U μ J hβ hU hJ w false
  let k := realHistoryKernel β U μ J
  let E := fun z : BondHistory × BondHistory => infiniteBondKernel β U μ J z.1 z.2
  let F := ennEndpointKernel β U μ J (-w) true
  let G := ennEndpointKernel β U μ J w false
  have hm := infiniteBondKernel_measurable β U μ J
  have hp : E =ᵐ[historyProduct] fun z => ENNReal.ofReal (k z) := by
    filter_upwards [infiniteKernel_finite_ae (μ:=μ) hβ hU hJ] with z hz
    exact (ENNReal.ofReal_toReal hz).symm
  obtain hEq := kernel_powers_linear_chain_raw bondMeasure K f g k hm.ennreal_toReal
    (MemLp.coeFn_toLp (real_kernel_memLp (μ:=μ) hβ hU hJ)).symm (fun _ => ENNReal.toReal_nonneg)
    (boseEndpointL2_ae_nonnegative β U μ J hβ hU hJ (-w) true)
    (boseEndpointL2_ae_nonnegative β U μ J hβ hU hJ w false)
    E F G hm (ennEndpoint_measurable β U μ J (-w) true) (ennEndpoint_measurable β U μ J w false)
    hp (boseEndpointL2_represents β U μ J hβ hU hJ (-w) true)
    (boseEndpointL2_represents β U μ J hβ hU hJ w false) n
  exact (actual_charged_partition_as_linear_chain hn β U μ J (mul_nonneg hβ.le hJ) w).symm.trans hEq

#print axioms actual_bose_charged_powers
end BoseTransfer
