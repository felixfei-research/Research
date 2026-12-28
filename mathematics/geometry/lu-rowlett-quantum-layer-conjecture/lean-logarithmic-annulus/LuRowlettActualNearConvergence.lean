import LuRowlettActualNearFieldLp

open MeasureTheory Filter Set Real
open scoped Topology ENNReal
namespace LuRowlettLogPotential


theorem signedNearFieldLpConvergence {ι:Type*} {l:Filter ι}
    (ν:ι→SignedMeasure ℂ)
    (hν:∀ i,∀ᵐ η∂(ν i).totalVariation,η∈etaBall)
    (hm:Tendsto (fun i=>variationMass (ν i)) l (𝓝 0))
    (p:ℝ) (hp:1≤p) :
    (∀ᶠ i in l, IntegrableOn (fun w=>expErrorPower p (signedKernelPotential (ν i) w)) annulus volume) ∧
    Tendsto (fun i=>∫ w in annulus,expErrorPower p (signedKernelPotential (ν i) w)) l (𝓝 0) := by
  have h4p:0<4*p:=by linarith
  have he:∀ᶠ i in l,4*p*variationMass (ν i)≤1 := by
    filter_upwards [hm.eventually_lt_const (show 0<1/(4*p) by positivity)] with i hi
    exact le_of_lt (by simpa [mul_comm] using (lt_div_iff₀ h4p).mp hi)
  refine ⟨he.mono (fun i hi=>(signedNearFieldLpEstimate (ν i) (hν i) p hp hi 1 one_pos).1),?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C:=kernelIntegralBound
  let A:ℝ := 2^p
  have hC:0≤C := kernelIntegralBoundNonneg
  have hA:0<A:=Real.rpow_pos_of_pos (by norm_num) _
  let δ:=ε/(4*A*(C+1))
  have hδ:0<δ:=by dsimp [δ]; positivity
  have hδeq:δ*(4*A*(C+1))=ε:=by
    dsimp [δ]; exact div_mul_cancel₀ _ (by positivity)
  filter_upwards [he,hm.eventually_lt_const (show 0<δ^2 by positivity)] with i hi hmi
  have hmul:variationMass (ν i)/δ≤δ:=by
    apply (div_le_iff₀ hδ).2
    simpa [pow_two] using hmi.le
  have hest:= (signedNearFieldLpEstimate (ν i) (hν i) p hp hi δ hδ).2
  have hmid : A*(C*variationMass (ν i)/δ+δ*C)≤A*(2*δ*C):=by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_mul_of_nonneg_left hmul hC]) hA.le
  have hfinal:A*(2*δ*C)<ε:=by nlinarith only [hδeq,mul_pos hA hδ,mul_nonneg (mul_nonneg hA.le hδ.le) hC]
  have hnonneg:0≤∫ w in annulus,expErrorPower p (signedKernelPotential (ν i) w):=integral_nonneg (fun _=>Real.rpow_nonneg (abs_nonneg _) _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hnonneg]
  exact hest.trans_lt (hmid.trans_lt hfinal)

#print axioms signedNearFieldLpConvergence
end LuRowlettLogPotential
