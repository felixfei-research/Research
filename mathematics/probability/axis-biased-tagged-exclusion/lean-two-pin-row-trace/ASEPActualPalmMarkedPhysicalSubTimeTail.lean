import ASEPActualPalmMarkedPhysicalSubTimeApproximation
import ASEPActualPalmTaggedPhysicalDriftScaledTight
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualPalmDiffusiveSubTimeTail {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsFiniteMeasure μ]
    (X:ℕ→Ω→ℝ) (hX:∀n,MemLp (X n) 2 μ)
    (hL:Tendsto (fun n=>actualPalmMarkedKVMass n*(∫a,(X n a)^2 ∂μ)) atTop (𝓝 0))
    (ε:ℝ) (hε:0<ε):
    Tendsto (fun n=>μ {a|ε*Real.sqrt (actualPalmMarkedKVTime n:ℝ)< |X n a|}) atTop (𝓝 0):=by
  have HF:Tendsto (fun n=>ENNReal.ofReal ((actualPalmMarkedKVMass n*(∫a,(X n a)^2 ∂μ))/ε^2)) atTop (𝓝 0):=by
    simpa using (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hL.div_const (ε^2)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds HF (Eventually.of_forall fun _=>zero_le _)
  filter_upwards [] with n
  let s:=ε*Real.sqrt (actualPalmMarkedKVTime n:ℝ)
  have hT:0<(actualPalmMarkedKVTime n:ℝ):=by unfold actualPalmMarkedKVTime;positivity
  have hs:0<s:=mul_pos hε (Real.sqrt_pos.mpr hT)
  let E:={a|s^2≤(X n a)^2}
  apply (measure_mono (show {a|s < |X n a|}⊆E from by
    intro a ha
    simpa only [sq_abs] using (sq_le_sq₀ hs.le (abs_nonneg _)).mpr ha.le)).trans
  have hI:= (memLp_two_iff_integrable_sq (hX n).aestronglyMeasurable).mp (hX n)
  have h:=mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall (fun a=>sq_nonneg (X n a))) hI (s^2)
  have hB:μ.real E≤(∫a,(X n a)^2 ∂μ)/s^2:=by
    apply (le_div_iff₀ (sq_pos_of_pos hs)).mpr
    change s^2*μ.real E≤_ at h
    linarith
  rw [←ENNReal.ofReal_toReal (measure_ne_top μ E)]
  apply ENNReal.ofReal_le_ofReal
  apply hB.trans_eq
  unfold s
  rw [mul_pow,Real.sq_sqrt hT.le]
  have hP:=actualPalmMarkedKVMassTimeProduct n
  have hMass:actualPalmMarkedKVMass n=(actualPalmMarkedKVTime n:ℝ)⁻¹:=eq_inv_of_mul_eq_one_left hP
  rw [hMass]
  field_simp

theorem actualPalmTaggedProxyHorizonSubsequence:
    let N:=fun n:ℕ=>(n+1)^10-1
    Tendsto N atTop atTop∧∀n,actualPalmMarkedKVTime (N n)=actualPalmTaggedProxyHorizon n:=by
  intro N
  constructor
  · apply tendsto_atTop_mono (fun n=>show n≤N n from by
      have h:(n+1)≤(n+1)^10:=Nat.le_self_pow (by decide) _
      unfold N
      omega) tendsto_id
  · intro n
    have h:0<(n+1)^10:=by positivity
    have H:(n+1)^10-1+1=(n+1)^10:=by omega
    unfold actualPalmMarkedKVTime actualPalmTaggedProxyHorizon N
    exact_mod_cast H

#print axioms actualPalmDiffusiveSubTimeTail
#print axioms actualPalmTaggedProxyHorizonSubsequence
end
end ASEPTwoPin
