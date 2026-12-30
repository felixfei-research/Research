import ASEP1DMarkedEnvDriftTerminalLimit
import ASEPActualPalmMarkedPhysicalSubTimeTail
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2400000
theorem lpScaledTail {Ω ι:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsFiniteMeasure μ]
    (l:Filter ι) (X:ι→Lp ℝ 2 μ) (r:ι→ℝ) (hr:∀ᶠi in l,0<r i)
    (hX:Tendsto (fun i=>‖X i‖/Real.sqrt (r i)) l (𝓝 0)) (ε:ℝ) (hε:0<ε):
    Tendsto (fun i=>μ {a|ε*Real.sqrt (r i)< |X i a|}) l (𝓝 0):=by
  have HF:Tendsto (fun i=>ENNReal.ofReal ((‖X i‖/Real.sqrt (r i))^2/ε^2)) l (𝓝 0):=by
    simpa using (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hX.pow 2).div_const (ε^2)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds HF (Eventually.of_forall fun _=>zero_le _)
  filter_upwards [hr] with i hi
  let s:=ε*Real.sqrt (r i)
  have hs:0<s:=mul_pos hε (Real.sqrt_pos.mpr hi)
  let A:={a|s^2≤(X i a)^2}
  apply (measure_mono (show {a|s < |X i a|}⊆A from fun a ha=>by simpa only [sq_abs] using (sq_le_sq₀ hs.le (abs_nonneg _)).mpr ha.le)).trans
  have hI:Integrable (fun a=>X i a^2) μ:=by simpa only [pow_two] using (Lp.memLp (X i)).integrable_mul (Lp.memLp (X i))
  have h:=mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall (fun a=>sq_nonneg (X i a))) hI (s^2)
  have hB:μ.real A≤(∫a,(X i a)^2∂μ)/s^2:=by
    apply (le_div_iff₀ (pow_pos hs 2)).mpr
    change s^2*μ.real A≤_ at h
    linarith
  rw [←ENNReal.ofReal_toReal (measure_ne_top μ A)]
  apply ENNReal.ofReal_le_ofReal
  refine hB.trans_eq ?_
  rw [←actualPalmRealLpSquareIntegral _ _ (Lp.memLp (X i)),Lp.toLp_coeFn]
  unfold s
  rw [mul_pow,div_pow]
  ring
theorem lpScaledFixedGridTail {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsFiniteMeasure μ]
    (X:NNReal→Lp ℝ 2 μ) (hX0:X 0=0)
    (hX:Tendsto (fun T:NNReal=>‖X T‖/Real.sqrt (T:ℝ)) atTop (𝓝 0))
    (T:ℕ→NNReal) (hT:Tendsto (fun n=>(T n:ℝ)) atTop atTop) (hT0:∀n,0<T n)
    (m:ℕ) (j:Fin m) (ε:ℝ) (hε:0<ε):
    Tendsto (fun n=>μ {a|ε*Real.sqrt (T n:ℝ)< |X ((j.val:NNReal)*(T n/(m:NNReal))) a|}) atTop (𝓝 0):=by
  let τ:=fun n=>(j.val:NNReal)*(T n/(m:NNReal))
  have hNorm:Tendsto (fun n=>‖X (τ n)‖/Real.sqrt (T n:ℝ)) atTop (𝓝 0):=by
    by_cases h:j.val=0
    · simp [τ,h,hX0]
    · have hJ:0<(j.val:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero h
      have hm:0<(m:ℝ):=by exact_mod_cast Nat.zero_lt_of_lt j.isLt
      have hτ:Tendsto τ atTop atTop:=by
        apply NNReal.tendsto_coe_atTop.mp
        have hh:Tendsto (fun n=>(j.val:ℝ)/(m:ℝ)*(T n:ℝ)) atTop atTop:=(tendsto_const_mul_atTop_of_pos (div_pos hJ hm)).2 hT
        convert hh using 1
        funext n
        unfold τ
        push_cast
        ring
      have H:=hX.comp hτ
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H (Eventually.of_forall fun _=>by positivity)
      apply Eventually.of_forall
      intro n
      have ht:0<(T n:ℝ):=by exact_mod_cast hT0 n
      have hτle:τ n≤T n:=by simpa [τ] using actualPalmScaledGridPointLE (T n) m j 0 (zero_le _)
      have hτp:0<(τ n:ℝ):=by unfold τ;push_cast;positivity
      change _≤‖X (τ n)‖/Real.sqrt (τ n:ℝ)
      exact div_le_div_of_nonneg_left (norm_nonneg _) (Real.sqrt_pos.2 hτp) (Real.sqrt_le_sqrt (by exact_mod_cast hτle))
  exact lpScaledTail μ atTop (fun n=>X (τ n)) (fun n=>(T n:ℝ)) (Eventually.of_forall fun n=>by exact_mod_cast hT0 n) hNorm ε hε
#print axioms lpScaledTail
#print axioms lpScaledFixedGridTail
end
end ASEP1D
