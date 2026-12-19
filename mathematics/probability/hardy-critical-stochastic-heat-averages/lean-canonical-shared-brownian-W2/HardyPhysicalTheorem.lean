import HardyChaosEndpoint
open Set MeasureTheory Metric ProbabilityTheory
open scoped NNReal
namespace HardyShortTime

noncomputable def scaledBallMass {Ω : Type*} (d : ℕ)
    (U : ℝ → ℝ → Ω → ℝ) (V : ℝ) (t R : ℝ) (ω : Ω) : ℝ :=
  (U t R ω - V*R^(d:ℝ))/(Real.sqrt t * R^((d:ℝ)-1))

/-- Short-time comparison after the exact joint law scaling of the original
ordered chaos. No Gaussian approximation, variance error rate or W₂
estimate is taken as a premise. -/
theorem physical_short_time_w2 {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    (m : Measure E) [m.IsAddLeftInvariant] [m.IsNegInvariant]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ℕ) (hd : 3 ≤ d) {t R V P A₀ K₀ A₁ K₁ : ℝ} (ht : 0 < t) (hR : 2 ≤ R/Real.sqrt t)
    (hV : 0 ≤ V) (hP : 0 ≤ P)
    (hFin : m (ball 0 (R/Real.sqrt t)) ≠ ⊤)
    (hVol : m.real (ball 0 (R/Real.sqrt t)) = V*(R/Real.sqrt t)^(d:ℝ))
    (U : ℝ → ℝ → Ω → ℝ) (G : Ω → ℝ)
    (hx : Measurable (scaledBallMass d U V 1 (R/Real.sqrt t))) (hg : Measurable G)
    {v σ : ℝ≥0} (hv : 0 < v)
    (hgauss : μ.map G = gaussianReal 0 v)
    (hg2 : Integrable (fun ω => (G ω)^2) μ)
    (hgm : (∫ ω, (G ω)^2 ∂μ) = v)
    (hrem : Integrable (fun ω => (scaledBallMass d U V 1 (R/Real.sqrt t) ω-G ω)^2) μ)
    (higher diff : E → ℝ)
    (hHigher : KernelInputs m d (R/Real.sqrt t) P higher A₀ K₀)
    (hDiff : KernelInputs m d (R/Real.sqrt t) P (fun z => |diff z|) A₁ K₁)
    (hDiffInt : IntegrableOn (fun x => ∫ y in ball 0 (R/Real.sqrt t), diff (x-y) ∂m)
      (ball 0 (R/Real.sqrt t)) m)
    (hIsoHigher : (∫ ω, (scaledBallMass d U V 1 (R/Real.sqrt t) ω-G ω)^2 ∂μ) =
      normalization d (R/Real.sqrt t) * ballCov m (R/Real.sqrt t) higher)
    (hIsoFirst : (v:ℝ)-(σ:ℝ) = normalization d (R/Real.sqrt t) * ballCov m (R/Real.sqrt t) diff)
    (hScale : μ.map (U t R) =
      μ.map (fun ω => (Real.sqrt t)^(d:ℝ)*U 1 (R/Real.sqrt t) ω))
    (hUt : Measurable (U t R)) (hU1 : Measurable (U 1 (R/Real.sqrt t))) :
    wasserstein2 (μ.map (scaledBallMass d U V t R)) (gaussianReal 0 σ) ≤
      Real.sqrt (2*(kernelConstant d V A₀ (K₀*P)+kernelConstant d V A₁ (K₁*P))) *
        Real.sqrt (varianceRate d (R/Real.sqrt t)) := by
  let s := Real.sqrt t
  let L := R/s
  have hs : 0 < s := Real.sqrt_pos.2 ht
  have hL : 0 < L := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hR
  have hR' : R = s*L := by dsimp [L]; field_simp
  let f : ℝ → ℝ := fun x => (x-V*R^(d:ℝ))/(s*R^((d:ℝ)-1))
  have hf : Measurable f := by unfold f; fun_prop
  have hss : Measurable (fun x : ℝ => s^(d:ℝ)*x) := measurable_const.mul measurable_id
  have hm : μ.map (scaledBallMass d U V t R) =
      μ.map (scaledBallMass d U V 1 L) := by
    change μ.map (f ∘ U t R) = _
    have hscaled : Measurable (fun ω => Real.sqrt t ^ (d:ℝ) * U 1 (R/Real.sqrt t) ω) := measurable_const.mul hU1
    rw [← Measure.map_map hf hUt, hScale, Measure.map_map hf hscaled]
    congr 1
    funext ω
    change f (s^(d:ℝ)*U 1 L ω) = _
    unfold f scaledBallMass
    rw [Real.sqrt_one,one_mul,hR',Real.mul_rpow hs.le hL.le,
      Real.mul_rpow hs.le hL.le]
    have hpow : s*s^((d:ℝ)-1) = s^(d:ℝ) := by
      calc
        _ = s^(1:ℝ)*s^((d:ℝ)-1) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hs]; congr 1; ring
    rw [← mul_assoc s (s^((d:ℝ)-1)), hpow]
    have hz : s^(d:ℝ) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
    have hLz : L^((d:ℝ)-1) ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
    field_simp
  rw [hm]
  exact unit_time_ordered_chaos_w2 m μ d hd hR hV hP hFin hVol _ G hx hg hv hgauss hg2 hgm
    hrem higher diff hHigher hDiff hDiffInt hIsoHigher hIsoFirst

#print axioms actual_Gaussian_coupling
#print axioms physical_first_covariance_kernel
#print axioms physical_short_time_w2
end HardyShortTime
