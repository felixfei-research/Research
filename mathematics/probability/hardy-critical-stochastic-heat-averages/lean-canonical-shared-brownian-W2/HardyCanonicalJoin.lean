import HardyCanonicalPhysicalBounds
import HardyPhysicalTheorem

open MeasureTheory Set Metric ProbabilityTheory
open scoped NNReal
namespace HardyCanonical
open HardyShortTime

noncomputable def bareKernel {d : ℕ} (a : ℝ) (z : Space d) : ℝ := a^2/‖z‖^2

theorem covariance_first_error {d : ℕ} (μ : Measure (WienerPath d)) [IsProbabilityMeasure μ] (a : ℝ)
    {R : ℝ} (hFin : volume (ball (0:Space d) R) ≠ ⊤)
    (hRaw : IntegrableOn (bareKernel (d:=d) a) (ball (0:Space d) (2*R)))
    (hErr : IntegrableOn (firstErrorKernel μ a) (ball (0:Space d) (2*R))) :
    ballCov volume R (orderKernel μ a 1) - ballCov volume R (bareKernel (d:=d) a) =
      ballCov volume R (firstErrorKernel μ a) ∧
      IntegrableOn (fun x => ∫ y in ball 0 R,firstErrorKernel μ a (x-y)) (ball (0:Space d) R) := by
  let F := firstErrorKernel μ a
  let k := bareKernel (d:=d) a
  obtain ⟨_,hF,_⟩ := same_family_kernels_measurable d μ a
  have hk : Measurable k := measurable_const.div (continuous_norm.measurable.pow_const (2:ℕ))
  obtain ⟨hs,hd⟩ := integral_slice_rules volume F hF hFin hErr
  obtain ⟨hsK,hdK⟩ := integral_slice_rules volume k hk hFin hRaw
  have he (z : Space d) : orderKernel μ a 1 z = k z + F z := by
    by_cases hz : z = 0
    · simp [orderKernel,k,bareKernel,F,firstErrorKernel,diagonalZero,hz]
    · simp [orderKernel,k,bareKernel,F,firstErrorKernel,diagonalZero,hz,momentTerm,firstMean]
  refine ⟨?_,hd⟩
  unfold ballCov
  simp_rw [he]
  have hInn : (fun x => ∫ y in ball (0:Space d) R, k (x-y)+F (x-y)) =ᵐ[volume.restrict (ball 0 R)]
      (fun x => (∫ y in ball (0:Space d) R,k (x-y)) + ∫ y in ball (0:Space d) R,F (x-y)) := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    exact integral_add (hsK x hx) (hs x hx)
  have heq := integral_congr_ae hInn
  rw [heq,integral_add hdK hd]
  abel

theorem same_path_unit_time_ordered_chaos_w2
    {d : ℕ} (hd : 3 ≤ d) [NoAtoms (volume : Measure (Space d))]
    (ν : Measure (WienerPath d)) [IsProbabilityMeasure ν]
    {a D b C c B : ℝ} (K : CanonicalEstimates ν a D b C c B)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {R V P : ℝ} (hR : 2 ≤ R) (hV : 0 ≤ V) (hP : 0 ≤ P)
    (hFin : volume (ball (0:Space d) R) ≠ ⊤)
    (hHalo : volume (ball (0:Space d) (2*R)) ≠ ⊤)
    (hVol : volume.real (ball (0:Space d) R) = V*R^(d:ℝ))
    (hRadialCore : IntegrableOn (higherMajor (d:=d) a D) (ball (0:Space d) 1))
    (hRadialFirst : IntegrableOn (firstMajor (d:=d) a D) (ball (0:Space d) 1))
    (hBare : IntegrableOn (bareKernel (d:=d) a) (ball (0:Space d) (2*R)))
    (hPolar : ∀ J : ℝ, (∫ z in ball (0:Space d) (2*R) \ ball 0 1, J/‖z‖^4) =
        J*P*(∫ r : ℝ in (1:ℝ)..(2*R), r^((d:ℝ)-5)))
    (X G : Ω → ℝ) (hX : Measurable X) (hG : Measurable G)
    {v σ : ℝ≥0} (hv : 0 < v)
    (hgauss : μ.map G = gaussianReal 0 v)
    (hg2 : Integrable (fun ω => (G ω)^2) μ)
    (hgm : (∫ ω, (G ω)^2 ∂μ) = v)
    (hrem : Integrable (fun ω => (X ω-G ω)^2) μ)
    -- The raw per-order isometries on the same normalized endpoint chaos;
    -- no summed FK kernel covariance or Gaussian error is assumed.
    (varianceOrder : ℕ → ℝ)
    (hOrder : ∀ n : ℕ, 1 ≤ n →
      varianceOrder n = normalization d R * ballCov volume R (orderKernel ν a n))
    (hOrthog : HasSum (fun n : ℕ => varianceOrder (n+2)) (∫ ω, (X ω-G ω)^2 ∂μ))
    (hFirst : (v:ℝ) = varianceOrder 1)
    (hLimitVar : (σ:ℝ) = normalization d R * ballCov volume R (bareKernel (d:=d) a)) :
    wasserstein2 (μ.map X) (gaussianReal 0 σ) ≤
      Real.sqrt (2*(kernelConstant d V (∫ z in ball (0:Space d) 1,higherMajor (d:=d) a D z) (higherK a D C c B*P)
        +kernelConstant d V (∫ z in ball (0:Space d) 1,firstMajor (d:=d) a D z) (a^2*b*P))) *
        Real.sqrt (varianceRate d R) := by
  obtain ⟨hc,hfar⟩ := actual_same_family_pointwise ν K
  obtain ⟨hm,hmD,_⟩ := same_family_kernels_measurable d ν a
  have hRad (z : Space d) (hz : z ∈ ball 0 (2*R) \ ball 0 1) : 1 ≤ ‖z‖ := by
    simpa [Metric.mem_ball,dist_zero_right,not_lt] using hz.2
  have hkh : 0 ≤ higherK a D C c B := by
    have hD := K.Dnonneg; have hC := K.CN; have hB := K.BN
    unfold higherK
    positivity
  have hkd : 0 ≤ a^2*b := mul_nonneg (sq_nonneg _) K.bNonneg
  have hHigh := assemble_kernel_inputs volume (higherKernel ν a) (higherMajor a D) hm
    (higherKernel_nonnegative ν a K.expIntegrable) d hR hkh hFin hHalo hRadialCore
    (fun z _ => (hc z).1) (fun z hz => (hfar z (hRad z hz)).1) (hPolar _)
  have hDiff := assemble_kernel_inputs volume (fun z => |firstErrorKernel ν a z|) (firstMajor a D)
    (by simpa [Real.norm_eq_abs] using hmD.norm) (fun _ => abs_nonneg _) d hR hkd hFin hHalo
    hRadialFirst (fun z _ => (hc z).2) (fun z hz => (hfar z (hRad z hz)).2) (hPolar _)
  have hErrInt : IntegrableOn (firstErrorKernel ν a) (ball (0:Space d) (2*R)) := by
    apply (integrable_norm_iff hmD.aestronglyMeasurable).1
    simpa only [Real.norm_eq_abs] using hDiff.integrable
  obtain ⟨hFError,hSliced⟩ := covariance_first_error ν a hFin hBare hErrInt
  have hFirstIso : (v:ℝ)-(σ:ℝ) = normalization d R * ballCov volume R (firstErrorKernel ν a) := by
    rw [hFirst, hOrder 1 le_rfl, hLimitVar, ← mul_sub, hFError]
  have hs := actual_higher_order_isometries_sum ν a K.expIntegrable hFin hHigh.integrable
  have hvSeq : (fun n : ℕ => varianceOrder (n+2)) =
      (fun n : ℕ => normalization d R * ballCov volume R (orderKernel ν a (n+2))) := by
    funext n
    exact hOrder (n+2) (by omega)
  have hs' : HasSum (fun n : ℕ => varianceOrder (n+2))
      (normalization d R * ballCov volume R (higherKernel ν a)) := by
    rw [hvSeq]
    exact hs.mul_left _
  have hHigherIso := hOrthog.tsum_eq.symm.trans hs'.tsum_eq
  exact unit_time_ordered_chaos_w2 volume μ d hd hR hV hP hFin hVol _ _ hX hG hv hgauss hg2 hgm hrem
    _ _ hHigh hDiff hSliced hHigherIso hFirstIso


/-- The deterministic change in mass normalization, extracted from the earlier
private physical checkpoint. It uses the original ordered-noise dilation law. -/
theorem scaled_ball_law_join {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (d : ℕ) {t R V : ℝ} (ht : 0 < t) (hR : 2 ≤ R/Real.sqrt t)
    (U : ℝ → ℝ → Ω → ℝ)
    (hScale : μ.map (U t R) =
      μ.map (fun ω => (Real.sqrt t)^(d:ℝ)*U 1 (R/Real.sqrt t) ω))
    (hUt : Measurable (U t R)) (hU1 : Measurable (U 1 (R/Real.sqrt t))) :
    μ.map (scaledBallMass d U V t R) =
      μ.map (scaledBallMass d U V 1 (R/Real.sqrt t)) := by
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
  exact hm

theorem same_path_physical_short_time_w2
    {d : ℕ} (hd : 3 ≤ d) [NoAtoms (volume : Measure (Space d))]
    (ν : Measure (WienerPath d)) [IsProbabilityMeasure ν]
    {a D b C c B : ℝ} (_aCritical : a = ((d:ℝ)-2)/2) (K : CanonicalEstimates ν a D b C c B)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {t R V P : ℝ} (ht : 0 < t) (hR : 2 ≤ R/Real.sqrt t) (hV : 0 ≤ V) (hP : 0 ≤ P)
    (hFin : volume (ball (0:Space d) (R/Real.sqrt t)) ≠ ⊤)
    (hHalo : volume (ball (0:Space d) (2*(R/Real.sqrt t))) ≠ ⊤)
    (hVol : volume.real (ball (0:Space d) (R/Real.sqrt t)) = V*(R/Real.sqrt t)^(d:ℝ))
    (hRadialCore : IntegrableOn (higherMajor (d:=d) a D) (ball (0:Space d) 1))
    (hRadialFirst : IntegrableOn (firstMajor (d:=d) a D) (ball (0:Space d) 1))
    (hBare : IntegrableOn (bareKernel (d:=d) a) (ball (0:Space d) (2*(R/Real.sqrt t))))
    (hPolar : ∀ J : ℝ, (∫ z in ball (0:Space d) (2*(R/Real.sqrt t)) \ ball 0 1, J/‖z‖^4) =
        J*P*(∫ r : ℝ in (1:ℝ)..(2*(R/Real.sqrt t)), r^((d:ℝ)-5)))
    (U : ℝ → ℝ → Ω → ℝ) (G : Ω → ℝ)
    (hScale : μ.map (U t R) =
      μ.map (fun ω => (Real.sqrt t)^(d:ℝ)*U 1 (R/Real.sqrt t) ω))
    (hUt : Measurable (U t R)) (hU1 : Measurable (U 1 (R/Real.sqrt t)))
    (hX : Measurable (scaledBallMass d U V 1 (R/Real.sqrt t))) (hG : Measurable G)
    {v σ : ℝ≥0} (hv : 0 < v)
    (hgauss : μ.map G = gaussianReal 0 v)
    (hg2 : Integrable (fun ω => (G ω)^2) μ)
    (hgm : (∫ ω, (G ω)^2 ∂μ) = v)
    (hrem : Integrable (fun ω => (scaledBallMass d U V 1 (R/Real.sqrt t) ω-G ω)^2) μ)
    -- The raw per-order isometries on the same normalized endpoint chaos;
    -- no summed FK kernel covariance or Gaussian error is assumed.
    (varianceOrder : ℕ → ℝ)
    (hOrder : ∀ n : ℕ, 1 ≤ n →
      varianceOrder n = normalization d (R/Real.sqrt t) * ballCov volume (R/Real.sqrt t) (orderKernel ν a n))
    (hOrthog : HasSum (fun n : ℕ => varianceOrder (n+2)) (∫ ω, (scaledBallMass d U V 1 (R/Real.sqrt t) ω-G ω)^2 ∂μ))
    (hFirst : (v:ℝ) = varianceOrder 1)
    (hLimitVar : (σ:ℝ) = normalization d (R/Real.sqrt t) * ballCov volume (R/Real.sqrt t) (bareKernel (d:=d) a)) :
    wasserstein2 (μ.map (scaledBallMass d U V t R)) (gaussianReal 0 σ) ≤
      Real.sqrt (2*(kernelConstant d V (∫ z in ball (0:Space d) 1,higherMajor (d:=d) a D z) (higherK a D C c B*P)
        +kernelConstant d V (∫ z in ball (0:Space d) 1,firstMajor (d:=d) a D z) (a^2*b*P))) *
        Real.sqrt (varianceRate d (R/Real.sqrt t)) := by
  rw [scaled_ball_law_join μ d ht hR U hScale hUt hU1]
  exact same_path_unit_time_ordered_chaos_w2 hd ν K μ hR hV hP hFin hHalo hVol hRadialCore hRadialFirst
    hBare hPolar _ G hX hG hv hgauss hg2 hgm hrem varianceOrder hOrder hOrthog hFirst hLimitVar

end HardyCanonical
