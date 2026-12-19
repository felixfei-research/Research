import HardyCanonicalPath
import HardyChaosEndpoint

open MeasureTheory Set Metric
namespace HardyCanonical

set_option maxHeartbeats 600000

theorem integral_slice_rules {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (m : Measure E) [SFinite m]
    [m.IsAddLeftInvariant] [m.IsNegInvariant]
    (F : E → ℝ) (hf : Measurable F) {R : ℝ}
    (hBall : m (ball (0:E) R) ≠ ⊤)
    (hInt : IntegrableOn F (ball (0:E) (2*R)) m) :
    (∀ x ∈ ball (0:E) R, IntegrableOn (fun y => F (x-y)) (ball (0:E) R) m) ∧
    IntegrableOn (fun x => ∫ y in ball (0:E) R, F (x-y) ∂m) (ball (0:E) R) m := by
  let B := ball (0:E) R
  let S := ball (0:E) (2*R)
  have hB : MeasurableSet B := isOpen_ball.measurableSet
  have hs x (hx : x ∈ B) : B ⊆ (fun y => x-y) ⁻¹' S := by
    intro y hy
    have hx' : ‖x‖ < R := by simpa [B,Metric.mem_ball,dist_zero_right] using hx
    have hy' : ‖y‖ < R := by simpa [B,Metric.mem_ball,dist_zero_right] using hy
    have hh := (norm_sub_le x y).trans_lt (add_lt_add hx' hy')
    simpa [S, two_mul, Metric.mem_ball, dist_zero_right] using hh
  have hi x (hx : x ∈ B) : IntegrableOn (fun y => F (x-y)) B m := by
    have hm := (m.measurePreserving_sub_left x).integrableOn_comp_preimage
      (Homeomorph.subLeft x).measurableEmbedding (f := F) (s := S)
    exact (hm.2 hInt).mono_set (hs x hx)
  refine ⟨hi,?_⟩
  let L := ∫ z in S, |F z| ∂m
  have hh : IntegrableOn (fun _ : E => L) B m := integrableOn_const hBall
  have hMeas : Measurable (fun p : E × E => F (p.1-p.2)) :=
    hf.comp ((continuous_fst.sub continuous_snd).measurable)
  have hM : AEStronglyMeasurable (fun x => ∫ y in B, F (x-y) ∂m) (m.restrict B) :=
    (hMeas.stronglyMeasurable.integral_prod_right' (ν := m.restrict B)).aestronglyMeasurable
  apply Integrable.mono' hh hM
  filter_upwards [ae_restrict_mem hB] with x hx
  let e := (Homeomorph.subLeft x).toMeasurableEquiv
  have he : m.map e = m := (m.measurePreserving_sub_left x).map_eq
  have hiF : IntegrableOn (fun y => |F (x-y)|) (e ⁻¹' S) m := by
    have h := ((m.measurePreserving_sub_left x).integrableOn_comp_preimage e.measurableEmbedding
      (f := fun z => |F z|) (s := S)).2 hInt.abs
    simpa only [Function.comp_def] using h
  calc
    _ ≤ ∫ y in B, |F (x-y)| ∂m := by simpa [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := m.restrict B) (fun y => F (x-y)))
    _ ≤ ∫ y in e ⁻¹' S, |F (x-y)| ∂m :=
      setIntegral_mono_set hiF (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (Filter.Eventually.of_forall (hs x hx))
    _ = L := by
      change _ = ∫ z in S, |F z| ∂m
      calc
        _ = ∫ z in S, |F z| ∂m.map e := (setIntegral_map_equiv e (fun z => |F z|) S).symm
        _ = _ := by rw [he]

theorem assemble_kernel_inputs {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (m : Measure E) [SFinite m]
    [m.IsAddLeftInvariant] [m.IsNegInvariant]
    (F major : E → ℝ) (hF : Measurable F) (hn : ∀ z, 0 ≤ F z)
    (d : ℕ) {R P K : ℝ} (hR : 2 ≤ R) (hK : 0 ≤ K)
    (hBall : m (ball (0:E) R) ≠ ⊤) (hHalo : m (ball (0:E) (2*R)) ≠ ⊤)
    (hMaj : IntegrableOn major (ball (0:E) 1) m)
    (hCore : ∀ z ∈ ball (0:E) 1, F z ≤ major z)
    (hTail : ∀ z ∈ ball (0:E) (2*R) \ ball 0 1, F z ≤ K/‖z‖^4)
    (hPolar : (∫ z in ball (0:E) (2*R) \ ball 0 1, K/‖z‖^4 ∂m) =
        K*P*(∫ r : ℝ in (1:ℝ)..(2*R), r^((d:ℝ)-5))) :
    HardyShortTime.KernelInputs m d R P F (∫ z in ball (0:E) 1, major z ∂m) K := by
  let B := ball (0:E) 1
  let S := ball (0:E) (2*R)
  let H := S \ B
  have hB : MeasurableSet B := isOpen_ball.measurableSet
  have hH : MeasurableSet H := isOpen_ball.measurableSet.diff hB
  have hsub : B ⊆ S := ball_subset_ball (by linarith)
  have hU : B ∪ H = S := union_diff_cancel hsub
  have hTailI : IntegrableOn (fun z : E => K/‖z‖^4) H m := by
    have hfin : m H ≠ ⊤ := ne_top_of_le_ne_top hHalo (measure_mono diff_subset)
    apply Integrable.mono' (integrableOn_const (C := K) hfin)
      ((measurable_const.div (continuous_norm.measurable.pow_const (4:ℕ))).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem hH] with z hz
    have hz1 : 1 ≤ ‖z‖ := by
      have h := hz.2
      simpa [B,Metric.mem_ball,dist_zero_right,not_lt] using h
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_self hK (one_le_pow₀ hz1)
  have hFI : IntegrableOn F B m := by
    apply Integrable.mono' hMaj hF.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hB] with z hz
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hn z)] using hCore z hz
  have hFO : IntegrableOn F H m := by
    apply Integrable.mono' hTailI hF.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hH] with z hz
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hn z)] using hTail z hz
  have hi : IntegrableOn F S m := by rw [← hU, integrableOn_union]; exact ⟨hFI,hFO⟩
  have hMaj0 : 0 ≤ ∫ z in B, major z ∂m :=
    setIntegral_nonneg hB (fun z hz => (hn z).trans (hCore z hz))
  obtain ⟨hSlice,hDouble⟩ := integral_slice_rules m F hF hBall hi
  exact ⟨hn,hMaj0,hK,hi,hSlice,hDouble,setIntegral_mono_on hFI hMaj hB hCore,hTail,hTailI,hPolar⟩

end HardyCanonical
