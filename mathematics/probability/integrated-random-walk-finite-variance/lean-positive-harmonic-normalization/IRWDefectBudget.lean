import IRWOccupation
import IRWRadius
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal
namespace IRWHarmonic

noncomputable def occupationMeasure (μ : Measure ℝ) [IsFiniteMeasure μ] (z : State) (N : ℕ) : Measure State :=
  ∑ j ∈ Finset.range N, killedStep μ j z

instance occupationFinite (μ : Measure ℝ) [IsFiniteMeasure μ] (z : State) (N : ℕ) :
    IsFiniteMeasure (occupationMeasure μ z N) := by
  unfold occupationMeasure
  induction N with
  | zero => simp; infer_instance
  | succ N ih =>
    rw [Finset.sum_range_succ]
    infer_instance

theorem occupationMeasure_real (μ : Measure ℝ) [IsFiniteMeasure μ] (z : State) (N : ℕ) (s : Set State) :
    (occupationMeasure μ z N).real s=∑ j∈Finset.range N,(killedStep μ j z).real s := by
  unfold Measure.real occupationMeasure
  rw [Measure.finset_sum_apply,ENNReal.toReal_sum]
  exact fun _ _=>measure_ne_top _ _

theorem occupation_box (μ : Measure ℝ) [IsFiniteMeasure μ] {z : State} {B R : ℝ}
    (hB : 0≤B) (hR : 1≤R)
    (hc : ∀ j,(killedStep μ j z).real (ball R)≤B*occupationWeight R j) (N : ℕ) :
    (occupationMeasure μ z N).real (ball R)≤5*B*R^(3/2:ℝ) := by
  rw [occupationMeasure_real]
  refine (Finset.sum_le_sum (fun j _=>hc j)).trans ?_
  rw [←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (actual_occupation_time_bound hR N) hB).trans_eq (by ring)

theorem finite_free_weight_sum (N : ℕ) :
    (∑ j∈Finset.range N, (1:ℝ)/((j:ℝ)+1)^2) ≤ 2 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    have ht (n : ℕ) :
        (∑ j∈Finset.range n, (1:ℝ)/((j:ℝ)+2)^2) ≤ 1 - 1/((n:ℝ)+1) := by
      induction n with
      | zero => norm_num
      | succ n ihn =>
        rw [Finset.sum_range_succ,Nat.cast_succ]
        have hN : 0<(n:ℝ)+1 := by positivity
        have hN' : 0<(n:ℝ)+2 := by positivity
        have hp : (1:ℝ)/((n:ℝ)+2)^2 ≤ 1/((n:ℝ)+1)-1/((n:ℝ)+2) := by
          have hi : (1:ℝ)/((n:ℝ)+2)^2≤1/(((n:ℝ)+1)*((n:ℝ)+2)) := by
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
          refine hi.trans_eq ?_
          field_simp
          <;> ring
        convert (show (∑ j∈Finset.range n,(1:ℝ)/((j:ℝ)+2)^2)+(1:ℝ)/((n:ℝ)+2)^2≤1-1/((n:ℝ)+2) by linarith) using 1 <;> ring_nf
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero,zero_add,one_pow,div_one,Nat.cast_succ]
    have hh := ht N
    simp only [show ∀ j : ℕ, (j:ℝ)+1+1=(j:ℝ)+2 by intro j; ring]
    linarith [show 0≤(1:ℝ)/((N:ℝ)+1) by positivity]

theorem free_box_budget (μ : Measure ℝ) [IsFiniteMeasure μ] {R L : ℝ}
    (hL : 0≤L) (hc : ∀ z j,(killedStep μ j z).real (ball R)≤L/((j:ℝ)+1)^2) :
    ∀ z N,(occupationMeasure μ z N).real (ball R)≤2*L := by
  intro z N
  rw [occupationMeasure_real]
  refine (Finset.sum_le_sum (fun j _=>hc z j)).trans ?_
  simp_rw [show ∀ t : ℝ,L/(t+1)^2=L*(1/(t+1)^2) by intro t; ring]
  rw [←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (finite_free_weight_sum N) hL).trans_eq (mul_comm _ _)

noncomputable def bandR (i : ℕ) : ℝ := 2^(i+1)
noncomputable def bandWeight (d : ℕ→ℝ) (i : ℕ) : ℝ := d i*(bandR i)^(3/2:ℝ)
noncomputable def envelope (d : ℕ→ℝ) (i : ℕ) (v : State) : ℝ :=
  (ball (bandR i)).indicator (fun _=>d i) v
noncomputable def tailWeight (d : ℕ→ℝ) (m : ℕ) : ℝ :=
  ∑' i : ℕ,bandWeight d (m+i)

theorem bandR_one (i : ℕ) : 1≤bandR i :=
  one_le_pow₀ (by norm_num : (1:ℝ)≤2)

theorem bandPower_one (i : ℕ) : 1≤(bandR i)^(3/2:ℝ) := by
  simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num : (0:ℝ)≤1)
    (bandR_one i) (by norm_num : 0≤(3/2:ℝ))

theorem envelope_nonneg {d : ℕ→ℝ} (hd : ∀ i,0≤d i) (i : ℕ) (v : State) :
    0≤envelope d i v := Set.indicator_nonneg (fun _ _=>hd i) _

theorem envelope_le_bandWeight {d : ℕ→ℝ} (hd : ∀ i,0≤d i) (i : ℕ) (v : State) :
    envelope d i v≤bandWeight d i := by
  unfold envelope
  have H : (ball (bandR i)).indicator (fun _ : State=>d i) v≤d i := by
    by_cases hv : v∈ball (bandR i)
    · simp [Set.indicator_of_mem hv]
    · simp [Set.indicator_of_notMem hv,hd i]
  refine H.trans ?_
  unfold bandWeight
  exact le_mul_of_one_le_right (hd i) (bandPower_one i)

theorem shifted_band_summable {d : ℕ→ℝ} (hs : Summable (bandWeight d)) (m : ℕ) :
    Summable (fun i=>bandWeight d (m+i)) := by
  simpa [Nat.add_comm] using (summable_nat_add_iff m).2 hs

theorem tail_weight_zero {d : ℕ→ℝ} (hs : Summable (bandWeight d)) :
    Tendsto (tailWeight d) atTop (𝓝 0) := by
  have ht : Tendsto (fun m : ℕ => (∑' i,bandWeight d i)-∑ i∈Finset.range m,bandWeight d i) atTop
      (𝓝 ((∑' i,bandWeight d i)-(∑' i,bandWeight d i))) :=
    tendsto_const_nhds.sub hs.hasSum.tendsto_sum_nat
  have he (m : ℕ) : tailWeight d m = (∑' i,bandWeight d i)-∑ i∈Finset.range m,bandWeight d i := by
    -- Split the original series at the original cutoff m, not at a subsequence of shell masses.
    have H' := hs.sum_add_tsum_nat_add m
    unfold tailWeight
    simp_rw [Nat.add_comm m _]
    linarith
  simpa only [←he,sub_self] using ht

theorem envelope_summable {d : ℕ→ℝ} (hd : ∀ i,0≤d i) (hs : Summable (bandWeight d))
    (m : ℕ) (v : State) : Summable (fun i=>envelope d (m+i) v) :=
  Summable.of_nonneg_of_le (fun i=>envelope_nonneg hd _ _) (fun i=>envelope_le_bandWeight hd _ _)
    (shifted_band_summable hs m)

theorem dyadic_defect_pointwise (f : State→ℝ) {d : ℕ→ℝ} (hd : ∀ i,0≤d i)
    (hs : Summable (bandWeight d)) (m : ℕ) {L : ℝ} (hL : 0≤L)
    (hSmall : ∀ v∈ball (2^m),|f v|≤L)
    (hBand : ∀ (i : ℕ) (v : State), ((2:ℝ)^i < radius v) → (radius v ≤ bandR i) → |f v|≤d i)
    (v : State) :
    |f v|≤(ball (2^m)).indicator (fun _=>L) v+∑' i,envelope d (m+i) v := by
  have H := envelope_summable hd hs m v
  by_cases hv : v∈ball (2^m)
  · rw [Set.indicator_of_mem hv]
    exact (hSmall v hv).trans (le_add_of_nonneg_right (tsum_nonneg fun i=>envelope_nonneg hd _ _))
  · obtain ⟨i,hi,h'i⟩ := dyadic_cover v m hv
    rw [Set.indicator_of_notMem hv,zero_add]
    refine (hBand (m+i) v hi h'i).trans ?_
    have hterm := H.le_tsum i (fun j _=>envelope_nonneg hd (m+j) v)
    simpa [envelope,Set.indicator_of_mem (show v∈ball (bandR (m+i)) from h'i)] using hterm

theorem dyadic_integral_bound (ν : Measure State) [IsFiniteMeasure ν] (f : State→ℝ)
    (hf : Integrable f ν) {d : ℕ→ℝ} (hd : ∀ i,0≤d i)
    (hs : Summable (bandWeight d)) (m : ℕ) {L A B : ℝ}
    (hL : 0≤L) (hA : 0≤A) (hB : 0≤B)
    (hSmall : ∀ v∈ball (2^m),|f v|≤L)
    (hBand : ∀ (i : ℕ) (v : State), ((2:ℝ)^i < radius v) → (radius v ≤ bandR i) → |f v|≤d i)
    (hSmallOcc : ν.real (ball (2^m))≤A)
    (hBandOcc : ∀ i,ν.real (ball (bandR i))≤B*(bandR i)^(3/2:ℝ)) :
    (∫ v,|f v| ∂ν)≤L*A+B*tailWeight d m := by
  let g : ℕ→State→ℝ := fun i=>envelope d (m+i)
  have hg i : Measurable (g i) := measurable_const.indicator (ball_measurable _)
  have hgI i : Integrable (g i) ν := (integrable_const _).indicator (ball_measurable _)
  have hdom v : (∑' i,g i v)≤tailWeight d m := Summable.tsum_le_tsum
    (fun i=>envelope_le_bandWeight hd _ _) (envelope_summable hd hs m v) (shifted_band_summable hs m)
  have hgm : Measurable (fun v=>∑' i,g i v) := measurable_of_tendsto_metrizable
    (fun n=>Finset.measurable_sum _ (fun i _=>hg i))
    (tendsto_pi_nhds.2 (fun v=>(envelope_summable hd hs m v).hasSum.tendsto_sum_nat))
  have htI : Integrable (fun v=>∑' i,g i v) ν := (integrable_const (tailWeight d m)).mono'
    hgm.aestronglyMeasurable (Filter.Eventually.of_forall (fun v=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤∑' i,g i v from tsum_nonneg fun i=>envelope_nonneg hd _ _)]
      exact hdom v))
  have hEach (i : ℕ) : (∫ v,g i v ∂ν)=d (m+i)*ν.real (ball (bandR (m+i))) := by
    simp [g,envelope,integral_indicator (ball_measurable _),setIntegral_const,mul_comm]
  have hInt (i : ℕ) : (∫ v,‖g i v‖ ∂ν)=(∫ v,g i v ∂ν) := by
    simp only [Real.norm_eq_abs,abs_of_nonneg (envelope_nonneg hd _ _),g]
  have hEachLe (i : ℕ) : (∫ v,g i v ∂ν)≤B*bandWeight d (m+i) := by
    rw [hEach,bandWeight]
    exact (mul_le_mul_of_nonneg_left (hBandOcc _) (hd _)).trans_eq (by ring)
  have hiS : Summable (fun i=>∫ v,‖g i v‖ ∂ν) := Summable.of_nonneg_of_le
    (fun _=>integral_nonneg fun _=>norm_nonneg _)
    (fun i=>by rw [hInt]; exact hEachLe i) ((shifted_band_summable hs m).mul_left B)
  have hSum : (∫ v,∑' i,g i v ∂ν)≤B*tailWeight d m := by
    rw [←integral_tsum_of_summable_integral_norm hgI hiS,tailWeight,←tsum_mul_left]
    exact Summable.tsum_le_tsum hEachLe
      (hiS.congr (fun i=>hInt i)) ((shifted_band_summable hs m).mul_left B)
  have hLI : Integrable ((ball (2^m)).indicator (fun _=>L)) ν :=
    (integrable_const _).indicator (ball_measurable _)
  have HF := integral_mono hf.abs (hLI.add htI)
    (dyadic_defect_pointwise f hd hs m hL hSmall hBand)
  simp only [Pi.add_apply] at HF
  rw [integral_add hLI htI,integral_indicator (ball_measurable _),setIntegral_const,smul_eq_mul] at HF
  linarith [mul_le_mul_of_nonneg_right hSmallOcc hL]

end IRWHarmonic

