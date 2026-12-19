import AABScoreAdapted
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1800000

theorem square_bounded_martingale_submartingale {Ω : Type*} [MeasurableSpace Ω]
    (m : Measure Ω) [IsFiniteMeasure m] (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    (f : ℕ → Ω → ℝ) (hf : Martingale f ℱ m)
    (L : ℕ → ℝ) (hb : ∀ i u, ‖f i u‖ ≤ L i) :
    Submartingale (fun i u => (f i u)^2) ℱ m := by
  have hsm (i : ℕ) : StronglyMeasurable[ℱ i] (fun u => (f i u)^2) := by
    simpa only [pow_two,Pi.mul_apply] using (hf.adapted i).mul (hf.adapted i)
  have hs (i : ℕ) : Integrable (fun u => (f i u)^2) m := by
    refine Integrable.of_bound ((hsm i).mono (ℱ.le i)).aestronglyMeasurable ((L i)^2)
      (ae_of_all _ (fun u => ?_))
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb i u) 2
  refine ⟨hsm, ?_, hs⟩
  intro i j hij
  let x := f i
  let y := f j
  have hxy : Integrable (x * y) m := by
    refine Integrable.of_bound ((hf.integrable i).aestronglyMeasurable.mul (hf.integrable j).aestronglyMeasurable)
      (L i * L j) (ae_of_all _ (fun u => ?_))
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul (hb i u) (hb j u) (norm_nonneg _) ((norm_nonneg (x u)).trans (hb i u))
  have hpull := condExp_mul_of_stronglyMeasurable_left (m:=ℱ i) (hf.adapted i) hxy (hf.integrable j)
  have hma := hf.2 i j hij
  have hce := condExp_of_stronglyMeasurable (ℱ.le i) (hsm i) (hs i)
  have hm : m[fun u => 2*(x u*y u)-(x u)^2|ℱ i] ≤ᵐ[m] m[fun u => (y u)^2|ℱ i] := by
    exact condExp_mono ((hxy.const_mul 2).sub (hs i)) (hs j)
      (ae_of_all _ (fun u => by nlinarith only [sq_nonneg (y u-x u)]))
  have hsub := condExp_sub (m:=ℱ i) (hxy.const_mul 2) (hs i)
  have hmul := condExp_smul (μ:=m) (2:ℝ) (x * y) (ℱ i)
  filter_upwards [hm,Filter.EventuallyEq.of_eq hce,hpull,hma,hsub,hmul] with u hu hu1 hu2 hu3 hu4 hu5
  change (x u)^2 ≤ (m[fun u => (y u)^2|ℱ i]) u
  change (m[fun u => 2*(x u*y u)-(x u)^2|ℱ i]) u ≤ _ at hu
  change (m[fun u => 2*(x u*y u)-(x u)^2|ℱ i]) u =
      (m[fun u => 2*(x u*y u)|ℱ i]) u - (m[fun u => (x u)^2|ℱ i]) u at hu4
  change (m[fun u => 2*(x u*y u)|ℱ i]) u = 2*(m[x*y|ℱ i]) u at hu5
  change (m[x*y|ℱ i]) u = x u * (m[y|ℱ i]) u at hu2
  rw [hu4,hu5,hu2,hu3,hu1] at hu
  nlinarith only [hu]

variable {E : Type*} [Fintype E]

theorem actual_replay_MST_grid_maximal (τ : ℕ → ℝ) (hτ : Monotone τ)
    (h0 : ∀ i, 0 ≤ τ i) (h1 : ∀ i, τ i < 1) (k : ℕ)
    (n : ℕ) (hn : 0 < n) (hcard : Fintype.card E ≤ n^2)
    (F : Replay E) (hF : ∀ e, Measurable (F e))
    (A M : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hMn : M ≤ n)
    (hbound : ∀ e z, ‖F e z‖ ≤ A/n)
    (hcut : ∀ e a u w, M/n < w → F e (a,u,w) = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ENNReal.ofReal (ε^2) *
      genuineMarkedArrival E {u | ∃ i ≤ k, ε ≤ ‖replayTerminalError (τ i) F u‖} ≤
        ENNReal.ofReal (A^2*M/n) := by
  let m := genuineMarkedArrival E
  let f (i : ℕ) := replayTerminalError (τ i) F
  let J : ℝ≥0 := ⟨ε^2,sq_nonneg _⟩
  let S : Set (OfferSample E) := {u | (J:ℝ) ≤
    (Finset.range (k+1)).sup' nonempty_range_add_one (fun i => (f i u)^2)}
  let ℱ := sampledMarkedFiltration E τ hτ
  have hC : 0 ≤ A/(n:ℝ) := div_nonneg hA (Nat.cast_nonneg _)
  have hm : Martingale f ℱ m := actual_sampled_replay_martingale τ hτ h0 h1 F hF _ hC hbound
  have hs : Submartingale (fun i u => (f i u)^2) ℱ m :=
    square_bounded_martingale_submartingale m ℱ f hm (fun i => replayLeftBound E (τ i) (A/n))
      (fun i u => replayTerminalError_norm_le _ (h0 i) (h1 i) F _ hC hbound u)
  have hsub : {u | ∃ i ≤ k,ε ≤ ‖f i u‖} ⊆ S := by
    rintro u ⟨i,hi,hei⟩
    change ε^2 ≤ _
    have hp : ε^2 ≤ (f i u)^2 := by
      rw [← sq_abs (f i u)]
      exact pow_le_pow_left₀ hε.le (by simpa only [Real.norm_eq_abs] using hei) 2
    exact hp.trans (Finset.le_sup' (s:=Finset.range (k+1)) (f:=fun i => (f i u)^2)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  have hd := maximal_ineq hs (fun i u => sq_nonneg _) (ε:=J) k
  have hd' : ENNReal.ofReal (ε^2) * m S ≤ ENNReal.ofReal (∫ u in S,(f k u)^2 ∂m) := by
    have hJ : (J:ℝ≥0∞) = ENNReal.ofReal (ε^2) := (ENNReal.ofReal_eq_coe_nnreal (sq_nonneg ε)).symm
    rw [← hJ]
    exact hd
  have he : (∫ u in S,(f k u)^2 ∂m) ≤ A^2*M/n :=
    (setIntegral_le_integral (hs.integrable k) (ae_of_all _ (fun u => sq_nonneg (f k u)))).trans
      (actual_replay_MST_Terminal_L2 (τ k) (h0 k) (h1 k) n hn hcard F hF A M hA hM hMn hbound hcut)
  exact ((mul_le_mul_left' (measure_mono hsub) _).trans hd').trans (ENNReal.ofReal_le_ofReal he)

#print axioms actual_replay_MST_grid_maximal
#print axioms square_bounded_martingale_submartingale
end AABFluid
