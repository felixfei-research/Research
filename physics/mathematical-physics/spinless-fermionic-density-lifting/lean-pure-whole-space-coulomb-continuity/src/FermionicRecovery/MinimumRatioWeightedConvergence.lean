import FermionicRecovery.ExactMinimumRatioMasks
import FermionicCompactness.StrongPowerAndAEClosure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Actual asymptotic smallness of the two weighted defect ratios
On any a.e.-convergent subsequence the old-root ratio vanishes pointwise,
including the zero-root convention. The target-root ratio may equal one
at a zero; true zero-set locality makes its *gradient-weighted* energy
vanish. A subsequence criterion upgrades the result to the original
strong-root sequence without supplying pointwise convergence.
-/
open MeasureTheory Filter Set Function
open scoped Topology
namespace FermionicRecovery
open FermionicCompactness
set_option maxHeartbeats 1200000

theorem real_sequence_tendsto_of_all_subseq_have_tendsto_subseq (f : ℕ → ℝ) (L : ℝ)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ θ : ℕ → ℕ, StrictMono θ ∧
      Tendsto (fun k => f (φ (θ k))) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 L) := by
  classical
  by_contra hn
  rw [Metric.tendsto_atTop] at hn
  push_neg at hn
  obtain ⟨ε,hε,hBad⟩ := hn
  let next (n : ℕ) := Nat.find (hBad n)
  have hnext (n : ℕ) : n ≤ next n ∧ ε ≤ dist (f (next n)) L :=
    Nat.find_spec (hBad n)
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ m => next (m+1))
  have hφstep (k : ℕ) : φ k < φ (k+1) := by
    change φ k < next (φ k+1)
    exact (Nat.lt_succ_self _).trans_le (hnext _).1
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ hφstep
  have hεφ (k : ℕ) : ε ≤ dist (f (φ k)) L := by
    cases k with
    | zero => exact (hnext 0).2
    | succ k => exact (hnext (φ k+1)).2
  obtain ⟨θ,_,hθ⟩ := h φ hφ
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hθ ε hε
  exact (not_lt_of_ge (hεφ (θ N))) (hN N le_rfl)

section Ratios
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem literal_old_root_ratio_tendsto_zero
    (a : ℝ) (b : ℕ → ℝ) (ha : 0 ≤ a) (hB : Tendsto b atTop (𝓝 a)) :
    Tendsto (fun k => minimumDefectRatio a (b k)) atTop (𝓝 0) := by
  by_cases h : a = 0
  · subst a
    simpa only [minimumDefectRatio,div_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  · have hM := (((tendsto_const_nhds (x := a)).sub hB).max (tendsto_const_nhds (x := (0:ℝ)))).div_const a
    simpa only [minimumDefectRatio,sub_self,max_self,zero_div] using hM

theorem literal_target_root_ratio_tendsto_zero_off_root_zero
    (a : ℝ) (b : ℕ → ℝ) (ha : 0 < a) (hB : Tendsto b atTop (𝓝 a)) :
    Tendsto (fun k => minimumDefectRatio (b k) a) atTop (𝓝 0) := by
  have hM := ((hB.sub (tendsto_const_nhds (x := a))).max (tendsto_const_nhds (x := (0:ℝ)))).div
    hB ha.ne'
  simpa only [minimumDefectRatio,sub_self,max_self,zero_div] using hM

theorem literal_both_weighted_minimum_ratios_tendsto_zero
    (a : X → ℝ) (b : ℕ → X → ℝ) (q : X → ℝ) (dq : ℕ → X → ℝ)
    (ha : Measurable a) (hb : ∀ k, Measurable (b k))
    (ha₀ : ∀ x, 0 ≤ a x) (hb₀ : ∀ k x, 0 ≤ b k x)
    (ha₂ : Integrable (fun x => a x^2) μ) (hb₂ : ∀ k, Integrable (fun x => (b k x)^2) μ)
    (hq : Measurable q) (hdq : ∀ k, Measurable (dq k))
    (hq₂ : Integrable (fun x => q x^2) μ) (hdq₂ : ∀ k, Integrable (fun x => (dq k x)^2) μ)
    (hZ : ∀ᵐ x ∂μ, a x=0 → q x=0)
    (hAB : Tendsto (fun k => ∫ x, (b k x-a x)^2 ∂μ) atTop (𝓝 0))
    (hQ : Tendsto (fun k => ∫ x, (dq k x-q x)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, (minimumDefectRatio (a x) (b k x)*q x)^2 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun k => ∫ x, (minimumDefectRatio (b k x) (a x)*dq k x)^2 ∂μ) atTop (𝓝 0) := by
  let r (k : ℕ) (x : X) := minimumDefectRatio (a x) (b k x)
  let s (k : ℕ) (x : X) := minimumDefectRatio (b k x) (a x)
  have hrM (k : ℕ) : Measurable (r k) := ((ha.sub (hb k)).max measurable_const).div ha
  have hsM (k : ℕ) : Measurable (s k) := (((hb k).sub ha).max measurable_const).div (hb k)
  have hr (k : ℕ) (x : X) := literal_min_ratio_bounds (ha₀ x) (hb₀ k x)
  have hs (k : ℕ) (x : X) := literal_min_ratio_bounds (hb₀ k x) (ha₀ x)
  let hHa := (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mpr ha₂
  let hHb (k : ℕ) := (memLp_two_iff_integrable_sq (hb k).aestronglyMeasurable).mpr (hb₂ k)
  have hSub (φ : ℕ → ℕ) (hφ : StrictMono φ) :
      ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∀ᵐ x ∂μ,
        Tendsto (fun k => b (φ (θ k)) x) atTop (𝓝 (a x)) := by
    have hT := hAB.comp hφ.tendsto_atTop
    apply actual_L2_limit_has_ae_subsequence (b ∘ φ) a (fun k => hHb (φ k)) hHa
    simpa only [Function.comp_apply,Real.norm_eq_abs,sq_abs] using hT
  have hrSmall : Tendsto (fun k => ∫ x, (r k x*q x)^2 ∂μ) atTop (𝓝 0) := by
    apply real_sequence_tendsto_of_all_subseq_have_tendsto_subseq
    intro φ hφ
    obtain ⟨θ,hθ,hBefore⟩ := hSub φ hφ
    refine ⟨θ,hθ,?_⟩
    have hFM (k : ℕ) : AEStronglyMeasurable (fun x => (r (φ (θ k)) x*q x)^2) μ :=
      (((hrM _).mul hq).pow_const 2).aestronglyMeasurable
    have hB (k : ℕ) : ∀ᵐ x ∂μ, ‖(r (φ (θ k)) x*q x)^2‖ ≤ q x^2 :=
      Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _),mul_pow]
        exact (mul_le_mul_of_nonneg_right
          ((sq_le_sq₀ (hr _ x).1 zero_le_one).mpr (hr _ x).2) (sq_nonneg _)).trans_eq (by ring)
    have hF : ∀ᵐ x ∂μ, Tendsto (fun k => (r (φ (θ k)) x*q x)^2) atTop (𝓝 (0:ℝ)) := by
      filter_upwards [hBefore] with x hx
      simpa only [r,zero_mul,zero_pow (by decide : (2:ℕ)≠0)] using
        ((literal_old_root_ratio_tendsto_zero (a x) (fun k => b (φ (θ k)) x) (ha₀ x) hx).mul_const (q x)).pow 2
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence _ hFM hq₂ hB hF
  have hsSmall : Tendsto (fun k => ∫ x, (s k x*q x)^2 ∂μ) atTop (𝓝 0) := by
    apply real_sequence_tendsto_of_all_subseq_have_tendsto_subseq
    intro φ hφ
    obtain ⟨θ,hθ,hBefore⟩ := hSub φ hφ
    refine ⟨θ,hθ,?_⟩
    have hFM (k : ℕ) : AEStronglyMeasurable (fun x => (s (φ (θ k)) x*q x)^2) μ :=
      (((hsM _).mul hq).pow_const 2).aestronglyMeasurable
    have hB (k : ℕ) : ∀ᵐ x ∂μ, ‖(s (φ (θ k)) x*q x)^2‖ ≤ q x^2 :=
      Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _),mul_pow]
        exact (mul_le_mul_of_nonneg_right
          ((sq_le_sq₀ (hs _ x).1 zero_le_one).mpr (hs _ x).2) (sq_nonneg _)).trans_eq (by ring)
    have hF : ∀ᵐ x ∂μ, Tendsto (fun k => (s (φ (θ k)) x*q x)^2) atTop (𝓝 (0:ℝ)) := by
      filter_upwards [hBefore,hZ] with x hx hZero
      by_cases hax : a x = 0
      · simp only [hZero hax,mul_zero,zero_pow (by decide : (2:ℕ)≠0)]
        exact tendsto_const_nhds
      · have hPos := lt_of_le_of_ne (ha₀ x) (Ne.symm hax)
        simpa only [s,zero_mul,zero_pow (by decide : (2:ℕ)≠0)] using
          ((literal_target_root_ratio_tendsto_zero_off_root_zero (a x) (fun k => b (φ (θ k)) x)
            hPos hx).mul_const (q x)).pow 2
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence _ hFM hq₂ hB hF
  refine ⟨hrSmall,?_⟩
  have hD : Tendsto (fun k => 2*((∫ x, (s k x*q x)^2 ∂μ)+∫ x, (dq k x-q x)^2 ∂μ))
      atTop (𝓝 0) := by simpa only [zero_add,mul_zero] using (hsSmall.add hQ).const_mul (2:ℝ)
  apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) _ hD
  intro k
  have hSq (x : X) : s k x^2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ (hs k x).1 zero_le_one).mpr (hs k x).2
  have hI (f : X → ℝ) (hf : Measurable f) (hf₂ : Integrable (fun x => f x^2) μ) :
      Integrable (fun x => (s k x*f x)^2) μ := by
    apply hf₂.mono' (((hsM k).mul hf).pow_const 2).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _),mul_pow]
      exact (mul_le_mul_of_nonneg_right (hSq x) (sq_nonneg _)).trans_eq (one_mul _)
  let hLp := (memLp_two_iff_integrable_sq (hdq k).aestronglyMeasurable).mpr (hdq₂ k)
  let hLq := (memLp_two_iff_integrable_sq hq.aestronglyMeasurable).mpr hq₂
  have hSub₂ : Integrable (fun x => (dq k x-q x)^2) μ := (hLp.sub hLq).integrable_sq
  rw [← integral_add (hI q hq hq₂) hSub₂,← integral_const_mul]
  apply integral_mono (hI (dq k) (hdq k) (hdq₂ k))
    (((hI q hq hq₂).add hSub₂).const_mul _)
  intro x
  change (s k x*dq k x)^2 ≤ 2*((s k x*q x)^2+(dq k x-q x)^2)
  have hX : s k x*dq k x = s k x*q x+s k x*(dq k x-q x) := by ring
  rw [hX]
  have hCS := sq_nonneg (s k x*q x-s k x*(dq k x-q x))
  have hD := mul_le_mul_of_nonneg_right (hSq x) (sq_nonneg (dq k x-q x))
  nlinarith only [hCS,hD,show (s k x*(dq k x-q x))^2 = (s k x)^2*(dq k x-q x)^2 by ring]

end Ratios
end FermionicRecovery
