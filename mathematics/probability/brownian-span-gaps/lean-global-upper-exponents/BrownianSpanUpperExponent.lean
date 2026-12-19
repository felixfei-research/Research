import BrownianSpanPartIIUpper
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace BrownianSpan

def WindowLongComponents (W : ℝ→ℝ) (pos : Bool) (ε : ℝ) (J : Set ℝ) :=
  {C : LongComponents W pos ε // Subtype.val '' closure C.val ⊆ J}

theorem window_count_le {W : ℝ→ℝ} {pos : Bool} {ε : ℝ} {J : Set ℝ}
    (h : Finite (LongComponents W pos ε)) :
    Finite (WindowLongComponents W pos ε J) ∧
    Nat.card (WindowLongComponents W pos ε J) ≤ Nat.card (LongComponents W pos ε) := by
  letI := h
  exact ⟨Finite.of_injective Subtype.val Subtype.val_injective,
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective⟩

theorem normalized_log_count {q : ℝ} (hq : 1<q) {n : ℕ} (hn : 0<n)
    (c : ℕ) (hc : (c:ℝ)<q^n+1) :
    Real.log (max 1 (c:ℝ)) / ((n:ℝ)*Real.log 2) ≤
      Real.log q / Real.log 2 + 1/(n:ℝ) := by
  have hq0 : 0<q := zero_lt_one.trans hq
  have hq1 := one_le_pow₀ hq.le (n := n)
  have hmax : max 1 (c:ℝ) ≤ 2*q^n := max_le (by linarith) (by linarith)
  have hlog := Real.log_le_log (show 0<max 1 (c:ℝ) from zero_lt_one.trans_le (le_max_left _ _)) hmax
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ hq0.ne'),Real.log_pow] at hlog
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hnr : 0<(n:ℝ) := by exact_mod_cast hn
  apply (div_le_iff₀ (mul_pos hnr hl)).2
  convert hlog using 1
  field_simp
  ring

theorem normalized_log_cover_and_windows {W : ℝ→ℝ} (hW : ContinuousOn W timeUnit)
    {q : ℝ} (hq : Real.sqrt 2<q) {n : ℕ} (hn : 0<n)
    {F : Finset (CellIdx n)} (hcard : (F.card:ℝ)<q^n) (hF : CoversLags W 0 F) :
    Real.log (max 1 (F.card:ℝ)) / ((n:ℝ)*Real.log 2) ≤
        Real.log q / Real.log 2 + 1/(n:ℝ) ∧
      ∀ (pos : Bool) (J : Set ℝ), Finite (WindowLongComponents W pos (invScale n) J) ∧
        Real.log (max 1 (Nat.card (WindowLongComponents W pos (invScale n) J) : ℝ)) /
          ((n:ℝ)*Real.log 2) ≤ Real.log q / Real.log 2 + 1/(n:ℝ) := by
  have hs : 1<Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hq1 := hs.trans hq
  refine ⟨normalized_log_count hq1 hn _ (by linarith),fun pos J => ?_⟩
  obtain ⟨hf,hG⟩ := actual_component_count hW F hF pos
  obtain ⟨hF',hW'⟩ := window_count_le (J := J) hf
  have hN := hW'.trans hG
  have hR : (Nat.card (WindowLongComponents W pos (invScale n) J):ℝ) ≤ (F.card:ℝ)+1 := by
    exact_mod_cast hN
  exact ⟨hF',normalized_log_count hq1 hn _ (by linarith)⟩


variable {Ω : Type*} [MeasurableSpace Ω]

theorem partII_global_upper_exponents (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Ω→ℝ→ℝ)
    (hB : ∀ x, ContinuousOn (B x) timeUnit)
    (hU : ∀ h : Lag, Measurable (fun x => upperInc (B x) h))
    (hL : ∀ h : Lag, Measurable (fun x => lowerInc (B x) h))
    (hmod : ∀ s : ℝ, 1/Real.sqrt 2<s → ∀ᵐ x ∂μ.prod (gaussianReal 0 1),
      ∀ᶠ n in atTop, modulusAt (addBridge B x) (invScale n) (s^n))
    (hm : ∀ sgn ∈ ({1,-1}:Set ℝ), ∀ n i, MeasurableSet (blockEvent (addBridge B) sgn n i))
    (hi : ∀ sgn ∈ ({1,-1}:Set ℝ), ∀ n,
      iIndepSet (fun i : Fin n => blockEvent (addBridge B) sgn n i) (μ.prod (gaussianReal 0 1)))
    (hp : ∀ sgn ∈ ({1,-1}:Set ℝ), ∀ n i, i<n →
      (μ.prod (gaussianReal 0 1)) (blockEvent (addBridge B) sgn n i) = (1:ℝ≥0∞)/4)
    :
    ∀ᵐ x ∂μ.prod (gaussianReal 0 1), ∀ δ : ℝ, 0<δ →
      ∀ᶠ n in atTop, ∃ F : Finset (CellIdx n), CoversLags (addBridge B x) 0 F ∧
        Real.log (max 1 (F.card:ℝ)) / ((n:ℝ)*Real.log 2) ≤ 1/2+δ ∧
        ∀ (pos : Bool) (J : Set ℝ),
          Finite (WindowLongComponents (addBridge B x) pos (invScale n) J) ∧
          Real.log (max 1 (Nat.card (WindowLongComponents (addBridge B x) pos
            (invScale n) J):ℝ)) / ((n:ℝ)*Real.log 2) ≤ 1/2+δ := by
  filter_upwards [partII_global_dyadic_upper μ B hB hU hL hmod hm hi hp] with x hx δ hδ
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hroot : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  let q := Real.sqrt 2 * Real.exp (δ*Real.log 2/2)
  have hq : Real.sqrt 2<q := lt_mul_of_one_lt_right hroot (Real.one_lt_exp_iff.2 (by positivity))
  have hqlog : Real.log q / Real.log 2 = 1/2+δ/2 := by
    dsimp [q]
    rw [Real.log_mul hroot.ne' (Real.exp_ne_zero _),Real.log_exp,Real.log_sqrt (by norm_num)]
    field_simp
  obtain ⟨N,hN⟩ := exists_nat_gt (2/δ)
  filter_upwards [hx q hq,eventually_ge_atTop N] with n hn hNn
  have hnn : (N:ℝ)≤(n:ℝ) := by exact_mod_cast hNn
  have hn0 : 0<(n:ℝ) := (show 0<2/δ by positivity).trans (hN.trans_le hnn)
  have hsmall : 1/(n:ℝ)≤δ/2 := by
    rw [div_le_iff₀ hn0]
    have hh := (div_lt_iff₀ hδ).1 (hN.trans_le hnn)
    nlinarith only [hh]
  have hnp : 0<n := by exact_mod_cast hn0
  obtain ⟨F,hcount,hcover,_⟩ := hn
  have hw : ContinuousOn (addBridge B x) timeUnit :=
    (hB _).add (continuous_const.mul continuous_id).continuousOn
  obtain ⟨hc,hwc⟩ := normalized_log_cover_and_windows hw hq hnp hcount hcover
  have hf : Real.log q / Real.log 2 + 1/(n:ℝ) ≤ 1/2+δ := by rw [hqlog]; linarith
  exact ⟨F,hcover,hc.trans hf,fun pos J => ⟨(hwc pos J).1,(hwc pos J).2.trans hf⟩⟩
end BrownianSpan
