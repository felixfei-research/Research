import BrownianSpanCountTail
open Set Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
namespace BrownianSpan
variable {Ω : Type*} [MeasurableSpace Ω]

def CoversLags (W : ℝ→ℝ) (a : ℝ) {n : ℕ} (F : Finset (CellIdx n)) : Prop :=
  ∀ h : Lag, h∈frontier (spanSet W) → a≤(h:ℝ) → ∃ i∈F, (h:ℝ)∈cell i

theorem local_dyad_upper (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Ω→ℝ→ℝ)
    (hB : ∀ x, ContinuousOn (B x) timeUnit)
    (hU : ∀ h : Lag, Measurable (fun x => upperInc (B x) h))
    (hL : ∀ h : Lag, Measurable (fun x => lowerInc (B x) h))
    (hmod : ∀ s : ℝ, 1/Real.sqrt 2<s → ∀ᵐ x ∂μ.prod (gaussianReal 0 1),
      ∀ᶠ n in atTop, modulusAt (addBridge B x) (invScale n) (s^n))
    {a q : ℝ} (ha : 0<a) (hq : Real.sqrt 2<q) :
    ∀ᵐ x ∂μ.prod (gaussianReal 0 1), ∀ᶠ n in atTop,
      ∃ F : Finset (CellIdx n), (F.card:ℝ) < q^n ∧ CoversLags (addBridge B x) a F := by
  let s := (Real.sqrt 2+q)/4
  have hh : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs1 : 1/Real.sqrt 2<s := by
    have hsq : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
    rw [div_lt_iff₀ hh]
    dsimp [s]
    nlinarith [mul_lt_mul_of_pos_right hq hh]
  have hs0 : 0≤s := (show 0 < 1/Real.sqrt 2 by positivity).le.trans hs1.le
  have hsq : 2*s<q := by dsimp [s]; linarith
  filter_upwards [eventual_candidate_count μ B hB hU hL ha hs0 (hh.trans hq) hsq,hmod s hs1] with x hx hm
  filter_upwards [hx,hm] with n hc hm
  have hw : ContinuousOn (addBridge B x) timeUnit :=
    (hB _).add (continuous_const.mul continuous_id).continuousOn
  exact ⟨endpointCandidates (addBridge B x) a (s^n) n,hc,
    fun _ hh ha => boundary_dyad_candidates hw a (s^n) n hm hh ha⟩

/-- Fixed rational cofinal probes give the claimed simultaneous window bound. -/
theorem all_local_dyad_upper (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Ω→ℝ→ℝ)
    (hB : ∀ x, ContinuousOn (B x) timeUnit)
    (hU : ∀ h : Lag, Measurable (fun x => upperInc (B x) h))
    (hL : ∀ h : Lag, Measurable (fun x => lowerInc (B x) h))
    (hmod : ∀ s : ℝ, 1/Real.sqrt 2<s → ∀ᵐ x ∂μ.prod (gaussianReal 0 1),
      ∀ᶠ n in atTop, modulusAt (addBridge B x) (invScale n) (s^n)) :
    ∀ᵐ x ∂μ.prod (gaussianReal 0 1), ∀ a q : ℝ, 0<a → Real.sqrt 2<q →
      ∀ᶠ n in atTop, ∃ F : Finset (CellIdx n), (F.card:ℝ) < q^n ∧
        CoversLags (addBridge B x) a F := by
  let a0 (j : ℕ) : ℝ := 1/((j:ℝ)+1)
  let q0 (j : ℕ) : ℝ := Real.sqrt 2+a0 j
  have hapos (j) : 0<a0 j := by dsimp [a0]; positivity
  have H (j : ℕ) := local_dyad_upper μ B hB hU hL hmod (hapos j)
    (show Real.sqrt 2<q0 j from lt_add_of_pos_right _ (hapos j))
  filter_upwards [ae_all_iff.2 H] with x hx a q ha hq
  let b := min a (q-Real.sqrt 2)
  have hb : 0<b := lt_min ha (sub_pos.2 hq)
  obtain ⟨j,hj⟩ := exists_nat_gt (1/b)
  have hj0 : 0<((j:ℝ)+1) := by positivity
  have hbnd : a0 j≤b := by
    dsimp [a0]
    rw [div_le_iff₀ hj0]
    have hj' := (div_lt_iff₀ hb).1 hj
    nlinarith only [hj',hb]
  have ha' : a0 j≤a := hbnd.trans (min_le_left _ _)
  have hq' : q0 j≤q := by
    have hh := hbnd.trans (min_le_right a (q-Real.sqrt 2))
    dsimp [q0]
    linarith
  filter_upwards [hx j] with n hn
  obtain ⟨F,hF,hFF⟩ := hn
  exact ⟨F,hF.trans_le (pow_le_pow_left₀ (by dsimp [q0]; positivity) hq' _),
    fun h hh hha => hFF h hh (ha'.trans hha)⟩
end BrownianSpan
