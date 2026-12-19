import XuWedgeStrictEvent

open MeasureTheory Set
open scoped ENNReal
namespace XuLargeN

noncomputable def killedWedgePayoff (m : ℝ) (B C : ℝ→ℝ)
    (H : WedgePhase → ℝ) (z : WedgePhase) : ℝ := by
  classical
  exact if survivesWedge m (phasePosition B C z) then H (phaseTerminal B C z) else 0

noncomputable def killedWedgeMean {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (m : ℝ) (B C : Ω→ℝ→ℝ)
    (H : WedgePhase → ℝ) (z : WedgePhase) : ℝ :=
  ∫ ω, killedWedgePayoff m (B ω) (C ω) H z ∂μ

theorem survivesWedge_le {m M : ℝ} (h : m≤M) {P : ℝ→ℝ×ℝ} (hP : survivesWedge m P) :
    survivesWedge M P := by
  intro t ht
  obtain ⟨a,b⟩ := hP t ht
  exact ⟨a,b.trans_le (mul_le_mul_of_nonneg_right h a.le)⟩

theorem true_killed_payoff_le {m M : ℝ} (h : m≤M) (B C : ℝ→ℝ)
    (H : WedgePhase→ℝ) (H0 : ∀ z,0≤H z) (z : WedgePhase) :
    killedWedgePayoff m B C H z ≤ killedWedgePayoff M B C H z := by
  classical
  unfold killedWedgePayoff
  by_cases hn : survivesWedge m (phasePosition B C z)
  · simp [hn, survivesWedge_le h hn]
  · by_cases hN : survivesWedge M (phasePosition B C z) <;> simp [hn,hN,H0]

/-- Xu–Schwarz Theorem 2 strict comparison, with the separately stated Theorem 1
principal amplitude and left measure (and their integrability) explicitly supplied.
Both time-one operators are the actual common-driver killed kinetic OU expectation. -/
theorem actual_wedge_exponent_strict_decrease {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (B C : Ω→ℝ→ℝ) (hB : ∀ ω, Continuous (B ω)) (hC : ∀ ω, Continuous (C ω))
    (hb : IndependentBrownianSupport μ B C) {m M : ℝ} (hm : 0<m) (hml : m<M)
    (θsmall θbig : ℝ) (H : WedgePhase→ℝ)
    (H0 : ∀ z,0≤H z) (Hp : ∀ z, actualSlopeWedge M z.1 → 0<H z)
    (ν : Measure WedgePhase)
    (full : ∀ U : Set WedgePhase, IsOpen U → Nonempty U → (∀ z∈U,actualSlopeWedge m z.1) → 0<ν U)
    (HI : Integrable H ν)
    (rowSmall : ∀ z, Integrable (fun ω => killedWedgePayoff m (B ω) (C ω) H z) μ)
    (rowBig : ∀ z, Integrable (fun ω => killedWedgePayoff M (B ω) (C ω) H z) μ)
    (meanSmallI : Integrable (killedWedgeMean μ m B C H) ν)
    (meanBigI : Integrable (killedWedgeMean μ M B C H) ν)
    (eigRight : ∀ᵐ z ∂ν, killedWedgeMean μ M B C H z = Real.exp (-θbig)*H z)
    (eigLeft : (∫ z, killedWedgeMean μ m B C H z ∂ν) =
      Real.exp (-θsmall)*(∫ z,H z ∂ν)) :
    θbig < θsmall := by
  classical
  obtain ⟨U, Uo, Ue, Us, event⟩ := actual_wedge_detour_positive μ B C hB hC hb hm hml
  have hνU := full U Uo ⟨_,Ue⟩ Us
  have HS : 0<∫ z, H z ∂ν := (integral_pos_iff_support_of_nonneg H0 HI).mpr
    (hνU.trans_le (measure_mono fun z hz => (Hp z (by
      obtain ⟨h1,h2⟩ := Us z hz
      exact ⟨h1,h2.trans_le (mul_le_mul_of_nonneg_right hml.le h1.le)⟩)).ne'))
  have means (z : WedgePhase) : killedWedgeMean μ m B C H z ≤ killedWedgeMean μ M B C H z :=
    integral_mono (rowSmall z) (rowBig z) (fun ω => true_killed_payoff_le hml.le (B ω) (C ω) H H0 z)
  have meansStrict (z : WedgePhase) (hz : z∈U) :
      killedWedgeMean μ m B C H z < killedWedgeMean μ M B C H z := by
    let d := fun ω => killedWedgePayoff M (B ω) (C ω) H z - killedWedgePayoff m (B ω) (C ω) H z
    have d0 : 0 ≤ d := fun ω => sub_nonneg.mpr (true_killed_payoff_le hml.le (B ω) (C ω) H H0 z)
    have dI : Integrable d μ := (rowBig z).sub (rowSmall z)
    have ds : 0<μ (Function.support d) := (event z hz).trans_le (measure_mono (by
      intro ω hω
      have he : 0 < H (phaseTerminal (B ω) (C ω) z) :=
        Hp _ (hω.1 1 (by constructor <;> norm_num))
      exact ne_of_gt (by change 0 < d ω; simpa [d,killedWedgePayoff,hω.1,hω.2.1] using he)))
    have hP := (integral_pos_iff_support_of_nonneg d0 dI).mpr ds
    unfold killedWedgeMean
    exact sub_pos.mp (by simpa [d,integral_sub (rowBig z) (rowSmall z)] using hP)
  let D := fun z => killedWedgeMean μ M B C H z - killedWedgeMean μ m B C H z
  have D0 : 0 ≤ D := fun z => sub_nonneg.mpr (means z)
  have DI : Integrable D ν := meanBigI.sub meanSmallI
  have hD : 0 < ν (Function.support D) :=
    hνU.trans_le (measure_mono fun z hz => ne_of_gt (sub_pos.mpr (meansStrict z hz)))
  have J := (integral_pos_iff_support_of_nonneg D0 DI).mpr hD
  have P : (∫ z, killedWedgeMean μ M B C H z ∂ν) =
      Real.exp (-θbig)*(∫ z,H z ∂ν) := by
    rw [integral_congr_ae eigRight,integral_const_mul]
  have Pos : Real.exp (-θsmall)*(∫ z,H z ∂ν) < Real.exp (-θbig)*(∫ z,H z ∂ν) := by
    apply sub_pos.mp
    simpa [D,integral_sub meanBigI meanSmallI,P,eigLeft] using J
  have HH := (mul_lt_mul_iff_left₀ HS).mp Pos
  have ee := Real.exp_lt_exp.mp HH
  linarith

#print axioms actual_wedge_exponent_strict_decrease
end XuLargeN
