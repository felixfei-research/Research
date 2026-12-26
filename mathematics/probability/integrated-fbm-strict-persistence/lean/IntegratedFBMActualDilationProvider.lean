import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set Filter
open scoped Topology BigOperators

namespace IntegratedFBM

/-- Uniform time-dilation comparison, the strictness step after the
Lamperti spectral formulas. The hypotheses are the pointwise strict order,
the two quadratic expansions, and their unequal power tails. Neither a
uniform annular gap nor a pre-existing dilation is an input. -/
theorem strict_spectral_dilation_of_quadratic_and_power_bounds
    (A₁ A₂ : ℝ → ℝ) (hc₁ : Continuous A₁) (hc₂ : Continuous A₂)
    {a₁ a₂ C₁ C₂ δ₀ T c₁ c₂ p₁ p₂ : ℝ}
    (ha : a₂ < a₁) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hδ₀ : 0 < δ₀)
    (hT : 0 < T) (hconst₁ : 0 < c₁) (hconst₂ : 0 < c₂)
    (hp₁ : 0 ≤ p₁) (hp : p₁ < p₂)
    (hStrict : ∀ x, x ≠ 0 → A₂ x < A₁ x)
    (hNear₁ : ∀ x, |x| ≤ δ₀ →
      |A₁ x - (1 + a₁ * x ^ 2)| ≤ C₁ * |x| ^ 4)
    (hNear₂ : ∀ x, |x| ≤ δ₀ →
      |A₂ x - (1 + a₂ * x ^ 2)| ≤ C₂ * |x| ^ 4)
    (hTail₁ : ∀ x, T ≤ |x| → c₁ * |x| ^ (-p₁) ≤ A₁ x)
    (hTail₂ : ∀ x, T ≤ |x| → A₂ x ≤ c₂ * |x| ^ (-p₂)) :
    ∃ s : ℝ, 1 < s ∧ s ≤ 2 ∧ ∀ x, A₂ (x / s) ≤ A₁ x := by
  let g : ℝ := (a₁ - a₂) / 2
  have hg : 0 < g := by dsimp [g]; linarith
  have hC : 0 ≤ C₁ + C₂ := add_nonneg hC₁ hC₂
  have hCpos : 0 < C₁ + C₂ + 1 := by linarith
  let δ : ℝ := min δ₀ (min 1 (g / (C₁ + C₂ + 1)))
  have hδ : 0 < δ := lt_min hδ₀ (lt_min zero_lt_one (div_pos hg hCpos))
  have hδbase : δ ≤ δ₀ := min_le_left _ _
  have hδone : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδg : δ ≤ g / (C₁ + C₂ + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hlocal (s x : ℝ) (hs : 1 ≤ s) (hsg : g ≤ a₁ - a₂ / s ^ 2)
      (hx : |x| ≤ δ) : A₂ (x / s) ≤ A₁ x := by
    have hspos : 0 < s := zero_lt_one.trans_le hs
    have hAbs : |x / s| ≤ |x| := by
      rw [abs_div, abs_of_pos hspos]
      exact div_le_self (abs_nonneg x) hs
    have h1 := (abs_le.mp (hNear₁ x (hx.trans hδbase))).1
    have h2 := (abs_le.mp (hNear₂ (x / s) (hAbs.trans (hx.trans hδbase)))).2
    have hp4 : |x / s| ^ 4 ≤ |x| ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hAbs 4
    have h2' := h2.trans (mul_le_mul_of_nonneg_left hp4 hC₂)
    have hx2 : |x| ^ 2 ≤ δ := by
      calc
        _ = |x| * |x| := pow_two _
        _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left (hx.trans hδone) (abs_nonneg x)
        _ = |x| := mul_one _
        _ ≤ δ := hx
    have hδprod : δ * (C₁ + C₂ + 1) ≤ g := (le_div_iff₀ hCpos).mp hδg
    have hCoeff : (C₁ + C₂) * |x| ^ 2 ≤ g := by
      calc
        _ ≤ (C₁ + C₂) * δ := mul_le_mul_of_nonneg_left hx2 hC
        _ ≤ (C₁ + C₂ + 1) * δ :=
          mul_le_mul_of_nonneg_right (by linarith) hδ.le
        _ = δ * (C₁ + C₂ + 1) := mul_comm _ _
        _ ≤ g := hδprod
    have hErr : (C₁ + C₂) * |x| ^ 4 ≤ g * x ^ 2 := by
      calc
        _ = ((C₁ + C₂) * |x| ^ 2) * |x| ^ 2 := by ring
        _ ≤ g * |x| ^ 2 := mul_le_mul_of_nonneg_right hCoeff (sq_nonneg _)
        _ = g * x ^ 2 := by rw [sq_abs]
    have hQuad : g * x ^ 2 ≤ a₁ * x ^ 2 - a₂ * (x / s) ^ 2 := by
      calc
        _ ≤ (a₁ - a₂ / s ^ 2) * x ^ 2 :=
          mul_le_mul_of_nonneg_right hsg (sq_nonneg _)
        _ = _ := by rw [div_pow]; ring
    linarith only [h1, h2', hErr, hQuad]

  let C : ℝ := c₂ * (2 : ℝ) ^ p₂
  have hpow : ∀ᶠ u : ℝ in atTop, C / c₁ ≤ u ^ (p₂ - p₁) :=
    (tendsto_rpow_atTop (sub_pos.mpr hp)).eventually_ge_atTop (C / c₁)
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hpow
  let R : ℝ := max (max 1 (2 * T)) R₁
  have hRone : 1 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hTR : 2 * T ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hR₁R : R₁ ≤ R := le_max_right _ _
  have htail (s x : ℝ) (hs : 1 ≤ s) (hs' : s ≤ 2)
      (hx : R ≤ |x|) : A₂ (x / s) ≤ A₁ x := by
    have hspos : 0 < s := zero_lt_one.trans_le hs
    have hxpos : 0 < |x| := zero_lt_one.trans_le (hRone.trans hx)
    have hTx : T ≤ |x| := (show T ≤ 2 * T by linarith).trans (hTR.trans hx)
    have hTs : T ≤ |x / s| := by
      rw [abs_div, abs_of_pos hspos, le_div_iff₀ hspos]
      calc
        T * s ≤ T * 2 := mul_le_mul_of_nonneg_left hs' hT.le
        _ = 2 * T := mul_comm _ _
        _ ≤ |x| := hTR.trans hx
    have hratio : C / c₁ ≤ |x| ^ (p₂ - p₁) := hR₁ _ (hR₁R.trans hx)
    have hratio' : C ≤ c₁ * |x| ^ (p₂ - p₁) :=
      ((div_le_iff₀ hconst₁).mp hratio).trans_eq (mul_comm _ _)
    have hpow_s : s ^ p₂ ≤ (2 : ℝ) ^ p₂ :=
      Real.rpow_le_rpow hspos.le hs' (hp₁.trans hp.le)
    have hs_mul : (|x / s| ^ (-p₂)) = |x| ^ (-p₂) * s ^ p₂ := by
      rw [abs_div, abs_of_pos hspos, Real.div_rpow (abs_nonneg x) hspos.le,
        Real.rpow_neg hspos.le, div_inv_eq_mul]
    have he : (|x| ^ (p₂ - p₁)) * |x| ^ (-p₂) = |x| ^ (-p₁) := by
      rw [← Real.rpow_add hxpos]
      congr 1
      ring
    calc
      A₂ (x / s) ≤ c₂ * |x / s| ^ (-p₂) := hTail₂ _ hTs
      _ = (c₂ * s ^ p₂) * |x| ^ (-p₂) := by rw [hs_mul]; ring
      _ ≤ C * |x| ^ (-p₂) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_s hconst₂.le) (Real.rpow_nonneg hxpos.le _)
      _ ≤ (c₁ * |x| ^ (p₂ - p₁)) * |x| ^ (-p₂) :=
        mul_le_mul_of_nonneg_right hratio' (Real.rpow_nonneg hxpos.le _)
      _ = c₁ * |x| ^ (-p₁) := by rw [mul_assoc, he]
      _ ≤ A₁ x := hTail₁ _ hTx

  let K : Set ℝ := {x | δ ≤ |x| ∧ |x| ≤ R}
  have hKclose : IsClosed K :=
    (isClosed_le continuous_const continuous_abs).inter
      (isClosed_le continuous_abs continuous_const)
  have hKsub : K ⊆ Set.Icc (-R) R := fun _ hx => abs_le.mp hx.2
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset hKclose hKsub
  let Bad : Set (ℝ × ℝ) :=
    (Set.Icc (1 : ℝ) 2 ×ˢ K) ∩
      {z | A₁ z.2 ≤ A₂ (z.2 / max 1 z.1)}
  have hArg : Continuous (fun z : ℝ × ℝ => z.2 / max 1 z.1) :=
    continuous_snd.div (continuous_const.max continuous_fst)
      (fun z => ne_of_gt (zero_lt_one.trans_le (le_max_left 1 z.1)))
  have hBadC : IsCompact Bad := (isCompact_Icc.prod hK).inter_right
    (isClosed_le (hc₁.comp continuous_snd) (hc₂.comp hArg))
  have hBadProj : IsClosed (Prod.fst '' Bad) := (hBadC.image continuous_fst).isClosed
  have honeNot : (1 : ℝ) ∉ Prod.fst '' Bad := by
    rintro ⟨⟨s,x⟩,⟨hKx,hcmp⟩,hs⟩
    change s = 1 at hs
    subst s
    have hx : x ≠ 0 := by
      intro hx
      subst x
      exact (not_le_of_gt hδ) (by simpa using hKx.2.1)
    have hle : A₁ x ≤ A₂ x := by simpa using hcmp
    exact (not_le_of_gt (hStrict x hx)) hle
  let W : Set ℝ :=
    {s | g < a₁ - a₂ / (max 1 s) ^ 2} ∩ (Prod.fst '' Bad)ᶜ
  have hDen : Continuous (fun s : ℝ => (max 1 s) ^ 2) :=
    (continuous_const.max continuous_id).pow 2
  have hCoeffCont : Continuous (fun s : ℝ => a₁ - a₂ / (max 1 s) ^ 2) :=
    continuous_const.sub (continuous_const.div hDen (fun s =>
      pow_ne_zero 2 (ne_of_gt (zero_lt_one.trans_le (le_max_left 1 s)))))
  have hW : IsOpen W :=
    (isOpen_lt continuous_const hCoeffCont).inter hBadProj.isOpen_compl
  have hW1 : (1 : ℝ) ∈ W := by
    refine ⟨?_, honeNot⟩
    change g < a₁ - a₂ / (max 1 (1 : ℝ)) ^ 2
    dsimp only [g]
    norm_num
    linarith
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hW1)
  let t := min (ε / 2) (1 / 2)
  have ht : 0 < t := lt_min (by linarith) (by norm_num)
  have htε : t ≤ ε / 2 := min_le_left _ _
  have ht1 : t ≤ 1 / 2 := min_le_right _ _
  let s := 1 + t
  have hs : 1 < s := by dsimp [s]; linarith
  have hs2 : s ≤ 2 := by dsimp [s]; linarith
  have hsW : s ∈ W := hεW (by
    rw [Metric.mem_ball, Real.dist_eq, show s - 1 = t by dsimp [s]; ring, abs_of_pos ht]
    linarith)
  have hsmall : g ≤ a₁ - a₂ / s ^ 2 := by
    have hsg : g < a₁ - a₂ / (max 1 s) ^ 2 := hsW.1
    simpa only [max_eq_right hs.le] using hsg.le
  refine ⟨s, hs, hs2, fun x => ?_⟩
  by_cases hδx : |x| ≤ δ
  · exact hlocal s x hs.le hsmall hδx
  by_cases hRx : R ≤ |x|
  · exact htail s x hs.le hs2 hRx
  have hxK : x ∈ K := ⟨(lt_of_not_ge hδx).le, (lt_of_not_ge hRx).le⟩
  exact (lt_of_not_ge (fun hcmp : A₁ x ≤ A₂ (x / s) => by
    apply hsW.2
    have hb : (s,x) ∈ Bad := ⟨⟨⟨hs.le,hs2⟩,hxK⟩,by
      change A₁ x ≤ A₂ (x / max 1 s)
      simpa only [max_eq_right hs.le] using hcmp⟩
    exact ⟨(s,x),hb,rfl⟩)).le

/-- Reciprocal square in the normalized Euler product. -/
noncomputable def lampertiReciprocal (κ : ℝ) (j : ℕ) : ℝ :=
  ((1 + κ + (j : ℝ)) ^ 2)⁻¹

theorem lampertiReciprocal_summable {κ : ℝ} (hκ : 0 ≤ κ) :
    Summable (lampertiReciprocal κ) := by
  have hBase : Summable (fun j : ℕ => ((j : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv (p := 2)).2 (by decide)
  have hShift : Summable (fun j : ℕ => (((j : ℝ) + 1) ^ 2)⁻¹) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun j : ℕ => ((j : ℝ) ^ 2)⁻¹) 1).2 hBase
  refine Summable.of_nonneg_of_le (fun j => inv_nonneg.mpr (sq_nonneg _)) ?_ hShift
  intro j
  change ((1 + κ + (j : ℝ)) ^ 2)⁻¹ ≤ (((j : ℝ) + 1) ^ 2)⁻¹
  have hSmall : 0 < (j : ℝ) + 1 := by positivity
  exact inv_anti₀ (sq_pos_of_pos hSmall)
    (pow_le_pow_left₀ hSmall.le (by linarith) 2)

theorem lampertiReciprocal_strict {κ₁ κ₂ : ℝ}
    (hκ : 0 ≤ κ₁) (hlt : κ₁ < κ₂) (j : ℕ) :
    lampertiReciprocal κ₂ j < lampertiReciprocal κ₁ j := by
  have hDen₀ : 0 < 1 + κ₁ + (j : ℝ) := by positivity
  have hDen : 1 + κ₁ + (j : ℝ) < 1 + κ₂ + (j : ℝ) := by linarith
  have hsq : (1 + κ₁ + (j : ℝ)) ^ 2 < (1 + κ₂ + (j : ℝ)) ^ 2 :=
    pow_lt_pow_left₀ hDen hDen₀.le (by decide)
  simpa only [lampertiReciprocal, one_div] using
    (div_lt_div_of_pos_left zero_lt_one (sq_pos_of_pos hDen₀) hsq)

theorem lampertiFactor_pos (κ x : ℝ) (j : ℕ) :
    0 < 1 + x ^ 2 * lampertiReciprocal κ j :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (sq_nonneg _)))

theorem lamperti_log_summable {κ x : ℝ} (hκ : 0 ≤ κ) :
    Summable (fun j : ℕ => Real.log (1 + x ^ 2 * lampertiReciprocal κ j)) := by
  refine Summable.of_nonneg_of_le (fun j => Real.log_nonneg (by
    have := mul_nonneg (sq_nonneg x) (inv_nonneg.mpr (sq_nonneg (1+κ+(j:ℝ))))
    unfold lampertiReciprocal
    linarith)) (fun j => ?_) ((lampertiReciprocal_summable hκ).mul_left (x ^ 2))
  have E := Real.log_le_sub_one_of_pos (lampertiFactor_pos κ x j)
  linarith

/-- Positive product/log identity derived with the actual available stock
continuity of exp; not a new stock module or an assumed product equality. -/
theorem actual_exp_tsum_log_eq_tprod (f : ℕ → ℝ) (hf : ∀ i, 0 < f i)
    (hs : Summable (fun i => Real.log (f i))) :
    Real.exp (∑' i, Real.log (f i)) = ∏' i, f i := by
  have H : HasProd f (Real.exp (∑' i, Real.log (f i))) := by
    have K := Real.continuous_exp.continuousAt.tendsto.comp hs.hasSum
    unfold HasProd
    exact K.congr' (Eventually.of_forall (fun s => by
      change Real.exp (∑ i ∈ s, Real.log (f i)) = ∏ i ∈ s, f i
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl (fun i hi => Real.exp_log (hf i))))
  exact H.tprod_eq.symm

/-- Pointwise strict Euler-product comparison, using summability and a
strict logarithm comparison of every actual factor. -/
private theorem lamperti_product_strict {κ₁ κ₂ x : ℝ} (hκ : 0 ≤ κ₁)
    (hlt : κ₁ < κ₂) (hx : x ≠ 0) :
    (tprod (fun j : ℕ => 1 + x ^ 2 * lampertiReciprocal κ₂ j)) <
      (tprod (fun j : ℕ => 1 + x ^ 2 * lampertiReciprocal κ₁ j)) := by
  have hLog (j : ℕ) : Real.log (1 + x ^ 2 * lampertiReciprocal κ₂ j) <
      Real.log (1 + x ^ 2 * lampertiReciprocal κ₁ j) :=
    Real.log_lt_log (lampertiFactor_pos κ₂ x j)
      (add_lt_add_left (mul_lt_mul_of_pos_left
        (lampertiReciprocal_strict hκ hlt j) (sq_pos_of_ne_zero hx)) 1)
  have h₁ := lamperti_log_summable (x := x) hκ
  have h₂ := lamperti_log_summable (x := x) (hκ.trans hlt.le)
  have hSeries := Summable.tsum_lt_tsum (fun j => (hLog j).le) (hLog 0) h₂ h₁
  rw [← actual_exp_tsum_log_eq_tprod _ (lampertiFactor_pos κ₂ x) h₂,
      ← actual_exp_tsum_log_eq_tprod _ (lampertiFactor_pos κ₁ x) h₁]
  exact Real.exp_lt_exp.mpr hSeries

/-- K_H(x)/K_H(0) in the Molchan normalized spectrum. -/
noncomputable def normalizedLampertiKernel (H x : ℝ) : ℝ :=
  Real.cosh (Real.pi * x) * (Real.sin (Real.pi * H)) ^ 2 /
    ((Real.sinh (Real.pi * x)) ^ 2 + (Real.sin (Real.pi * H)) ^ 2)

theorem normalizedLampertiKernel_pos {H x : ℝ}
    (hH : 0 < H) (hH' : H < 1) : 0 < normalizedLampertiKernel H x := by
  have hx : 0 < Real.sin (Real.pi * H) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hH) (by
      simpa only [mul_one] using mul_lt_mul_of_pos_left hH' Real.pi_pos)
  unfold normalizedLampertiKernel
  exact div_pos (mul_pos (Real.cosh_pos _) (sq_pos_of_pos hx))
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hx))

@[simp] theorem normalizedLampertiKernel_complement (H x : ℝ) :
    normalizedLampertiKernel (1 - H) x = normalizedLampertiKernel H x := by
  unfold normalizedLampertiKernel
  rw [show Real.pi * (1 - H) = Real.pi - Real.pi * H by ring, Real.sin_pi_sub]

/-- The literal normalized Euler-product spectrum A of the manuscript.
The identity with the process spectrum is prior input to this development. -/
noncomputable def normalizedLampertiProduct (H κ x : ℝ) : ℝ :=
  normalizedLampertiKernel H x * (tprod (fun j : ℕ => 1 + x ^ 2 * lampertiReciprocal κ j))

noncomputable def lampertiQuadratic (b κ : ℝ) : ℝ :=
  b + ∑' j : ℕ, lampertiReciprocal κ j

/-- Uniform dilation for the actual normalized complementary-Hurst
Lamperti products, with the quadratic coefficient of the common kernel
and the explicit power-tail bounds as hypotheses. Both the strict
pointwise comparison and strict quadratic coefficient order are proved,
not additional hypotheses. This is Eq. (dilated), not a formalization of
the Gaussian persistence comparison theorem. -/
theorem complementary_lamperti_products_have_uniform_strict_dilation
    {H κ₁ κ₂ b C₁ C₂ δ₀ T c₁ c₂ : ℝ}
    (hH : 0 < H) (hH' : H < 1) (hκ₁ : 0 ≤ κ₁) (hκ : κ₁ < κ₂)
    (hc₁ : Continuous (normalizedLampertiProduct H κ₁))
    (hc₂ : Continuous (normalizedLampertiProduct (1 - H) κ₂))
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hδ₀ : 0 < δ₀)
    (hT : 0 < T) (hconst₁ : 0 < c₁) (hconst₂ : 0 < c₂)
    (hNear₁ : ∀ x, |x| ≤ δ₀ →
      |normalizedLampertiProduct H κ₁ x - (1 + lampertiQuadratic b κ₁ * x ^ 2)| ≤ C₁ * |x| ^ 4)
    (hNear₂ : ∀ x, |x| ≤ δ₀ →
      |normalizedLampertiProduct (1 - H) κ₂ x - (1 + lampertiQuadratic b κ₂ * x ^ 2)| ≤ C₂ * |x| ^ 4)
    (hTail₁ : ∀ x, T ≤ |x| → c₁ * |x| ^ (-(1 + 2 * κ₁)) ≤ normalizedLampertiProduct H κ₁ x)
    (hTail₂ : ∀ x, T ≤ |x| → normalizedLampertiProduct (1 - H) κ₂ x ≤ c₂ * |x| ^ (-(1 + 2 * κ₂))) :
    ∃ s : ℝ, 1 < s ∧ s ≤ 2 ∧ ∀ x,
      normalizedLampertiProduct (1 - H) κ₂ (x / s) ≤ normalizedLampertiProduct H κ₁ x := by
  have hpoint (x : ℝ) (hx : x ≠ 0) :
      normalizedLampertiProduct (1 - H) κ₂ x < normalizedLampertiProduct H κ₁ x := by
    unfold normalizedLampertiProduct
    rw [normalizedLampertiKernel_complement]
    exact mul_lt_mul_of_pos_left (lamperti_product_strict hκ₁ hκ hx)
      (normalizedLampertiKernel_pos hH hH')
  have hcoeff : lampertiQuadratic b κ₂ < lampertiQuadratic b κ₁ := by
    unfold lampertiQuadratic
    exact add_lt_add_left
      (Summable.tsum_lt_tsum (fun j => (lampertiReciprocal_strict hκ₁ hκ j).le)
        (lampertiReciprocal_strict hκ₁ hκ 0)
        (lampertiReciprocal_summable (hκ₁.trans hκ.le)) (lampertiReciprocal_summable hκ₁)) b
  exact strict_spectral_dilation_of_quadratic_and_power_bounds
    _ _ hc₁ hc₂ hcoeff hC₁ hC₂ hδ₀ hT hconst₁ hconst₂
    (show (0 : ℝ) ≤ 1 + 2 * κ₁ by linarith)
    (show (1 : ℝ) + 2 * κ₁ < 1 + 2 * κ₂ by linarith)
    hpoint hNear₁ hNear₂ hTail₁ hTail₂

end IntegratedFBM

#check IntegratedFBM.complementary_lamperti_products_have_uniform_strict_dilation
#print axioms IntegratedFBM.complementary_lamperti_products_have_uniform_strict_dilation
