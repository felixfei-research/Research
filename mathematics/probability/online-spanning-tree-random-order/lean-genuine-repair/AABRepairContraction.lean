import AABRepairStage
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

open scoped BigOperators ENNReal
open Set MeasureTheory ProbabilityTheory

namespace AABRepair

noncomputable def choosePrice (q : ℝ) := 16/q * Real.log (4/q)

theorem choosePrice_pos {q : ℝ} (hq : 0<q) (hq1 : q<1) : 0 < choosePrice q := by
  unfold choosePrice
  apply mul_pos (by positivity)
  apply Real.log_pos
  rw [lt_div_iff₀ hq]
  linarith

theorem price_uniform {q : ℝ} (hq : 0<q) (hq1 : q<1) {R : ℕ} (hR : 1≤R) :
    (2:ℝ)^(R+1) * Real.exp (-choosePrice q*q*R/16) ≤ q := by
  have he : -choosePrice q*q*(R:ℝ)/16 = -(R:ℝ)*Real.log (4/q) := by
    unfold choosePrice
    field_simp
  rw [he,neg_mul,Real.exp_neg,Real.exp_nat_mul,← inv_pow,Real.exp_log (by positivity),
    inv_div,pow_succ]
  have hrewrite : (2:ℝ)^R * (q/4)^R = (q/2)^R := by rw [← mul_pow]; ring_nf
  calc
    _ = 2*(q/2)^R := by rw [← hrewrite]; ring
    _ ≤ _ := by
      have hbase : 0≤q/2 := by positivity
      have hone : q/2≤1 := by linarith
      have h := pow_le_pow_of_le_one hbase hone hR
      simp only [pow_one] at h
      linarith

/-- Conditional one-stage contraction from the actual cut family and standard
independence of the unseen Bernoulli eligibility events on each oriented cut. -/
theorem conditional_stage_components
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n R : ℕ} {δ q : ℝ} (hn : 0<n) (hδ : 0<δ) (hq : 0<q) (hq1 : q<1/8)
    (U : SimpleGraph (Fin n)) (good : goodStart δ U) (c₀ : Fin n → Fin (R+1))
    (marks : (Fin n × Fin n) → Set Ω)
    (p : ℝ) (hp : p=choosePrice q/(2*n*δ)) (hp1 : p≤1)
    (hmarks : ∀ e, MeasurableSet (marks e)) (hprob : ∀ e, U.Adj e.1 e.2 → μ.real (marks e)=p)
    (indepCuts : ∀ f : Fin (R+1) → Bool,
      iIndepSet (fun e : ↥(unseenCut U (f ∘ c₀)) => (marks e.val)ᶜ) μ)
    (r : Ω → ℕ) (hr : Measurable r) (g : ∀ ω, Fin (R+1) → Fin (r ω+1))
    (surj : ∀ ω, Function.Surjective (g ω ∘ c₀))
    (qualifying : ∀ ω e, ω ∈ marks e → (g ω ∘ c₀) e.1=(g ω ∘ c₀) e.2) :
    (∫ ω, (r ω:ℝ) ∂μ) ≤ 2*q*R := by
  classical
  have gsurj (ω) : Function.Surjective (g ω) := fun y =>
    let ⟨v,hv⟩ := surj ω y
    ⟨c₀ v,hv⟩
  have hle (ω) : r ω ≤ R := by
    have h := Fintype.card_le_of_surjective (g ω) (gsurj ω)
    simp only [Fintype.card_fin] at h
    omega
  by_cases hR : R=0
  · subst R
    simp [fun ω => Nat.eq_zero_of_le_zero (hle ω)]
  have hR' : 1 ≤ R := by omega
  have hq1' : q<1 := by linarith
  have hbnd : μ.real {ω | q*R < r ω} ≤ q := by
    refine (bound_missed_large_cut μ hn hδ (choosePrice_pos hq hq1') hq hR' U good c₀ marks p hp hp1
      ?_ r g surj qualifying).trans (price_uniform hq hq1' hR')
    intro f
    let S := unseenCut U (f ∘ c₀)
    have h := misses_exact μ (fun e : ↥S => marks e.val) (fun e => hmarks e.val)
      (fun e => hprob e.val (Finset.mem_filter.mp e.property).2) (indepCuts f) Finset.univ
    have hset : (⋂ e ∈ (Finset.univ : Finset ↥S), (marks e.val)ᶜ) =
        ⋂ e ∈ S, (marks e)ᶜ := by
      ext ω; simp
    rw [hset,Finset.card_univ,Fintype.card_coe] at h
    exact h
  let bad : Set Ω := {ω | q*R < r ω}
  have hmeas : MeasurableSet bad := measurableSet_lt measurable_const (measurable_from_top.comp hr)
  have hgi : Integrable (fun ω : Ω => q*R + bad.indicator (fun _ => (R:ℝ)) ω) μ :=
    (integrable_const _).add ((integrable_const _).indicator hmeas)
  calc
    _ ≤ ∫ ω : Ω, (q*R + bad.indicator (fun _ => (R:ℝ)) ω) ∂μ := by
      apply integral_mono_of_nonneg (ae_of_all _ (fun ω => by positivity)) hgi
      apply ae_of_all
      intro ω
      change (r ω:ℝ) ≤ q*R + bad.indicator (fun _ => (R:ℝ)) ω
      by_cases hmem : ω∈bad
      · rw [indicator_of_mem hmem]
        have hcast : (r ω:ℝ) ≤ R := by exact_mod_cast hle ω
        linarith only [hcast, show 0 ≤ q*(R:ℝ) by positivity]
      · rw [indicator_of_notMem hmem,add_zero]
        exact le_of_not_gt hmem
    _ = q*R + μ.real bad * R := by
      rw [integral_add (integrable_const _) ((integrable_const _).indicator hmeas),
        integral_indicator hmeas,integral_const,integral_const]
      simp [measureReal_def]
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right hbnd (show 0≤(R:ℝ) by positivity)
      linarith only [hh]

end AABRepair
