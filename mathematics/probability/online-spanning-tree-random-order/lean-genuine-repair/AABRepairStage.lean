import AABRepairCut
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

open scoped BigOperators ENNReal
open Set MeasureTheory ProbabilityTheory

namespace AABRepair

/-- Probability that a given fixed cross-edge set has no suitable arrival. -/
theorem misses_exact {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (marks : E → Set Ω) (hs : ∀ e, MeasurableSet (marks e)) {p : ℝ}
    (hm : ∀ e, μ.real (marks e)=p)
    (hi : iIndepSet (fun e => (marks e)ᶜ) μ) (edges : Finset E) :
    μ.real (⋂ e ∈ edges, (marks e)ᶜ) = (1-p)^edges.card := by
  have h := (iIndepSet_iff_meas_biInter (fun e => (hs e).compl)).mp hi edges
  simp only [Measure.real] at hm ⊢
  rw [h,ENNReal.toReal_prod]
  have hc (e) : (μ (marks e)ᶜ).toReal = 1-p := by
    change μ.real (marks e)ᶜ = _
    rw [measureReal_compl (hs e), measureReal_univ_eq_one]; exact congrArg (1-·) (hm e)
  simp [hc]

theorem bound_missed_large_cut {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n R : ℕ} {δ b q : ℝ}
    (hn : 0<n) (hδ : 0<δ) (hb : 0<b) (hq : 0<q) (hR : 1≤R)
    (U : SimpleGraph (Fin n)) (good : goodStart δ U) (c₀ : Fin n → Fin (R+1))
    (marks : (Fin n × Fin n) → Set Ω)
    (p : ℝ) (hp : p=b/(2*n*δ)) (hp1 : p≤1)
    (fixedMiss : ∀ f : Fin (R+1) → Bool,
      μ.real (⋂ e ∈ unseenCut U (f ∘ c₀), (marks e)ᶜ) =
        (1-p)^(unseenCut U (f ∘ c₀)).card)
    (r : Ω → ℕ) (g : ∀ ω, Fin (R+1) → Fin (r ω+1))
    (surj : ∀ ω, Function.Surjective (g ω ∘ c₀))
    (qualifying : ∀ ω e, ω ∈ marks e → (g ω ∘ c₀) e.1=(g ω ∘ c₀) e.2) :
    μ.real {ω | q*R < r ω} ≤ (2:ℝ)^(R+1) * Real.exp (-b*q*R/16) := by
  classical
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hR' : 0 < (R:ℝ) := by exact_mod_cast (show 0<R by omega)
  have hp0 : 0 < p := by rw [hp]; positivity
  let Ev (f : Fin (R+1) → Bool) : Set Ω :=
    if δ*n*(q*R)/8 < (unseenCut U (f ∘ c₀)).card then
      ⋂ e ∈ unseenCut U (f ∘ c₀), (marks e)ᶜ else ∅
  have hs : {ω | q*R < r ω} ⊆ ⋃ f, Ev f := by
    intro ω hω
    change q*R < (r ω:ℝ) at hω
    have hr : 1 ≤ r ω := by
      have z : 0 < (r ω:ℝ) := (mul_pos hq hR').trans hω
      exact_mod_cast (show (1:ℕ) ≤ r ω by exact Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast z.ne'))
    obtain ⟨f,hm,heq⟩ := many_components_entail_missed_cut c₀ (g ω) U
      (fun e => ω ∈ marks e) (qualifying ω)
    have hb' := cut_card_for_many_components good hδ.le hr hω c₀ (g ω) (surj ω)
    have hsize : δ*n*(q*R)/8 < (unseenCut U (f ∘ c₀)).card := by
      rw [heq]
      exact hb'.resolve_right (mul_pos hδ hn').ne'
    apply mem_iUnion.mpr
    refine ⟨f, ?_⟩
    change ω ∈ if _ then _ else _ 
    rw [if_pos hsize]
    simpa only [mem_iInter,mem_compl_iff] using hm
  have single (f : Fin (R+1) → Bool) : μ.real (Ev f) ≤ Real.exp (-b*q*R/16) := by
    unfold Ev
    split
    · rename_i hf
      rw [fixedMiss]
      have he : p*(δ*n*(q*R)/8) = b*q*R/16 := by rw [hp]; field_simp; ring
      have hm := mul_lt_mul_of_pos_left hf hp0
      rw [he] at hm
      calc
        _ ≤ Real.exp (-p) ^ (unseenCut U (f ∘ c₀)).card :=
           pow_le_pow_left₀ (sub_nonneg.mpr hp1) (Real.one_sub_le_exp_neg p) _
        _ ≤ _ := by rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; nlinarith only [hm]
    · simp [Real.exp_nonneg]
  calc
    _ ≤ μ.real (⋃ f,Ev f) := measureReal_mono hs
    _ ≤ ∑ f, μ.real (Ev f) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _f : Fin (R+1) → Bool, Real.exp (-b*q*R/16) := Finset.sum_le_sum fun f _ => single f
    _ = _ := by simp

end AABRepair
