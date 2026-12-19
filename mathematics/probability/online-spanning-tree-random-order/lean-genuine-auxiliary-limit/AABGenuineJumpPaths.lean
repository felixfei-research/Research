import AABCompensatedSquare

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators
noncomputable section
namespace AABFluid
open Classical

variable {E : Type*} [Fintype E]

instance unitUniform_noAtoms : NoAtoms unitUniform :=
  inferInstanceAs (NoAtoms ((volume : Measure ℝ).restrict (Icc 0 1)))

theorem actual_marked_times_distinct :
    ∀ᵐ u ∂genuineMarkedArrival E, Function.Injective (fun e => (u e).1) := by
  let m := genuineMarkedArrival E
  have hD : iIndepFun (fun e (u : OfferSample E) => (u e).1) m :=
    iIndepFun_pi (fun _ => measurable_fst.aemeasurable)
  have hM (e : E) : Measurable (fun u : OfferSample E => (u e).1) :=
    measurable_fst.comp (measurable_pi_apply e)
  have hm (e : E) : m.map (fun u : OfferSample E => (u e).1) = unitUniform :=
    ((measurePreserving_fst (μ:=unitUniform) (ν:=unitUniform)).comp
      (measurePreserving_eval (fun _ : E => offerLaw) e)).map_eq
  have h (i j : E) (hij : i ≠ j) : ∀ᵐ u ∂m, (u i).1 ≠ (u j).1 := by
    have he := (indepFun_iff_map_prod_eq_prod_map_map (hM i).aemeasurable (hM j).aemeasurable).mp (hD.indepFun hij)
    rw [hm,hm] at he
    have hs : MeasurableSet {z : ℝ × ℝ | z.1 = z.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    have hh : (unitUniform.prod unitUniform) {z | z.1 = z.2} = 0 := by
      rw [Measure.prod_apply hs]
      have hF : (fun x => unitUniform (Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 = z.2})) = fun _ => 0 := by
        funext x
        have hset : Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 = z.2} = {x} := by
          ext y
          simp [eq_comm]
        rw [hset,measure_singleton]
      rw [hF,lintegral_zero]
    rw [← he,Measure.map_apply ((hM i).prodMk (hM j)) hs] at hh
    simpa [ae_iff] using hh
  have he : ∀ᵐ u ∂m, ∀ i j : E, i ≠ j → (u i).1 ≠ (u j).1 := by
    simp only [Filter.eventually_all]
    exact h
  filter_upwards [he] with u hu
  intro i j he
  exact not_ne_iff.mp (fun hij => hu i j hij he)

theorem actual_genuine_paths_compensated_square
    (μ : Measure ℝ) [IsFiniteMeasure μ] [NoAtoms μ]
    (X : OfferSample E → E → ℝ) (b : OfferSample E → ℝ → ℝ)
    (hb : ∀ᵐ u ∂genuineMarkedArrival E, Integrable (b u) μ) :
    ∀ᵐ u ∂genuineMarkedArrival E,
      ((∑ e,X u e) - (∫ a,b u a ∂μ))^2 =
      (∑ e,(X u e)^2) +
        2 * (∑ e,(beforeJumpSum (fun j => (u j).1) (X u) (u e).1 -
                   strictPrimitive μ (b u) (u e).1) * X u e) -
        2 * ∫ a,(beforeJumpSum (fun j => (u j).1) (X u) a - strictPrimitive μ (b u) a) * b u a ∂μ := by
  filter_upwards [hb,actual_marked_times_distinct (E:=E)] with u hu hu'
  exact actual_path_compensated_square μ (b u) hu (fun e => (u e).1) (X u) hu'

#print axioms actual_marked_times_distinct
#print axioms actual_genuine_paths_compensated_square
end AABFluid
