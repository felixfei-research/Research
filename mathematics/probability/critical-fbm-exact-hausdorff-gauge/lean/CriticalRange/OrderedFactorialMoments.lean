import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Data.Nat.Factorial.Basic

/-! An actual finite-product integral estimate for the ordered nearest-
predecessor envelopes in the critical occupation proof. It is not a
formalization of the Gaussian conditioning or the critical radial row
bound. Once the latter provides A, each new coordinate has a real product-
measure integral with a factor equal to its number of predecessors. -/

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace CriticalRange

variable {T : Type*} [MeasurableSpace T]

/-- Maximum of the pair bounds over actual previously inserted points. -/
def predecessorMax (q : T → T → ℝ≥0∞) (t : T) : List T → ℝ≥0∞
  | [] => 0
  | a :: p => max (q a t) (predecessorMax q t p)

private noncomputable def predecessorSum (q : T → T → ℝ≥0∞) (t : T) : List T → ℝ≥0∞
  | [] => 0
  | a :: p => q a t + predecessorSum q t p

private theorem predecessor_max_le_sum (q : T → T → ℝ≥0∞) (t : T) (P : List T) :
    predecessorMax q t P ≤ predecessorSum q t P := by
  induction P with
  | nil => exact le_rfl
  | cons a p ih =>
      simp only [predecessorMax,predecessorSum,max_le_iff]
      constructor
      · simpa only [add_zero] using add_le_add_left (zero_le (predecessorSum q t p)) (q a t)
      · refine ih.trans ?_
        simpa only [zero_add] using add_le_add_right (zero_le (q a t)) (predecessorSum q t p)

/-- Arbitrary measurable test space: this keeps the dependence of the
prefix on the already integrated variables inside the proof. -/
private theorem measurable_predecessor_max {U : Type*} [MeasurableSpace U]
    (q : T → T → ℝ≥0∞) (hq : Measurable (Function.uncurry q))
    (P : List (U → T)) (hP : ∀ a ∈ P, Measurable a) (t : U → T) (ht : Measurable t) :
    Measurable (fun x => predecessorMax q (t x) (P.map fun a => a x)) := by
  induction P with
  | nil => exact measurable_const
  | cons a p ih =>
      have ha : Measurable a := hP a (List.mem_cons_self ..)
      have hp : ∀ b ∈ p, Measurable b := fun b hb => hP b (List.mem_cons_of_mem _ hb)
      exact (hq.comp (ha.prodMk ht)).max (ih hp)

private theorem measurable_predecessor_row_max (q : T → T → ℝ≥0∞)
    (hq : Measurable (Function.uncurry q)) (P : List T) :
    Measurable (fun t => predecessorMax q t P) := by
  induction P with
  | nil => exact measurable_const
  | cons a p hp =>
      exact (hq.comp (measurable_const.prodMk measurable_id)).max hp

private theorem predecessor_row_sum_bound (ν : Measure T) (q : T → T → ℝ≥0∞)
    (hq : Measurable (Function.uncurry q)) {A : ℝ≥0∞}
    (hrow : ∀ a, (∫⁻ t, q a t ∂ν) ≤ A) (P : List T) :
    (∫⁻ t, predecessorSum q t P ∂ν) ≤ (P.length:ℝ≥0∞)*A := by
  induction P with
  | nil => simp [predecessorSum]
  | cons a p ih =>
      have ha : Measurable (q a) := hq.comp (measurable_const.prodMk measurable_id)
      simp only [predecessorSum,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      rw [lintegral_add_left ha]
      exact (add_le_add (hrow a) ih).trans_eq (add_comm _ _)

theorem predecessor_row_max_bound (ν : Measure T) (q : T → T → ℝ≥0∞)
    (hq : Measurable (Function.uncurry q)) {A : ℝ≥0∞}
    (hrow : ∀ a, (∫⁻ t, q a t ∂ν) ≤ A) (P : List T) :
    (∫⁻ t, predecessorMax q t P ∂ν) ≤ (P.length:ℝ≥0∞)*A :=
  (lintegral_mono (fun t => predecessor_max_le_sum q t P)).trans (predecessor_row_sum_bound ν q hq hrow P)

/-- The genuine dependent product on the full finite tuple: each factor
uses every predecessor, including the fixed initial anchor. -/
noncomputable def orderedEnvelope (q : T → T → ℝ≥0∞) : (m : ℕ) → List T → (Fin m → T) → ℝ≥0∞
  | 0, _, _ => 1
  | m+1, P, t => predecessorMax q (t 0) P * orderedEnvelope q m (t 0 :: P) (fun j => t j.succ)

private theorem measurable_orderedEnvelope_comp {U : Type*} [MeasurableSpace U]
    (q : T → T → ℝ≥0∞) (hq : Measurable (Function.uncurry q)) (m : ℕ)
    (P : List (U → T)) (hP : ∀ a ∈ P, Measurable a)
    (Tseq : Fin m → (U → T)) (hT : ∀ j, Measurable (Tseq j)) :
    Measurable (fun x => orderedEnvelope q m (P.map fun a => a x) (fun j => Tseq j x)) := by
  induction m generalizing P with
  | zero => exact measurable_const
  | succ m ih =>
      have hnew : ∀ a ∈ (Tseq 0 :: P), Measurable a := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact hT 0
        · exact hP a ha
      exact (measurable_predecessor_max q hq P hP _ (hT 0)).mul
        (ih (Tseq 0 :: P) hnew (fun j => Tseq j.succ) (fun j => hT j.succ))

private theorem measurable_orderedEnvelope (q : T → T → ℝ≥0∞)
    (hq : Measurable (Function.uncurry q)) (m : ℕ) (P : List T) :
    Measurable (orderedEnvelope q m P) := by
  let P' : List ((Fin m → T) → T) := P.map fun a => fun _ => a
  have hp : ∀ a ∈ P', Measurable a := by
    intro a ha
    rcases List.mem_map.mp ha with ⟨u,hu,rfl⟩
    exact measurable_const
  have h := measurable_orderedEnvelope_comp q hq m P' hp
    (fun j p => p j) (fun j => measurable_pi_apply j)
  have heq (p : Fin m → T) : P'.map (fun a => a p) = P := by
    simp [P',List.map_map,Function.comp_def]
  convert h using 1
  funext p
  rw [heq p]

/-- The finite product integration step, with the actual product measure
and the ascending factorial from the true predecessor count. -/
theorem orderedEnvelope_product_moment (ν : Measure T) [IsProbabilityMeasure ν]
    (q : T → T → ℝ≥0∞) (hq : Measurable (Function.uncurry q)) {A : ℝ≥0∞}
    (hrow : ∀ a, (∫⁻ t, q a t ∂ν) ≤ A) (m : ℕ) (P : List T) :
    (∫⁻ t : Fin m → T, orderedEnvelope q m P t ∂(Measure.pi fun _ => ν)) ≤
      (P.length.ascFactorial m:ℝ≥0∞)*A^m := by
  induction m generalizing P with
  | zero => simp [orderedEnvelope]
  | succ m ih =>
      let νm : Measure (Fin m → T) := Measure.pi fun _ => ν
      let F := orderedEnvelope q (m+1) P
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => T) 0).symm
      have he : MeasurePreserving e (ν.prod νm) (Measure.pi fun _ : Fin (m+1) => ν) :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => ν) 0).symm
      have hF : Measurable F := measurable_orderedEnvelope q hq _ P
      have hTonelli := lintegral_prod (μ := ν) (ν := νm) (fun p => F (e p))
        (hF.comp e.measurable).aemeasurable
      have hread (t : T) (p : Fin m → T) :
          F (e (t,p)) = predecessorMax q t P * orderedEnvelope q m (t::P) p := by
        simp [F,e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
          Fin.zero_succAbove,orderedEnvelope]
      let C : ℝ≥0∞ := (P.length.succ.ascFactorial m:ℝ≥0∞)*A^m
      have hPoint (t : T) :
          (∫⁻ p : Fin m → T, F (e (t,p)) ∂νm) ≤ predecessorMax q t P * C := by
        simp_rw [hread]
        rw [lintegral_const_mul _ (measurable_orderedEnvelope q hq _ (t::P))]
        exact mul_le_mul_left' (ih (t::P)) _
      have hPM : Measurable (fun t => predecessorMax q t P) :=
        measurable_predecessor_row_max q hq P
      have hnat : P.length*P.length.succ.ascFactorial m = P.length.ascFactorial (m+1) := by
        rw [Nat.ascFactorial_succ]
        exact Nat.succ_ascFactorial P.length m
      calc
        _ = ∫⁻ p, F (e p) ∂(ν.prod νm) := (he.lintegral_comp_emb e.measurableEmbedding F).symm
        _ = ∫⁻ t, ∫⁻ p, F (e (t,p)) ∂νm ∂ν := hTonelli
        _ ≤ ∫⁻ t, predecessorMax q t P * C ∂ν := lintegral_mono hPoint
        _ = (∫⁻ t, predecessorMax q t P ∂ν)*C := lintegral_mul_const _ hPM
        _ ≤ ((P.length:ℝ≥0∞)*A)*C := mul_le_mul_right' (predecessor_row_max_bound ν q hq hrow P) C
        _ = _ := by
          have hcast : (P.length:ℝ≥0∞)*(P.length.succ.ascFactorial m:ℝ≥0∞) =
              (P.length.ascFactorial (m+1):ℝ≥0∞) := by simpa only [Nat.cast_mul] using congrArg (fun k : ℕ => (k:ℝ≥0∞)) hnat
          unfold C
          rw [pow_succ,← hcast]
          ac_rfl

/-- The actual single-anchor critical moment envelope, retaining m! for
all m. The Gaussian and radial kernel hypotheses are not inferred here. -/
theorem single_anchor_factorial_product (ν : Measure T) [IsProbabilityMeasure ν]
    (q : T → T → ℝ≥0∞) (hq : Measurable (Function.uncurry q)) {A : ℝ≥0∞}
    (hrow : ∀ a, (∫⁻ t, q a t ∂ν) ≤ A) (m : ℕ) (a : T) :
    (∫⁻ t : Fin m → T, orderedEnvelope q m [a] t ∂(Measure.pi fun _ => ν)) ≤
      (m.factorial:ℝ≥0∞)*A^m := by
  simpa using orderedEnvelope_product_moment ν q hq hrow m [a]

end CriticalRange
