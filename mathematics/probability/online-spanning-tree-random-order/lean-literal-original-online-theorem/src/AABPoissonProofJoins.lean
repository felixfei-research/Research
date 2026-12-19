import AABPoissonMixedMecke
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid

theorem strictMarkedHistory_filter_nested {X : Type*} [DecidableEq X]
    (clock : X → ℝ) {k : ℕ} (x : Fin k → X) {a b : ℝ} (hab : a≤b) :
    (strictMarkedHistory clock x b).filter (fun z => clock z<a) =
      strictMarkedHistory clock x a := by
  ext z
  simp only [Finset.mem_filter,strictMarkedHistory,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨i,_,rfl⟩,hi⟩
    exact ⟨i,hi,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,hi.trans_le hab,rfl⟩,hi⟩

theorem strictScoreSum_beforeJump {X : Type*} [DecidableEq X] (clock : X → ℝ)
    (score : X → Finset X → ℝ) {k : ℕ} (x : Fin k → X) (hinj : Function.Injective x) (t : ℝ) :
    strictScoreSum clock score (strictMarkedHistory clock x t) =
      beforeJumpSum (fun i => clock (x i))
        (fun i => score (x i) (strictMarkedHistory clock x (clock (x i)))) t := by
  unfold strictScoreSum
  change (∑ z ∈ (Finset.univ.filter (fun i => clock (x i)<t)).image x,
    score z ((strictMarkedHistory clock x t).filter (fun y => clock y<clock z))) = _
  rw [Finset.sum_image (fun a _ b _ e => hinj e)]
  unfold beforeJumpSum
  rw [← Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  rw [strictMarkedHistory_filter_nested clock x (Finset.mem_filter.mp hi).2.le]

theorem strictScoreCompensator_as_cut_flux {Y : Type*} [MeasurableSpace Y]
    [DecidableEq (ℝ × Y)] (r : ℝ≥0) (μ : Measure ℝ) (ν : Measure Y)
    [SigmaFinite μ] [SigmaFinite ν]
    (score : (ℝ×Y) → Finset (ℝ×Y) → ℝ)
    {k : ℕ} (x : Fin k → ℝ×Y) (t : ℝ)
    (hf : Integrable (fun z => score z (strictMarkedHistory Prod.fst x z.1)) (μ.prod ν)) :
    strictScoreCompensator r (μ.prod ν) Prod.fst score t (strictMarkedHistory Prod.fst x t) =
      strictPrimitive μ (fun a => (r:ℝ)*∫ y, score (a,y) (strictMarkedHistory Prod.fst x a) ∂ν) t := by
  unfold strictScoreCompensator strictPrimitive
  let F := fun z : ℝ×Y => score z (strictMarkedHistory Prod.fst x z.1)
  let S : Set (ℝ×Y) := {z | z.1<t}
  have hS : MeasurableSet S := measurable_fst measurableSet_Iio
  have hF := hf.indicator hS
  have he : (fun y : ℝ×Y => if y.1<t then score y
      ((strictMarkedHistory Prod.fst x t).filter (fun z => z.1<y.1)) else 0) =
      S.indicator F := by
    funext z
    by_cases hz : z.1<t
    · simp [S,F,hz,strictMarkedHistory_filter_nested Prod.fst x hz.le]
    · simp [S,hz]
  rw [he,integral_prod _ hF]
  have hf2 (a : ℝ) : (∫ y,S.indicator F (a,y) ∂ν) =
      (Iio t).indicator (fun a => ∫ y,F (a,y) ∂ν) a := by
    by_cases ha : a<t <;> simp [S,ha]
  have hf3 : (fun a => ∫ y,S.indicator F (a,y) ∂ν) =
      (Iio t).indicator (fun a => ∫ y,F (a,y) ∂ν) := funext hf2
  change (r:ℝ) * (∫ a, ∫ y,S.indicator F (a,y) ∂ν ∂μ) =
      ∫ a in Iio t, (r:ℝ)*∫ y,F (a,y) ∂ν ∂μ
  rw [show (∫ a, ∫ y,S.indicator F (a,y) ∂ν ∂μ) =
      ∫ a,(Iio t).indicator (fun a => ∫ y,F (a,y) ∂ν) a ∂μ from
      congrArg (fun f : ℝ → ℝ => ∫ a,f a ∂μ) hf3]
  rw [integral_indicator measurableSet_Iio,integral_const_mul]

#print axioms strictScoreSum_beforeJump
#print axioms strictScoreCompensator_as_cut_flux
end AABFluid
