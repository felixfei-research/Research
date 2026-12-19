import AABPoissonCompletionPhysical
import Mathlib.Probability.Distributions.Poisson
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
set_option maxHeartbeats 1300000

theorem poisson_count_shift (r : ℝ≥0) (k : ℕ) :
    ((k:ℝ)+1)*poissonPMFReal r (k+1) = (r:ℝ)*poissonPMFReal r k := by
  unfold poissonPMFReal
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  have hk : (k:ℝ)+1 ≠ 0 := by positivity
  have hf : ((k.factorial:ℕ):ℝ) ≠ 0 := by positivity
  field_simp [hk,hf]
  <;> ring

def poissonRectangleExpected {X : Type*} [MeasurableSpace X] (r : ℝ≥0) (ν : Measure X)
    (F : (k : ℕ) → (Fin k → X) → ℝ) : ℝ :=
  ∑' k : ℕ, poissonPMFReal r k * ∫ x, F k x ∂Measure.pi (fun _ : Fin k => ν)

def actualMarkedPointSum {X : Type*} (G : (k : ℕ) → X × (Fin k → X) → ℝ) :
    (k : ℕ) → (Fin k → X) → ℝ
  | 0,_ => 0
  | k+1,x => ∑ i : Fin (k+1), G k (x i,fun j => x (i.succAbove j))

theorem markedPoint_deletion_integral {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (G : (k : ℕ) → X × (Fin k → X) → ℝ)
    (hG : ∀ k, Integrable (G k) (ν.prod (Measure.pi fun _ : Fin k => ν))) (k : ℕ) :
    (∫ x, actualMarkedPointSum G (k+1) x ∂Measure.pi (fun _ : Fin (k+1) => ν)) =
    ((k:ℝ)+1)*(∫ p,G k p ∂ν.prod (Measure.pi fun _ : Fin k => ν)) := by
  have hmp (i : Fin (k+1)) := measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => ν) i
  have hi (i : Fin (k+1)) :
      Integrable (fun x => G k (x i,fun j => x (i.succAbove j))) (Measure.pi fun _ : Fin (k+1) => ν) :=
    (hmp i).integrable_comp_of_integrable (hG k)
  change (∫ x, ∑ i : Fin (k+1),G k (x i,fun j => x (i.succAbove j)) ∂
    Measure.pi (fun _ : Fin (k+1) => ν)) = _
  rw [integral_finset_sum Finset.univ (fun i _ => hi i)]
  have H (i : Fin (k+1)) :
      (∫ x,G k (x i,fun j => x (i.succAbove j)) ∂Measure.pi fun _ : Fin (k+1) => ν) =
        ∫ p,G k p ∂ν.prod (Measure.pi fun _ : Fin k => ν) :=
    (hmp i).integral_comp (MeasurableEquiv.measurableEmbedding _) _
  simp_rw [H]
  simp [Finset.sum_const,nsmul_eq_mul,Nat.cast_add]

theorem poissonRectangle_mecke {X : Type*} [MeasurableSpace X] (r : ℝ≥0) (ν : Measure X)
    [IsProbabilityMeasure ν] (G : (k : ℕ) → X × (Fin k → X) → ℝ)
    (hG : ∀ k, Integrable (G k) (ν.prod (Measure.pi fun _ : Fin k => ν)))
    {B : ℝ} (hB : 0≤B) (hGB : ∀ k p, ‖G k p‖≤B) :
    poissonRectangleExpected r ν (actualMarkedPointSum G) =
      (r:ℝ)*(∑' k : ℕ, poissonPMFReal r k * ∫ p,G k p ∂ν.prod (Measure.pi fun _ : Fin k => ν)) := by
  let A (k : ℕ) := poissonPMFReal r k * ∫ p,G k p ∂ν.prod (Measure.pi fun _ : Fin k => ν)
  let C (k : ℕ) := poissonPMFReal r k *
    ∫ x, actualMarkedPointSum G k x ∂Measure.pi (fun _ : Fin k => ν)
  have hs : Summable A := by
    apply ((poissonPMFRealSum r).summable.mul_right B).of_norm_bounded
    intro k
    change ‖poissonPMFReal r k * (∫ p,G k p ∂ν.prod (Measure.pi fun _ : Fin k => ν))‖ ≤ poissonPMFReal r k * B
    rw [norm_mul,Real.norm_of_nonneg poissonPMFReal_nonneg]
    apply mul_le_mul_of_nonneg_left _ poissonPMFReal_nonneg
    have H := norm_integral_le_of_norm_le_const (μ := ν.prod (Measure.pi fun _ : Fin k => ν))
      (ae_of_all _ (hGB k))
    simpa [Measure.real] using H
  have hc (k : ℕ) : C (k+1) = (r:ℝ)*A k := by
    unfold C A
    rw [markedPoint_deletion_integral ν G hG k]
    rw [← mul_assoc, mul_comm (poissonPMFReal r (k+1)) ((k:ℝ)+1),poisson_count_shift,mul_assoc]
  have hc0 : C 0 = 0 := by simp [C,actualMarkedPointSum]
  have H := hs.hasSum.mul_left (r:ℝ)
  have hcH : HasSum (fun k => C (k+1)) ((r:ℝ)*(∑' k, A k)) := by
    convert H using 1
    funext k
    exact hc k
  have hcH' : HasSum C ((r:ℝ)*(∑' k, A k)) := by
    apply (hasSum_nat_add_iff' 1).1
    simpa [hc0] using hcH
  exact hcH'.tsum_eq

#print axioms poissonRectangle_mecke

def strictMarkedHistory {X : Type*} [DecidableEq X] (clock : X → ℝ)
    {k : ℕ} (x : Fin k → X) (t : ℝ) : Finset X :=
  (Finset.univ.filter (fun i => clock (x i)<t)).image x

theorem strictMarkedHistory_delete_current {X : Type*} [DecidableEq X] (clock : X → ℝ)
    {k : ℕ} (x : Fin (k+1) → X) (i : Fin (k+1)) :
    strictMarkedHistory clock (fun j => x (i.succAbove j)) (clock (x i)) =
      strictMarkedHistory clock x (clock (x i)) := by
  ext z
  simp only [strictMarkedHistory, Finset.mem_image, Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,h,hz⟩
    exact ⟨i.succAbove j,h,hz⟩
  · rintro ⟨j,h,hz⟩
    have hne : j≠i := fun hji => lt_irrefl _ (hji ▸ h)
    obtain ⟨j',hj⟩ := Fin.exists_succAbove_eq hne
    exact ⟨j',hj.symm ▸ h,hj.symm ▸ hz⟩

theorem poissonRectangle_predictable_compensator {X : Type*} [MeasurableSpace X] [DecidableEq X]
    (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν] (clock : X → ℝ)
    (score : X → Finset X → ℝ) {B : ℝ} (hB : 0≤B) (hscore : ∀ x past, ‖score x past‖≤B)
    (hm : ∀ k, Measurable (fun p : X × (Fin k → X) => score p.1 (strictMarkedHistory clock p.2 (clock p.1)))) :
    poissonRectangleExpected r ν (fun k x => ∑ i : Fin k, score (x i)
        (strictMarkedHistory clock x (clock (x i)))) =
      (r:ℝ)*(∑' k : ℕ, poissonPMFReal r k *
        ∫ p : X×(Fin k → X), score p.1 (strictMarkedHistory clock p.2 (clock p.1))
          ∂ν.prod (Measure.pi fun _ : Fin k => ν)) := by
  let G (k : ℕ) (p : X×(Fin k → X)) := score p.1 (strictMarkedHistory clock p.2 (clock p.1))
  have hg (k) : Integrable (G k) (ν.prod (Measure.pi fun _ : Fin k => ν)) :=
    Integrable.of_bound (hm k).aestronglyMeasurable B (ae_of_all _ (fun p => hscore _ _))
  have H := poissonRectangle_mecke r ν G hg hB (fun k p => hscore _ _)
  convert H using 1
  congr 1
  funext k
  funext x
  cases k with
  | zero => simp [actualMarkedPointSum]
  | succ k =>
    change (∑ i : Fin (k+1), score (x i) (strictMarkedHistory clock x (clock (x i)))) =
      ∑ i : Fin (k+1), score (x i) (strictMarkedHistory clock (fun j => x (i.succAbove j)) (clock (x i)))
    simp only [strictMarkedHistory_delete_current]

#print axioms poissonRectangle_predictable_compensator

theorem strictMarkedHistory_delete_late {X : Type*} [DecidableEq X] (clock : X → ℝ)
    {k : ℕ} (x : Fin (k+1) → X) (i : Fin (k+1)) {a : ℝ} (h : a≤clock (x i)) :
    strictMarkedHistory clock (fun j => x (i.succAbove j)) a =
      strictMarkedHistory clock x a := by
  ext z
  simp only [strictMarkedHistory,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,hj,hz⟩
    exact ⟨i.succAbove j,hj,hz⟩
  · rintro ⟨j,hj,hz⟩
    have hne : j≠i := fun hji => not_lt_of_ge h (hji ▸ hj)
    obtain ⟨j',h'⟩ := Fin.exists_succAbove_eq hne
    exact ⟨j',h'.symm ▸ hj,h'.symm ▸ hz⟩

theorem poissonRectangle_past_test_compensation {X : Type*} [MeasurableSpace X] [DecidableEq X]
    (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν] (clock : X → ℝ)
    (a b : ℝ) (score : X → Finset X → ℝ) (test : Finset X → ℝ)
    {B C : ℝ} (hB : 0≤B) (hC : 0≤C) (hs : ∀ x past, ‖score x past‖≤B)
    (ht : ∀ past, ‖test past‖≤C)
    (hm : ∀ k, Measurable (fun p : X × (Fin k → X) =>
      if a≤clock p.1 ∧ clock p.1<b then
        test (strictMarkedHistory clock p.2 a)*score p.1 (strictMarkedHistory clock p.2 (clock p.1))
      else 0)) :
    poissonRectangleExpected r ν (fun k x => test (strictMarkedHistory clock x a) *
        ∑ i : Fin k, if a≤clock (x i) ∧ clock (x i)<b then
          score (x i) (strictMarkedHistory clock x (clock (x i))) else 0) =
      (r:ℝ)*(∑' k : ℕ, poissonPMFReal r k *
        ∫ p : X×(Fin k → X), if a≤clock p.1 ∧ clock p.1<b then
          test (strictMarkedHistory clock p.2 a)*score p.1 (strictMarkedHistory clock p.2 (clock p.1))
        else 0 ∂ν.prod (Measure.pi fun _ : Fin k => ν)) := by
  classical
  let G (k : ℕ) (p : X×(Fin k → X)) :=
    if a≤clock p.1 ∧ clock p.1<b then
      test (strictMarkedHistory clock p.2 a)*score p.1 (strictMarkedHistory clock p.2 (clock p.1)) else 0
  have hnorm (k p) : ‖G k p‖≤C*B := by
    unfold G
    split
    · rw [norm_mul]
      exact mul_le_mul (ht _) (hs _ _) (norm_nonneg _) hC
    · simp [mul_nonneg hC hB]
  have hi (k) : Integrable (G k) (ν.prod (Measure.pi fun _ : Fin k => ν)) :=
    Integrable.of_bound (hm k).aestronglyMeasurable (C*B) (ae_of_all _ (hnorm k))
  have H := poissonRectangle_mecke r ν G hi (mul_nonneg hC hB) hnorm
  convert H using 1
  congr 1
  funext k x
  cases k with
  | zero => simp [actualMarkedPointSum]
  | succ k =>
    simp only [actualMarkedPointSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : a ≤ clock (x i) ∧ clock (x i)<b
    · simp [G,h,strictMarkedHistory_delete_late clock x i h.1,strictMarkedHistory_delete_current]
    · simp [G,h]

#print axioms poissonRectangle_past_test_compensation
