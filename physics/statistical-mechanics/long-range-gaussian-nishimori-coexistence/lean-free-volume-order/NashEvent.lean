import NashBlockLaw

noncomputable section
namespace NishimoriOrder
open MeasureTheory ProbabilityTheory Finset Set
open scoped BigOperators ENNReal NNReal

def truthFlip {l : ℕ} (a x : Spin (Fin l)) : Bool := decide (0 ≤ corrOverlap a x true)

theorem truthFlip_spec {l : ℕ} (a x : Spin (Fin l)) :
    corrOverlap a x (truthFlip a x) = |corrOverlap a x true| := by
  have E : corrOverlap a x false = -corrOverlap a x true := by
    unfold corrOverlap
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases a i <;> cases x i <;> norm_num [sign]
  by_cases h : 0≤corrOverlap a x true
  · simp [truthFlip,h,abs_of_nonneg h]
  · simp [truthFlip,h,E,abs_of_neg (lt_of_not_ge h)]

def childEstimate {b l : ℕ} (est : (LocalEdge l → ℝ) → Spin (Fin l))
    (y : Past b l) (i : Fin b) := est (y i)

def badCrossSet {b l : ℕ} (α σ : ℝ)
    (r : LocalEdge b → Fin l × Fin l → ℝ)
    (est : (LocalEdge l → ℝ) → Spin (Fin l)) (x : Fin b → Spin (Fin l)) (j : LocalEdge b) :
    Set (Past b l × (Fin l × Fin l → ℝ)) := {w |
      let a := childEstimate est w.1 j.val.1
      let c := childEstimate est w.1 j.val.2
      let A := truthFlip a (x j.val.1)
      let B := truthFlip c (x j.val.2)
      (l:ℝ)*σ ≤ corrOverlap a (x j.val.1) A ∧
      (l:ℝ)*σ ≤ corrOverlap c (x j.val.2) B ∧
      (∑ e, crossCoeff α (r j) a c A B e*w.2 e) ≤ 0}

theorem badCrossSet_measurable {b l : ℕ} (α σ : ℝ)
    (r : LocalEdge b → Fin l × Fin l → ℝ)
    (est : (LocalEdge l → ℝ) → Spin (Fin l)) (hm : Measurable est)
    (x : Fin b → Spin (Fin l)) (j : LocalEdge b) :
    MeasurableSet (badCrossSet α σ r est x j) := by
  have ha : Measurable (fun w : Past b l × (Fin l × Fin l → ℝ) =>
      (childEstimate est w.1 j.val.1,childEstimate est w.1 j.val.2)) :=
    (hm.comp ((measurable_pi_apply _).comp measurable_fst)).prodMk
      (hm.comp ((measurable_pi_apply _).comp measurable_fst))
  have U : ∀ f : Spin (Fin l) × Spin (Fin l) → ℝ, Measurable f := measurable_of_finite
  apply MeasurableSet.inter
  · exact measurableSet_le measurable_const ((U (fun p => corrOverlap p.1 (x j.val.1) (truthFlip p.1 (x j.val.1)))).comp ha)
  · apply MeasurableSet.inter
    · exact measurableSet_le measurable_const ((U (fun p => corrOverlap p.2 (x j.val.2) (truthFlip p.2 (x j.val.2)))).comp ha)
    · change MeasurableSet {w : Past b l × (Fin l × Fin l → ℝ) | (∑ e, crossCoeff α (r j) (childEstimate est w.1 j.val.1) (childEstimate est w.1 j.val.2) (truthFlip (childEstimate est w.1 j.val.1) (x j.val.1)) (truthFlip (childEstimate est w.1 j.val.2) (x j.val.2)) e*w.2 e) ≤ 0}
      apply measurableSet_le _ measurable_const
      apply Finset.measurable_sum _
      intro e _
      exact ((U (fun p => crossCoeff α (r j) p.1 p.2 (truthFlip p.1 (x j.val.1)) (truthFlip p.2 (x j.val.2)) e)).comp ha).mul ((measurable_pi_apply e).comp measurable_snd)

theorem actual_bad_cross_bound {b l : ℕ} {α β U σ : ℝ}
    (hα : 0≤α) (hβ : 0≤β) (hU : 0<U) (hl : 0<l) (hσ : 0<σ)
    (r : LocalEdge b → Fin l × Fin l → ℝ) (hr : ∀ j e, 0<r j e ∧ r j e≤U)
    (est : (LocalEdge l → ℝ) → Spin (Fin l)) (hm : Measurable est)
    (x : Fin b → Spin (Fin l)) (m : SplitEdge b l → ℝ)
    (hc : ∀ j e, m (.inr (j,e)) = crossMean α β (r j) (x j.val.1) (x j.val.2) e)
    (j : LocalEdge b) :
    ((pastLaw m).prod (freshLaw m)) ((fun w => (w.1,w.2 j)) ⁻¹' badCrossSet α σ r est x j) ≤
      ENNReal.ofReal (Real.exp (-(2*β*l^2*σ^2)^2/(2*(l^2*U^α)))) := by
  rw [← Measure.map_apply (singleFresh_actual m j).measurable (badCrossSet_measurable α σ r est hm x j),
    (singleFresh_actual m j).map_eq]
  simp_rw [hc]
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  have hA (i : Fin b) : Measurable (fun y : Past b l => childEstimate est y i) :=
    hm.comp (measurable_pi_apply i)
  exact integrated_good_cross_tail hα hβ hU (by exact_mod_cast hl) hσ
    (by simp) (by simp) (r j) (hr j)
    (fun y => childEstimate est y j.val.1) (fun y => childEstimate est y j.val.2)
    (fun y => truthFlip (childEstimate est y j.val.1) (x j.val.1))
    (fun y => truthFlip (childEstimate est y j.val.2) (x j.val.2))
    (x j.val.1) (x j.val.2)
    (fun i => (measurable_of_finite (fun a : Spin (Fin l) => sign (a i))).comp (hA _))
    (fun i => (measurable_of_finite (fun a : Spin (Fin l) => sign (a i))).comp (hA _))
    ((measurable_of_finite (fun a => sign (truthFlip a _))).comp (hA _))
    ((measurable_of_finite (fun a => sign (truthFlip a _))).comp (hA _))

#print axioms actual_bad_cross_bound
end NishimoriOrder

namespace NishimoriOrder
open Finset Set
open scoped BigOperators

def sampleJoin {b l : ℕ} (p : Past b l × Fresh b l) : SplitEdge b l → ℝ
  | .inl (i,e) => p.1 i e
  | .inr (i,e) => p.2 i e

def goodChild {b l : ℕ} (σ : ℝ) (est : (LocalEdge l → ℝ) → Spin (Fin l))
    (x : Fin b → Spin (Fin l)) (y : Past b l) (i : Fin b) :=
  decide ((l:ℝ)*σ ≤ |corrOverlap (est (y i)) (x i) true|)

theorem noBadCross_merge {b l : ℕ} (α σ : ℝ)
    (r : LocalEdge b → Fin l × Fin l → ℝ)
    (est : (LocalEdge l → ℝ) → Spin (Fin l)) (x : Fin b → Spin (Fin l))
    (p : Past b l × Fresh b l)
    (hb : 3*NishimoriMerge.size (fun i => !goodChild σ est x p.1 i) < b)
    (hc : ∀ j : LocalEdge b, (p.1,p.2 j) ∉ badCrossSet α σ r est x j) :
    (b:ℝ)*l*σ - (↑(NishimoriMerge.size (fun i => !goodChild σ est x p.1 i)):ℝ)*l*(σ+1) ≤
      |∑ i : Fin b × Fin l, sign (estimateChildren α r est (sampleJoin p) i)*sign (x i.1 i.2)| := by
  let a (i : Fin b) := est (p.1 i)
  let v (e : LocalEdge b) := decide (0 ≤ ∑ q, crossCoeff α (r e) (a e.val.1) (a e.val.2) true true q*p.2 e q)
  let g := goodChild σ est x p.1
  let truth (i : Fin b) := truthFlip (a i) (x i)
  have G : ∀ i, g i = true → (l:ℝ)*σ ≤ corrOverlap (a i) (x i) (truth i) := by
    intro i hi
    rw [truthFlip_spec]
    exact of_decide_eq_true hi
  have V : ∀ e : LocalEdge b, g e.val.1 = true → g e.val.2 = true →
      (!(v e)) = (truth e.val.1 ^^ truth e.val.2) := by
    intro e h₁ h₂
    have N := hc e
    change ¬ (_ ∧ _ ∧ _) at N
    have H : 0 < ∑ q, crossCoeff α (r e) (a e.val.1) (a e.val.2) (truth e.val.1) (truth e.val.2) q*p.2 e q :=
      lt_of_not_ge fun w => N ⟨G _ h₁,G _ h₂,w⟩
    rw [corrected_cross_score] at H
    exact cross_vote_correct _ _ _ H
  have Z := bestOrientation_agrees v g truth V (merge_count_priority g hb)
  have M := merged_overlap_bound a x (bestOrientation v) g truth σ G Z
  convert M using 2
  rw [Fintype.sum_prod_type]
  unfold mergedOverlaps corrOverlap
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change sign (if bestOrientation v i then a i j else !(a i j)) * sign (x i j) = _
  cases bestOrientation v i <;> cases a i j <;> simp [sign]

#print axioms noBadCross_merge
end NishimoriOrder
