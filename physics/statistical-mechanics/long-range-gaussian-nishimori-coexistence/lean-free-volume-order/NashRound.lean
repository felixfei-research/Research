import NashEvent

noncomputable section
namespace NishimoriOrder
open Finset MeasureTheory Set
open scoped BigOperators ENNReal

theorem badCount_eq {b : ℕ} (g : Spin (Fin b)) :
    NishimoriMerge.size (fun i => !g i) = ((Finset.univ.filter (fun i => g i = false)).card : ℤ) := by
  unfold NishimoriMerge.size
  rw [← sum_boole]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  cases g i <;> simp [NishimoriMerge.bit]

def badBlock {b l : ℕ} (σ : ℝ) (est : (LocalEdge l → ℝ) → Spin (Fin l)) (x : Fin b → Spin (Fin l))
    (m : ℕ) : Set (Past b l) := {y | m ≤ (Finset.univ.filter (fun i => goodChild σ est x y i = false)).card}

def anyBadCross {b l : ℕ} (α σ : ℝ) (r : LocalEdge b → Fin l × Fin l → ℝ)
    (est : (LocalEdge l → ℝ) → Spin (Fin l)) (x : Fin b → Spin (Fin l)) : Set (Past b l × Fresh b l) :=
  ⋃ e : LocalEdge b, (fun p => (p.1,p.2 e)) ⁻¹' badCrossSet α σ r est x e

theorem badBlock_measurable {b l : ℕ} (σ : ℝ)
    (est : (LocalEdge l → ℝ) → Spin (Fin l)) (he : Measurable est)
    (x : Fin b → Spin (Fin l)) (m : ℕ) :
    MeasurableSet (badBlock σ est x m) := by
  have G : Measurable (fun y : Past b l => fun i => est (y i)) :=
    measurable_pi_lambda _ fun i => he.comp (measurable_pi_apply i)
  exact G (MeasurableSet.of_discrete :
    MeasurableSet {g : Fin b → Spin (Fin l) | m ≤
      (Finset.univ.filter (fun i => decide ((l:ℝ)*σ ≤ |corrOverlap (g i) (x i) true|) = false)).card})

theorem actual_round_bound {b l : ℕ} {α β σ : ℝ}
    (hb : 0<b) (hl : 0<l) (hα : 0≤α) (hβ : 0≤β) (hσ : 15/16≤σ)
    (r : LocalEdge b → Fin l × Fin l → ℝ) (hr : ∀ j e, 0<r j e ∧ r j e≤(b*l : ℕ))
    (est : (LocalEdge l → ℝ) → Spin (Fin l)) (he : Measurable est)
    (x : Fin b → Spin (Fin l)) (m : SplitEdge b l → ℝ)
    (hc : ∀ j e, m (.inr (j,e)) = crossMean α β (r j) (x j.val.1) (x j.val.2) e)
    (q : ℝ≥0∞) (D : Fin b → Set (LocalEdge l → ℝ))
    (hD : ∀ i, D i = {z | |corrOverlap (est z) (x i) true| < (l:ℝ)*σ})
    (hQ : ∀ i, gaussianVector (fun e => m (.inl (i,e))) (D i) ≤ q)
    (t : ℕ) :
    ((pastLaw m).prod (freshLaw m))
      ((Prod.fst ⁻¹' badBlock σ est x t) ∪ anyBadCross α σ r est x) ≤
      ((b:ℝ≥0∞)*q)^t + (b:ℝ≥0∞)^2 *
        ENNReal.ofReal (Real.exp (-(β^2*((l:ℝ)^(2-α)/(b:ℝ)^α)))) := by
  have hd (i : Fin b) : MeasurableSet (D i) := by
    rw [hD]
    have H : Measurable (fun a : Spin (Fin l) => |corrOverlap a (x i) true|) := measurable_of_finite _
    exact measurableSet_lt (H.comp he) measurable_const
  have BB : (pastLaw m) (badBlock σ est x t) ≤ ((b:ℝ≥0∞)*q)^t := by
    convert many_bad_actual m D hd q hQ t using 2
    ext y
    simp [badBlock,goodChild,hD,not_le]
  have bp : ((pastLaw m).prod (freshLaw m)) (Prod.fst ⁻¹' badBlock σ est x t) ≤ ((b:ℝ≥0∞)*q)^t := by
    rw [← Measure.map_apply measurable_fst (badBlock_measurable σ est he x t),
      (measurePreserving_fst (μ:=pastLaw m) (ν:=freshLaw m)).map_eq]
    exact BB
  refine (measure_union_le _ _).trans (add_le_add bp ?_)
  unfold anyBadCross
  apply pair_union_bound
  intro j
  have w := actual_bad_cross_bound (b:=b) (l:=l) hα hβ (U:=((b*l:ℕ):ℝ))
    (by exact_mod_cast Nat.mul_pos hb hl) hl (by linarith) r hr est he x m hc j
  apply w.trans
  apply ENNReal.ofReal_le_ofReal
  push_cast
  exact scaled_cross_budget (by exact_mod_cast hb) (by exact_mod_cast hl) hσ

#print axioms actual_round_bound
end NishimoriOrder
