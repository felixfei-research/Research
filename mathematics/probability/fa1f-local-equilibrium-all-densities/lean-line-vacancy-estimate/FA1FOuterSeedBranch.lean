import FA1FLineFrontAllTimes
import FA1FLineInsideSeedActual
import FA1FMarkedUpperTail
import FA1FMarkedLawOrder
open Filter
open scoped BigOperators Topology
noncomputable section
namespace FA1FLine
open FA1FFront
attribute [local instance] Classical.propDecidable

lemma healthyObs_set_exact (S : Finset ℤ) (x : Layout) :
    healthyObs S x = if ∀ i∈S,x i=false then 1 else 0 := by
  classical
  by_cases H : ∀ i∈S,x i=false
  · rw [if_pos H]
    exact Finset.prod_eq_one (fun i hi=>if_pos (H i hi))
  · rw [if_neg H]
    push_neg at H
    obtain ⟨i,hi,H⟩ := H
    exact Finset.prod_eq_zero hi (if_neg H)

lemma healthyObs_norm_le (S : Finset ℤ) : ‖healthyObs S‖≤1 := by
  apply (BoundedContinuousFunction.norm_le zero_le_one).2
  intro x
  rw [healthyObs_set_exact]
  split <;> norm_num

lemma healthyObs_mono_subset {S T : Finset ℤ} (H : S⊆T) (x : Layout) :
    healthyObs T x ≤ healthyObs S x := by
  rw [healthyObs_set_exact,healthyObs_set_exact]
  split
  · rename_i E
    rw [if_pos (fun i hi=>E i (H hi))]
  · split <;> norm_num

lemma lineLimit_test_mono {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f g : LayoutObs) (H : ∀ x,f x≤g x) (x : Layout) :
    lineLimit q t f x ≤ lineLimit q t g x := by
  have F := ((BoundedContinuousFunction.continuous_eval_const (x:=x)).tendsto _).comp
    (lineLimit_tendsto hq hQ ht f)
  have G := ((BoundedContinuousFunction.continuous_eval_const (x:=x)).tendsto _).comp
    (lineLimit_tendsto hq hQ ht g)
  apply le_of_tendsto_of_tendsto' F G
  intro N
  letI : Nonempty (lineBox N) := ⟨⟨0,by simp [lineBox]⟩⟩
  change lineBoxOperator N q t f x≤lineBoxOperator N q t g x
  rw [lineBoxOperator_all_tape,lineBoxOperator_all_tape]
  exact clockExpectation_le_of_abs_bound _ hq hQ ht
    (poissonWordTerm_summable_bounded _ hq hQ ht (norm_nonneg f)
      (fun l=>by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm (run l x)))
    (poissonWordTerm_summable_bounded _ hq hQ ht (norm_nonneg g)
      (fun l=>by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm (run l x)))
    (fun l=>H (run l x))

def cutRight (w : ℤ) (x : Layout) : Layout := fun j=>if w<j then false else x j

def frontEnv (w : ℤ) (x : Layout) : State := fun i=>x (w-(i:ℤ)-1)

lemma cutRight_is_absolute (w : ℤ) (x : Layout) (hx : x w=true) :
    cutRight w x=absoluteLayout w (frontEnv w x) := by
  funext j
  by_cases h : w<j
  · exact (if_pos h).trans (absoluteLayout_ahead _ _ _ h).symm
  · by_cases h' : j=w
    · subst j; simp [cutRight,hx]
    · have h'' : j<w := by omega
      rw [cutRight,if_neg h,layout_eq_if_site_lt _ h'']
      unfold frontEnv
      congr 1 <;> omega

lemma lowerDisplacementTest_norm (a : ℝ) (z : ℤ) : ‖lowerDisplacementTest a z‖≤1 := by
  unfold lowerDisplacementTest
  split <;> simp

lemma lowerDisplacementTest_mono {a b : ℝ} (h : a≤b) (z : ℤ) (x : State) :
    lowerDisplacementTest a z x≤lowerDisplacementTest b z x := by
  unfold lowerDisplacementTest
  by_cases H : (z:ℝ) ≤ a
  · rw [if_pos H,if_pos (H.trans h)]
  · rw [if_neg H]
    split <;> simp

theorem actual_cut_line_strip_healthy_bound {q t b c C : ℝ}
    (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (ballistic : ∀ τ≥0, ∀ ξ : State,
      trueMarkedLowerTail hq hQ τ (b*τ) ξ≤C*Real.exp (-c*τ))
    (x : Layout) (w ℓ u : ℤ) (hx : x w=true) (hℓ : (ℓ:ℝ)-w ≤ b*t) :
    lineLimit q t (healthyObs (Finset.Icc ℓ u)) (cutRight w x) ≤
      C*Real.exp (-c*t)+Real.exp (2*t-((u:ℝ)-w)) := by
  let ξ := frontEnv w x
  let f := healthyObs (Finset.Icc ℓ u)
  let F : MarkedFamily := fun z=>lineInFrontFamily f (w+z)
  let G := lowerDisplacementTest ((ℓ:ℝ)-w)
  let H := upperDisplacementTest ((u:ℝ)-w)
  have HF (z : ℤ) : ‖F z‖≤1 := (lineInFrontFamily_norm f _).trans (healthyObs_norm_le _)
  have HG (z : ℤ) : ‖G z‖≤1 := lowerDisplacementTest_norm _ z
  have HH (z : ℤ) : ‖H z‖≤1 := upperDisplacementTest_norm _ z
  have E (z : ℤ) (η : State) : F z η≤G z η+H z η := by
    change f (absoluteLayout (w+z) η)≤_
    by_cases hz : (w+z)∈Finset.Icc ℓ u
    · have hz' : ¬∀ i∈Finset.Icc ℓ u, absoluteLayout (w+z) η i=false :=
        fun all=>(by decide : true≠false) ((absoluteLayout_at (w+z) η).symm.trans (all _ hz))
      rw [show f (absoluteLayout (w+z) η)=0 by
        unfold f; rw [healthyObs_set_exact,if_neg hz']]
      exact add_nonneg (by unfold G lowerDisplacementTest; split <;> simp)
        (by unfold H upperDisplacementTest; split <;> simp)
    · have F0 : |f (absoluteLayout (w+z) η)|≤‖f‖ := by
        simpa only [Real.norm_eq_abs] using (f.norm_coe_le_norm (absoluteLayout (w+z) η))
      have Hf : f (absoluteLayout (w+z) η)≤1 :=
        (le_abs_self _).trans (F0.trans (healthyObs_norm_le _))
      apply Hf.trans
      rw [Finset.mem_Icc] at hz
      by_cases K : w+z < ℓ
      · have K' : (z:ℝ) ≤ (ℓ:ℝ)-w := by exact_mod_cast (show z ≤ ℓ-w by omega)
        unfold G lowerDisplacementTest
        rw [if_pos K']
        exact le_add_of_nonneg_right (by unfold H upperDisplacementTest; split <;> simp)
      · have K' : (u:ℝ)-w ≤ (z:ℝ) := by exact_mod_cast (show u-w ≤ z by omega)
        unfold H upperDisplacementTest
        rw [if_pos K']
        exact le_add_of_nonneg_left (by unfold G lowerDisplacementTest; split <;> simp)
  rw [cutRight_is_absolute w x hx,← actual_line_right_front_intertwining hq hQ ht f w ξ]
  have HW := applyAttemptLaw_translate (actualInteriorTime hq hQ) q (lineInFrontFamily f) w t 0
  rw [add_zero] at HW
  change applyAttemptLaw (actualInteriorTime hq hQ) q (lineInFrontFamily f) t w ξ ≤ _
  rw [← HW]
  change applyAttemptLaw (actualInteriorTime hq hQ) q F t 0 ξ ≤ _
  have B := actual_attemptLaw_mono hq hQ zero_le_one (by norm_num : (0:ℝ)≤2) HF
    (fun j=>(norm_add_le _ _).trans ((add_le_add (HG j) (HH j)).trans_eq (by norm_num))) t ht 0 ξ E
  refine B.trans ?_
  rw [actual_attemptLaw_add hq hQ zero_le_one zero_le_one G H HG HH t ht 0]
  simp only [BoundedContinuousFunction.add_apply]
  apply add_le_add
  · have A := actual_attemptLaw_mono hq hQ zero_le_one zero_le_one HG
      (lowerDisplacementTest_norm (b*t)) t ht 0 ξ (lowerDisplacementTest_mono hℓ)
    exact A.trans (ballistic t ht ξ)
  · exact actual_right_front_upper_tail hq hQ t ht _ ξ

#print axioms actual_cut_line_strip_healthy_bound
end FA1FLine
