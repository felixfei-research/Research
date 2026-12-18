import FA1FFrontBoundary
import Mathlib.Analysis.SpecialFunctions.Exp
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace FA1FFront

private lemma exp_tail_mul {L y : ℝ} (hL : 1≤L) (hy : L≤y) :
    y*Real.exp (-y) ≤ L*Real.exp (-L) := by
  have h0 : 0 ≤ y-L := sub_nonneg.mpr hy
  have h1 : y ≤ L*Real.exp (y-L) := by
    calc
      y ≤ L*((y-L)+1) := by nlinarith [mul_nonneg (sub_nonneg.mpr hL) h0]
      _ ≤ L*Real.exp (y-L) := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith)
  calc
    y*Real.exp (-y) ≤ (L*Real.exp (y-L))*Real.exp (-y) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = L*Real.exp (-L) := by rw [mul_assoc,← Real.exp_add]; congr 2; ring

private lemma cutoff_one_side {a b A B L : ℝ} (ha : 0<a) (hb : 0<b)
    (hA : 0≤A) (hBb : B≤b) (hL : 1≤L) (hlarge : L < Real.log (a/b)) :
    (B-A)*Real.log (a/b) ≤ L*Real.exp (-L)*a := by
  let y := Real.log (a/b)
  have hy : 0≤y := by dsimp [y]; linarith
  have Eb : b=a*Real.exp (-y) := by
    dsimp [y]
    rw [Real.exp_neg,Real.exp_log (div_pos ha hb)]
    field_simp
  change (B-A)*y ≤ _
  calc
    (B-A)*y ≤ b*y := mul_le_mul_of_nonneg_right (by linarith) hy
    _ = (y*Real.exp (-y))*a := by rw [Eb]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (exp_tail_mul hL hlarge.le) ha.le

private lemma cutoff_signed_flows {a b A B L : ℝ} (ha : 0<a) (hb : 0<b)
    (hA : 0≤A) (hAa : A≤a) (hB : 0≤B) (hBb : B≤b) (hL : 1≤L) :
    (A-B)*Real.log (b/a) ≤ L*|A-B| + L*Real.exp (-L)*(a+b) := by
  have hrev : Real.log (a/b) = -Real.log (b/a) := by
    rw [Real.log_div ha.ne' hb.ne', Real.log_div hb.ne' ha.ne']; ring
  have hn : 0 ≤ L := by linarith
  have ht : 0 ≤ L*Real.exp (-L) := mul_nonneg hn (Real.exp_pos _).le
  by_cases h1 : L < Real.log (b/a)
  · have H := cutoff_one_side hb ha hB hAa hL h1
    refine H.trans ?_
    rw [mul_add]
    exact le_trans (le_add_of_nonneg_left (mul_nonneg ht ha.le))
      (le_add_of_nonneg_left (mul_nonneg hn (abs_nonneg _)))
  by_cases h2 : Real.log (b/a) < -L
  · have H := cutoff_one_side ha hb hA hBb hL (by rw [hrev]; linarith)
    rw [hrev] at H
    have E : (B-A)*(-Real.log (b/a)) = (A-B)*Real.log (b/a) := by ring
    rw [E] at H
    refine H.trans ?_
    rw [mul_add]
    exact le_trans (le_add_of_nonneg_right (mul_nonneg ht hb.le))
      (le_add_of_nonneg_left (mul_nonneg hn (abs_nonneg _)))
  · calc
      (A-B)*Real.log (b/a) ≤ |(A-B)*Real.log (b/a)| := le_abs_self _
      _ = |A-B| * |Real.log (b/a)| := abs_mul _ _
      _ ≤ |A-B| * L := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨le_of_not_gt h2,le_of_not_gt h1⟩)
        (abs_nonneg _)
      _ ≤ _ := by linarith [mul_nonneg ht (add_nonneg ha.le hb.le)]

lemma physicalEdgeMass_nonneg (m : ℕ) (ρ : Measure State) (u : FiniteState m) (s : Bool) :
    0≤physicalEdgeMass m ρ u s := by
  apply Finset.sum_nonneg
  intro r _
  split
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

lemma physicalEdgeMass_le (m : ℕ) (ρ : Measure State) [IsProbabilityMeasure ρ]
    (u : FiniteState m) (s : Bool) :
    physicalEdgeMass m ρ u s ≤ prefixLaw ρ (Fin.snoc u s) := by
  rw [← prefixLaw_sum_snoc ρ (Fin.snoc u s)]
  apply Finset.sum_le_sum
  intro r _
  split
  · rfl
  · exact ENNReal.toReal_nonneg

lemma boundaryLogDelta_log_flows (m : ℕ) {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) (u : FiniteState m) :
    boundaryLogDelta m q ρ u =
      Real.log (((1-q)*prefixLaw ρ (Fin.snoc u true))/(q*prefixLaw ρ (Fin.snoc u false))) := by
  have hp : 0<1-q := sub_pos.mpr hQ
  have hμ := prefixReference_pos hq hQ u
  have ht := prefixLaw_pos (m+1) hq hQ ρ hρ (Fin.snoc u true)
  have hf := prefixLaw_pos (m+1) hq hQ ρ hρ (Fin.snoc u false)
  unfold boundaryLogDelta finiteLog
  rw [prefixReference_snoc,prefixReference_snoc]
  simp only [proposalWeight,if_true,Bool.false_eq_true,if_false]
  rw [Real.log_div ht.ne' (mul_ne_zero hμ.ne' hq.ne'),
    Real.log_div hf.ne' (mul_ne_zero hμ.ne' hp.ne'),
    Real.log_div (mul_ne_zero hp.ne' ht.ne') (mul_ne_zero hq.ne' hf.ne'),
    Real.log_mul hμ.ne' hq.ne',Real.log_mul hμ.ne' hp.ne',Real.log_mul hp.ne' ht.ne',
    Real.log_mul hq.ne' hf.ne']
  ring

def actualEndpointImbalance (m : ℕ) (q : ℝ) (ρ : Measure State) : ℝ :=
  ∑ u : FiniteState m, |q * physicalEdgeMass m ρ u false -
    (1-q) * physicalEdgeMass m ρ u true|

/-- Cutoff bound for the far-end entropy term, with actual truncated outward/inward
rates and the unread neighbour integrated against the genuine next-prefix law. -/
theorem actual_far_endpoint_cutoff (m : ℕ) {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ)
    {L : ℝ} (hL : 1≤L) :
    (∫ x, localEntropy (m+1) m q ρ x ∂ρ) ≤
      L*actualEndpointImbalance m q ρ + L*Real.exp (-L) := by
  rw [exact_far_endpoint_entropy]
  let mass : FiniteState m → ℝ := fun u => q*prefixLaw ρ (Fin.snoc u false) +
    (1-q)*prefixLaw ρ (Fin.snoc u true)
  have HM : (∑ u, mass u) ≤ 1 := by
    have H := actualR_normalized m ρ
    simp only [FA1F.mass,actualR,Fintype.sum_bool] at H
    rw [← H]
    apply Finset.sum_le_sum
    intro u _
    dsimp [mass]
    have Hf : 0≤prefixLaw ρ (Fin.snoc u false) := ENNReal.toReal_nonneg
    have Ht : 0≤prefixLaw ρ (Fin.snoc u true) := ENNReal.toReal_nonneg
    nlinarith [mul_nonneg hq.le Ht,mul_nonneg (sub_nonneg.mpr hQ.le) Hf]
  calc
    _ ≤ ∑ u : FiniteState m, (
          L * |q * physicalEdgeMass m ρ u false - (1-q)*physicalEdgeMass m ρ u true|  +
          (L*Real.exp (-L))*mass u) := by
      apply Finset.sum_le_sum
      intro u _
      rw [boundaryLogDelta_log_flows m hq hQ ρ hρ u]
      exact cutoff_signed_flows
        (mul_pos hq (prefixLaw_pos _ hq hQ ρ hρ _))
        (mul_pos (sub_pos.mpr hQ) (prefixLaw_pos _ hq hQ ρ hρ _))
        (mul_nonneg hq.le (physicalEdgeMass_nonneg m ρ u false))
        (mul_le_mul_of_nonneg_left (physicalEdgeMass_le m ρ u false) hq.le)
        (mul_nonneg (sub_nonneg.mpr hQ.le) (physicalEdgeMass_nonneg m ρ u true))
        (mul_le_mul_of_nonneg_left (physicalEdgeMass_le m ρ u true) (sub_nonneg.mpr hQ.le)) hL
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      have h0 : 0 ≤ L := by linarith
      have hcoef : 0 ≤ L * Real.exp (-L) := mul_nonneg h0 (Real.exp_pos _).le
      have hmass := mul_le_mul_of_nonneg_left HM hcoef
      rw [mul_one] at hmass
      exact add_le_add le_rfl hmass

#print axioms actual_far_endpoint_cutoff
end FA1FFront
