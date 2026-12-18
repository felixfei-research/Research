import FA1FFrontBoundaryCutoff
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace FA1FFront

private lemma square_le_flow_of_le {a b : ℝ} (ha : 0<a) (hb : 0<b) (h : b≤a) :
    (a-b)^2/(a+b) ≤ (a-b)*Real.log (a/b) := by
  have E : 1 - (a/b)⁻¹ = (a-b)/a := by field_simp
  have H := Real.one_sub_inv_le_log_of_pos (div_pos ha hb)
  rw [E] at H
  calc
    _ ≤ (a-b)^2/a := div_le_div_of_nonneg_left (sq_nonneg _) ha (by linarith)
    _ = (a-b)*((a-b)/a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left H (sub_nonneg.mpr h)

private lemma square_le_flow {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (a-b)^2/(a+b) ≤ (a-b)*Real.log (a/b) := by
  by_cases h : b≤a
  · exact square_le_flow_of_le ha hb h
  have H := square_le_flow_of_le hb ha (le_of_not_ge h)
  have E : (b-a)^2/(b+a)=(a-b)^2/(a+b) := by ring
  rw [E,Real.log_div hb.ne' ha.ne'] at H
  rw [Real.log_div ha.ne' hb.ne']
  convert H using 1 <;> ring

def enabledOutMass (m : ℕ) (q : ℝ) (ρ : Measure State) (u : FiniteState m) (r : Bool) : ℝ :=
  if canEnd u r then q*prefixLaw ρ (Fin.snoc (Fin.snoc u false) r) else 0

def enabledInMass (m : ℕ) (q : ℝ) (ρ : Measure State) (u : FiniteState m) (r : Bool) : ℝ :=
  if canEnd u r then (1-q)*prefixLaw ρ (Fin.snoc (Fin.snoc u true) r) else 0

/-- Site m+1 as an interior site of the true length m+2 prefix. -/
def nextPrefixEndpointDissipation (m : ℕ) (q : ℝ) (ρ : Measure State) : ℝ :=
  ∑ p : FiniteState m × Bool,
    let a := enabledOutMass m q ρ p.1 p.2
    let b := enabledInMass m q ρ p.1 p.2
    (a-b)*Real.log (a/b)

lemma physical_flows_sum (m : ℕ) (q : ℝ) (ρ : Measure State) (u : FiniteState m) :
    q * physicalEdgeMass m ρ u false - (1-q)*physicalEdgeMass m ρ u true =
    ∑ r : Bool, (enabledOutMass m q ρ u r - enabledInMass m q ρ u r) := by
  unfold physicalEdgeMass enabledOutMass enabledInMass
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  split <;> simp

theorem actual_endpoint_imbalance_sq (m : ℕ) {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) :
    actualEndpointImbalance m q ρ ^ 2 ≤ nextPrefixEndpointDissipation m q ρ := by
  let a : FiniteState m × Bool → ℝ := fun p => enabledOutMass m q ρ p.1 p.2
  let b : FiniteState m × Bool → ℝ := fun p => enabledInMass m q ρ p.1 p.2
  let g := fun p => (a p-b p)^2/(a p+b p)
  have hab (p) :
      (0<a p ∧ 0<b p) ∨ (a p=0 ∧ b p=0) := by
    by_cases H : canEnd p.1 p.2 = true
    · apply Or.inl
      constructor
      · simpa [a,enabledOutMass,H] using mul_pos hq
          (prefixLaw_pos (m+2) hq hQ ρ hρ (Fin.snoc (Fin.snoc p.1 false) p.2))
      · simpa [b,enabledInMass,H] using mul_pos (sub_pos.mpr hQ)
          (prefixLaw_pos (m+2) hq hQ ρ hρ (Fin.snoc (Fin.snoc p.1 true) p.2))
    · exact Or.inr ⟨by simp [a,enabledOutMass,H], by simp [b,enabledInMass,H]⟩
  have hg (p) : 0 ≤ g p := by
    rcases hab p with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact div_nonneg (sq_nonneg _) (add_nonneg ha.le hb.le)
    · simp [g,ha,hb]
  have hmass (p) : 0 ≤ a p + b p := by
    rcases hab p with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact add_nonneg ha.le hb.le
    · simp [ha,hb]
  have he (p) : |a p-b p|^2 = g p*(a p+b p) := by
    rw [sq_abs]
    rcases hab p with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact (div_mul_cancel₀ _ (add_pos ha hb).ne').symm
    · simp [g,ha,hb]
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul Finset.univ
    (fun p _ => hg p) (fun p _ => hmass p) (fun p _ => he p)
  have hbnd : actualEndpointImbalance m q ρ ≤ ∑ p, |a p-b p| := by
    unfold actualEndpointImbalance
    simp_rw [physical_flows_sum]
    dsimp only [a,b]
    rw [Fintype.sum_prod_type (fun p : FiniteState m × Bool =>
      |enabledOutMass m q ρ p.1 p.2 - enabledInMass m q ρ p.1 p.2|)]
    apply Finset.sum_le_sum
    intro u _
    exact Finset.abs_sum_le_sum_abs _ _
  have hm : (∑ p, (a p+b p)) ≤ 1 := by
    have H : (∑ v : FiniteState (m+2), prefixLaw ρ v) = 1 := by
      simpa using (prefix_integral_exact (fun _ : FiniteState (m+2) => (1:ℝ)) ρ).symm
    conv_rhs => rw [← H, sum_endChart, sum_endChart]
    dsimp only [a,b]
    rw [Fintype.sum_prod_type (fun p : FiniteState m × Bool =>
      enabledOutMass m q ρ p.1 p.2 + enabledInMass m q ρ p.1 p.2)]
    apply Finset.sum_le_sum
    intro u _
    rw [Fintype.sum_bool]
    simp only [Fintype.sum_bool,a,b,enabledOutMass,enabledInMass]
    have h (s r : Bool) : 0 ≤ prefixLaw ρ (Fin.snoc (Fin.snoc u s) r) := ENNReal.toReal_nonneg
    have k (r : Bool) : (if canEnd u r then q*prefixLaw ρ (Fin.snoc (Fin.snoc u false) r) else 0)
          ≤ prefixLaw ρ (Fin.snoc (Fin.snoc u false) r) := by
      split
      · exact mul_le_of_le_one_left (h _ _) hQ.le
      · exact h _ _
    have k' (r : Bool) : (if canEnd u r then (1-q)*prefixLaw ρ (Fin.snoc (Fin.snoc u true) r) else 0)
          ≤ prefixLaw ρ (Fin.snoc (Fin.snoc u true) r) := by
      split
      · exact mul_le_of_le_one_left (h _ _) (by linarith)
      · exact h _ _
    linarith only [k false,k true,k' false,k' true]
  have hd : (∑ p, g p) ≤ nextPrefixEndpointDissipation m q ρ := by
    apply Finset.sum_le_sum
    intro p _
    rcases hab p with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact square_le_flow ha hb
    · change g p ≤ (a p-b p)*Real.log (a p/b p)
      simp [g,ha,hb]
  calc
    _ ≤ (∑ p, |a p-b p|)^2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _=>abs_nonneg _)) hbnd 2
    _ ≤ _ := hcs.trans ((mul_le_of_le_one_right (Finset.sum_nonneg (fun p _ => hg p)) hm).trans hd)

#print axioms actual_endpoint_imbalance_sq
end FA1FFront
