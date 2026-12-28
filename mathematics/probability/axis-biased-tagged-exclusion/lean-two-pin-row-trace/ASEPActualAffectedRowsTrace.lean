import ASEPActualComplexRowTraceL2
open Finset BigOperators ENNReal
namespace ASEPTwoPin
noncomputable section

def rowHitMass (n:ℕ) (h:Finset Site→ℂ) (z:Site) (D:Finset ℤ) : ℝ≥0∞ := by
  classical
  exact ∑' B:Finset Site, if B.card=n ∧ z∈B ∧ ∃ y∈B, y≠z ∧ y.2∈D then ENNReal.ofReal (‖h B‖^2) else 0

def rowCloud (n:ℕ) (h:Finset Site→ℂ) (z:Site) (d:ℤ) (B:Finset Site) : ℝ≥0∞ := by
  classical
  exact ∑' t:ℤ, if z≠(t,d) ∧ B.card=n ∧ z∈B ∧ (t,d)∈B then ENNReal.ofReal (‖h B‖^2) else 0

theorem rowTrace_eq_clouds (n:ℕ) (h:Finset Site→ℂ) (z:Site) (d:ℤ) :
    rowTrace n h z d=∑' B, rowCloud n h z d B := by
  classical
  unfold rowTrace rowCloud
  trans (∑' t:ℤ, ∑' B:Finset Site, if z≠(t,d) ∧ B.card=n ∧ z∈B ∧ (t,d)∈B then ENNReal.ofReal (‖h B‖^2) else 0)
  · exact ENNReal.tsum_prod (f:=fun (t:ℤ) (B:Finset Site)=>if z≠(t,d) ∧ B.card=n ∧ z∈B ∧ (t,d)∈B then ENNReal.ofReal (‖h B‖^2) else 0)
  · exact ENNReal.tsum_comm

theorem tsum_finset_ennreal {α β:Type*} (D:Finset α) (f:α→β→ℝ≥0∞) :
    (∑' b,∑ d∈D, f d b)=∑ d∈D,∑' b,f d b := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha,ENNReal.tsum_add,ih]

theorem rowHit_le_trace (n:ℕ) (h:Finset Site→ℂ) (z:Site) (D:Finset ℤ) :
    rowHitMass n h z D≤∑ d∈D,rowTrace n h z d := by
  classical
  simp_rw [rowTrace_eq_clouds]
  rw [←tsum_finset_ennreal]
  unfold rowHitMass
  apply ENNReal.tsum_le_tsum;intro B
  split_ifs with hh
  · obtain ⟨hc,hz,y,hy,hyz,hd⟩:=hh
    apply le_trans _ (Finset.single_le_sum (fun _ _=>zero_le _) hd)
    unfold rowCloud
    apply le_trans _ (ENNReal.le_tsum y.1)
    have hne:z≠(y.1,y.2):=by simpa using hyz.symm
    have hy':(y.1,y.2)∈B:=by simp [hy]
    simp [hne,hc,hz,hy']
  · exact zero_le _

/-- Actual raising restriction: child has anchor and at least one distinct particle in any of finitely many affected horizontal rows. -/
theorem actualAffectedRowsTrace (n:ℕ) (h:Finset Site→ℂ) (hcard:∀ B,B.card≠n→h B=0)
    (hl2:Summable (fun B=>‖h B‖^2)) (z:Site) (D:Finset ℤ) :
    rowHitMass n h z D≤(D.card:ℝ≥0∞)*4*((n-1:ℕ):ℝ≥0∞)*complexExchangeEnergy n h := by
  apply (rowHit_le_trace n h z D).trans
  calc
    _ ≤ ∑ d∈D,4*((n-1:ℕ):ℝ≥0∞)*complexExchangeEnergy n h := Finset.sum_le_sum (fun d _=>actualRowTraceL2 n h hcard hl2 z d)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; ring

#print axioms rowTrace_eq_clouds
#print axioms rowHit_le_trace
#print axioms actualAffectedRowsTrace
end
end ASEPTwoPin
