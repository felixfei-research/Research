import ASEPActualBulkZeroDegree
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def actualBulkWeightedPair (S:Finset Site) (w:Site→ℂ) (n:ℕ) (f g:Finset Site→ℂ):ℂ:=
  ∑v∈S,w v*actualBulkPhysicalPairing n v f g

theorem actualBulkWeightedDifferenceBound (S:Finset Site) (w:Site→ℂ)
    (n:ℕ) (f F g G:Finset Site→ℂ):
    ENNReal.ofReal (‖actualBulkWeightedPair S w n f G-actualBulkWeightedPair S w n F g‖)≤
      ∑v∈S,ENNReal.ofReal (‖w v‖)*ENNReal.ofReal (‖actualBulkPhysicalPairing n v f G-actualBulkPhysicalPairing n v F g‖):=by
  unfold actualBulkWeightedPair
  rw [←Finset.sum_sub_distrib]
  simp_rw [←mul_sub]
  apply (ENNReal.ofReal_le_ofReal (norm_sum_le S _)).trans_eq
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _)]
  simp_rw [norm_mul,ENNReal.ofReal_mul (norm_nonneg _)]

theorem actualBulkFiniteDirectionSummation (S:Finset Site) (w:Site→ℂ) (X:ℕ→Site→ℝ≥0∞) (K:ℝ≥0∞)
    (h:∀v∈S,(∑'n,X n v)≤K):
    (∑'n,∑v∈S,ENNReal.ofReal (‖w v‖)*X n v)≤(∑v∈S,ENNReal.ofReal (‖w v‖))*K:=by
  classical
  induction S using Finset.induction_on with
  | empty=>simp
  | @insert v S hv ih=>
    simp only [Finset.sum_insert hv,ENNReal.tsum_add,ENNReal.tsum_mul_left,add_mul]
    exact add_le_add (mul_le_mul_left' (h v (Finset.mem_insert_self v S)) _)
      (ih (fun a ha=>h a (Finset.mem_insert_of_mem ha)))

theorem actualBulkWeightedGlobalDifference (S:Finset Site) (w:Site→ℂ)
    (u U:ℕ→Finset Site→ℂ) (K:ℝ≥0∞)
    (h:∀v∈S,(∑'k:ℕ,ENNReal.ofReal (‖actualBulkPhysicalPairing (k+1) v (u (k+1)) (U (k+2))-
      actualBulkPhysicalPairing (k+1) v (U (k+1)) (u (k+2))‖))≤K):
    (∑'k:ℕ,ENNReal.ofReal (‖actualBulkWeightedPair S w (k+1) (u (k+1)) (U (k+2))-
      actualBulkWeightedPair S w (k+1) (U (k+1)) (u (k+2))‖))≤
    (∑v∈S,ENNReal.ofReal (‖w v‖))*K:=by
  apply (ENNReal.tsum_le_tsum (fun k=>actualBulkWeightedDifferenceBound S w (k+1) (u (k+1)) (U (k+1)) (u (k+2)) (U (k+2)))).trans
  exact actualBulkFiniteDirectionSummation S w _ K h

#print axioms actualBulkWeightedGlobalDifference
end
end ASEPTwoPin
