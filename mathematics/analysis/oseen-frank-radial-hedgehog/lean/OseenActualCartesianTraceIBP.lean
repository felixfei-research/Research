import OseenActualCartesianIBP
open MeasureTheory BigOperators
noncomputable section
namespace OseenStability
def jet (v:V→V) (x:V) : M := fun i j=>pd (fun y=>v y i) j x

theorem tr_sum (A:M) : tr A = ∑ i:Fin 3,A i i := by
  simp [tr,Fin.sum_univ_three]
theorem ct_sum (A B:M) : ct A B = ∑ i:Fin 3,∑ j:Fin 3,A i j*B i j := by
  simp [ct,dot,Fin.sum_univ_three]
theorem tr_sq_sum (A:M) : (tr A)^2=∑ i:Fin 3,∑ j:Fin 3,A i i*A j j := by
  simp [tr,Fin.sum_univ_three];ring

theorem jet_pair_integrable (v:V→V) (hc:∀ i,HasCompactSupport (fun y=>v y i))
    (hs:∀ i,ContDiff ℝ 2 (fun y=>v y i)) (i j k l:Fin 3) :
    Integrable (fun x=>jet v x i j*jet v x k l) := by
  exact ((pd_cont _ ((hs i).of_le (by norm_num)) j).mul
    (pd_cont _ ((hs k).of_le (by norm_num)) l)).integrable_of_hasCompactSupport
      ((pd_support _ (hc i) j).mul_right)

theorem actual_cartesian_double_ibp (v:V→V) (hc:∀ i,HasCompactSupport (fun y=>v y i))
    (hs:∀ i,ContDiff ℝ 2 (fun y=>v y i)) :
    (∫ x,(tr (jet v x))^2)=∫ x,ct (jet v x) (trans (jet v x)) := by
  simp_rw [tr_sq_sum,ct_sum,trans]
  rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>jet_pair_integrable v hc hs i i j j)),
      integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>jet_pair_integrable v hc hs i j j i))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finset_sum _ (fun j _=>jet_pair_integrable v hc hs i i j j),
      integral_finset_sum _ (fun j _=>jet_pair_integrable v hc hs i j j i)]
  apply Finset.sum_congr rfl
  intro j hj
  exact actual_mixed_ibp (fun y=>v y i) (fun y=>v y j) (hs i) (hs j) (hc i) (hc j) i j

#print axioms actual_cartesian_double_ibp
end OseenStability
