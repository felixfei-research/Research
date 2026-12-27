import ChasmanActualHaarOrthogonality

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Matrix
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1700000

lemma plate_trace_entry_integrable {d:ℕ}(i j:Fin d):
    Integrable (fun R:PlateOG d=>plateTraceWeight d R*plateEntryWeight i j R) (plateOGHaar d):=by
  have E:Integrable (fun R:PlateOG d=>(d:ℝ)*(∑k,plateEntryWeight k k R*plateEntryWeight i j R))
      (plateOGHaar d):=(integrable_finset_sum _ (fun k _=>plate_entry_product_integrable k k i j)).const_mul _
  convert E using 1
  funext R
  unfold plateTraceWeight plateEntryWeight
  rw [mul_assoc,Finset.sum_mul]

lemma plate_haar_trace_entry_identity {d:ℕ}(i j:Fin d):
    (∫R,plateTraceWeight d R*plateEntryWeight i j R ∂(plateOGHaar d))=if i=j then 1 else 0:=by
  let ν:=plateOGHaar d
  have E(R:PlateOG d):plateTraceWeight d R*plateEntryWeight i j R=
    (d:ℝ)*(∑k,plateEntryWeight k k R*plateEntryWeight i j R):=by
    unfold plateTraceWeight plateEntryWeight
    rw [mul_assoc,Finset.sum_mul]
  simp_rw [E,integral_const_mul]
  rw [integral_finset_sum _ (fun k _=>plate_entry_product_integrable k k i j)]
  simp_rw [plate_haar_entry_orthogonality]
  have H:(∑k:Fin d,if k=i∧k=j then 1/(d:ℝ) else 0)=
    if i=j then 1/(d:ℝ) else 0:=by
    by_cases hij:i=j
    · subst j;simp [Finset.sum_ite_eq']
    · rw [if_neg hij]
      apply Finset.sum_eq_zero
      intro k hk;rw [if_neg (fun h=>hij (h.1.symm.trans h.2))]
  rw [H]
  by_cases hij:i=j
  · rw [if_pos hij,if_pos hij]
    have hd:0<(d:ℝ):=by exact_mod_cast (show 0<d from Nat.zero_lt_of_lt i.isLt)
    field_simp [hd.ne']
  · simp [hij]

def plateDegreeOneFunction {d:ℕ}(ρ:Fin d→ℝ→ℝ)(x:Fin d→ℝ):ℝ:=
  ∑j,ρ j (actualRadius x)*(x j/actualRadius x)

lemma plate_degree_one_function_meas {d:ℕ}(ρ:Fin d→ℝ→ℝ)(hρ:∀j,Measurable (ρ j)):
    Measurable (plateDegreeOneFunction ρ):=by
  unfold plateDegreeOneFunction
  exact Finset.measurable_sum _ (fun j _=>(hρ j |>.comp actual_radius_continuous.measurable).mul
    ((continuous_apply j).measurable.div actual_radius_continuous.measurable))

lemma plate_degree_one_rotated_formula {d:ℕ}(ρ:Fin d→ℝ→ℝ)(R:PlateOG d)(x:Fin d→ℝ):
    plateRotFun R⁻¹ (plateDegreeOneFunction ρ) x=
      ∑j,∑k,(ρ j (actualRadius x)*x k/actualRadius x)*plateEntryWeight k j R:=by
  unfold plateRotFun plateDegreeOneFunction
  rw [plate_ortho_radius]
  apply Finset.sum_congr rfl
  intro j hj
  change ρ j (actualRadius x)*((((R⁻¹:PlateOG d):Matrix (Fin d) (Fin d) ℝ)*ᵥx) j/actualRadius x)=_
  rw [plate_ortho_inv_matrix]
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,plateEntryWeight]
  rw [←mul_div_assoc,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- Haar trace average acts as the identity on every literal angular
degree-one function, for arbitrary radial profiles, including the
origin convention. Thus the preceding first-sector construction
is not just a function with a suggestive formula. -/
theorem plate_haar_degree_one_identity {d:ℕ}(ρ:Fin d→ℝ→ℝ)(x:Fin d→ℝ):
    plateHaarAvgF (plateTraceWeight d) (plateDegreeOneFunction ρ) x=plateDegreeOneFunction ρ x:=by
  let ν:=plateOGHaar d
  let c(j k:Fin d):ℝ:=ρ j (actualRadius x)*x k/actualRadius x
  unfold plateHaarAvgF plateProbabilityAverage plateHaarRotF
  rw [show (fun R:PlateOG d=>plateTraceWeight d R*plateRotFun R⁻¹ (plateDegreeOneFunction ρ) x)=
    (fun R=>∑j,∑k,c j k*(plateTraceWeight d R*plateEntryWeight k j R)) by
      funext R
      rw [plate_degree_one_rotated_formula,Finset.mul_sum]
      apply Finset.sum_congr rfl;intro j hj
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro k hk;ring]
  have hI(j k:Fin d):Integrable (fun R=>c j k*(plateTraceWeight d R*plateEntryWeight k j R)) ν:=
    (plate_trace_entry_integrable k j).const_mul _
  have hS(j:Fin d):Integrable (fun R=>∑k,c j k*(plateTraceWeight d R*plateEntryWeight k j R)) ν:=
    integrable_finset_sum _ (fun k _=>hI j k)
  rw [integral_finset_sum _ (fun j _=>hS j)]
  unfold plateDegreeOneFunction
  apply Finset.sum_congr rfl
  intro j hj
  rw [integral_finset_sum _ (fun k _=>hI j k)]
  have E(k:Fin d):(∫R,c j k*(plateTraceWeight d R*plateEntryWeight k j R) ∂ν)=if k=j then c j k else 0:=by
    rw [integral_const_mul,plate_haar_trace_entry_identity,mul_ite,mul_one,mul_zero]
  calc
    _=∑k:Fin d,if k=j then c j k else 0:=Finset.sum_congr rfl (fun k _=>E k)
    _=c j j:=by simp [Finset.sum_ite_eq']
    _=_:=by unfold c;ring

#print axioms plate_haar_trace_entry_identity
#print axioms plate_haar_degree_one_identity
end
end ChasmanFreePlate
