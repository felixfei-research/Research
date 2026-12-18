import FA1FFrontStationaryAsymmetry
open Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace FA1FFront

lemma healthyAfter_bounded (j l : ℕ) (x : State) :
    0≤healthyAfter j l x ∧ healthyAfter j l x≤1 := by
  unfold healthyAfter
  split <;> norm_num

lemma healthyAfter_push (j l : ℕ) (x : State) :
    healthyAfter (j+1) l (push x)=healthyAfter j l x := by
  unfold healthyAfter
  have E : (fun i : Fin l => push x (j+1+i.val))=(fun i : Fin l=>x (j+i.val)) := by
    funext i
    rw [show j+1+i.val=(j+i.val)+1 by omega]
    rfl
  rw [E]

lemma healthyAfter_pop (j l : ℕ) (x : State) (hx : x 0=true) :
    healthyAfter j l (pop x)=healthyAfter (j+1) l x := by
  unfold pop
  rw [if_pos hx]
  unfold healthyAfter
  have E : (fun i : Fin l => x (j+i.val+1))=(fun i : Fin l=>x (j+1+i.val)) := by
    funext i
    congr 1
    omega
  rw [E]

def healthyMarkerSum (M l : ℕ) (x : State) : ℝ :=
  ∑ j ∈ Finset.range M, healthyAfter (j+1) l x

def healthyMarkerCesaro (M l : ℕ) (x : State) : ℝ :=
  healthyMarkerSum M l x / M

lemma healthyMarkerCesaro_prefix (M l : ℕ) : prefixObservable (M+l) (healthyMarkerCesaro M l) := by
  intro x y H
  unfold healthyMarkerCesaro healthyMarkerSum
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have h := Finset.mem_range.mp hj
  exact healthyAfter_prefix (j+1) l x y (fun i hi=>H _ (by omega))

def healthyMarkerObs (M l : ℕ) : FrontContinuumObs :=
  BoundedContinuousFunction.mkOfCompact
    ⟨healthyMarkerCesaro M l,continuous_of_prefixObservable (healthyMarkerCesaro_prefix M l)⟩

lemma healthyMarkerObs_bounded (M l : ℕ) (x : State) : |healthyMarkerObs M l x|≤1 := by
  cases M with
  | zero => simp [healthyMarkerObs,healthyMarkerCesaro,healthyMarkerSum]
  | succ M =>
    change |healthyMarkerSum (M+1) l x / (M+1:ℕ)| ≤ 1
    have hn : (0:ℝ) < (M+1:ℕ) := by positivity
    have h0 : 0 ≤ healthyMarkerSum (M+1) l x :=
      Finset.sum_nonneg (fun j _ => (healthyAfter_bounded _ _ _).1)
    have h1 : healthyMarkerSum (M+1) l x ≤ (M+1:ℕ) := by
      unfold healthyMarkerSum
      calc
        _ ≤ ∑ j ∈ Finset.range (M+1), (1:ℝ) :=
          Finset.sum_le_sum (fun j _ => (healthyAfter_bounded _ _ _).2)
        _ = _ := by simp
    rw [abs_of_nonneg (div_nonneg h0 hn.le),div_le_iff₀ hn,one_mul]
    exact h1

lemma healthyMarkerSum_push_difference (M l : ℕ) (x : State) :
    healthyMarkerSum M l (push x)-healthyMarkerSum M l x = healthyAfter 0 l x-healthyAfter M l x := by
  unfold healthyMarkerSum
  simp_rw [healthyAfter_push]
  have H₁ := Finset.sum_range_succ (fun j=>healthyAfter j l x) M
  have H₂ := Finset.sum_range_succ' (fun j=>healthyAfter j l x) M
  linarith only [H₁,H₂]

lemma healthyMarkerSum_pop_difference (M l : ℕ) (x : State) (hx : x 0=true) :
    healthyMarkerSum M l (pop x)-healthyMarkerSum M l x =
      healthyAfter (M+1) l x-healthyAfter 1 l x := by
  unfold healthyMarkerSum
  simp_rw [healthyAfter_pop _ _ _ hx]
  have H₁ := Finset.sum_range_succ (fun j=>healthyAfter (j+1) l x) M
  have H₂ := Finset.sum_range_succ' (fun j=>healthyAfter (j+1) l x) M
  linarith only [H₁,H₂]

def frontShiftPart (q : ℝ) (f : State → ℝ) (x : State) : ℝ :=
  q*(f (push x)-f x) + (1-q)*(if x 0 then f (pop x)-f x else 0)

theorem actual_healthy_cesaro_shift_bound {q : ℝ} (hq : 0≤q) (hQ : q≤1)
    (M l : ℕ) (hM : M>0) (x : State) :
    |frontShiftPart q (healthyMarkerObs M l) x| ≤ 1/(M:ℝ) := by
  have hM' : (0:ℝ)<M := by exact_mod_cast hM
  have Hb (j k : ℕ) : |healthyAfter j l x-healthyAfter k l x| ≤ 1 := by
    have H₁ := healthyAfter_bounded j l x
    have H₂ := healthyAfter_bounded k l x
    rw [abs_le]
    constructor <;> linarith [H₁.1,H₁.2,H₂.1,H₂.2]
  unfold frontShiftPart
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hq,abs_of_nonneg (sub_nonneg.mpr hQ)]
  have hpush : |healthyMarkerObs M l (push x)-healthyMarkerObs M l x| ≤ 1/(M:ℝ) := by
    change |healthyMarkerSum M l (push x)/M-healthyMarkerSum M l x/M| ≤ _
    rw [← sub_div,healthyMarkerSum_push_difference,abs_div,abs_of_nonneg hM'.le]
    exact div_le_div_of_nonneg_right (Hb _ _) hM'.le
  have hpop : |(if x 0 then healthyMarkerObs M l (pop x)-healthyMarkerObs M l x else 0)| ≤ 1/(M:ℝ) := by
    split
    · rename_i H
      change |healthyMarkerSum M l (pop x)/M-healthyMarkerSum M l x/M| ≤ _
      rw [← sub_div,healthyMarkerSum_pop_difference _ _ _ H,abs_div,abs_of_nonneg hM'.le]
      exact div_le_div_of_nonneg_right (Hb _ _) hM'.le
    · simpa using div_nonneg zero_le_one hM'.le
  exact (add_le_add (mul_le_mul_of_nonneg_left hpush hq)
    (mul_le_mul_of_nonneg_left hpop (sub_nonneg.mpr hQ))).trans_eq (by ring)

#print axioms actual_healthy_cesaro_shift_bound
end FA1FFront
