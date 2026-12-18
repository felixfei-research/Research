import FA1FFrontEndpointDissipation
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace FA1FFront

lemma localEntropy_prefix (m : ℕ) {i : ℕ} (hi : i < m) (q : ℝ) (ρ : Measure State) :
    prefixObservable (m+1) (localEntropy m i q ρ) := by
  intro x y H
  have hlegal : legal x i = legal y i := by
    unfold legal
    rw [H (i-1) (by omega), H (i+1) (by omega)]
  have hfa := prefixLogLikelihood_prefix m q ρ
  have hℓ (s : Bool) :
      prefixLogLikelihood m q ρ (legalRefresh x i s) =
        prefixLogLikelihood m q ρ (legalRefresh y i s) := by
    apply hfa
    intro j hj
    simp only [legalRefresh,hlegal,H j (by omega : j<m+1)]
  unfold localEntropy
  rw [hlegal,hℓ true,hℓ false,hfa x y (fun j hj=>H j (by omega))]

lemma pushEntropy_prefix (m : ℕ) (q : ℝ) (ρ : Measure State) :
    prefixObservable (m+1) (fun x => q*(prefixLogLikelihood m q ρ (push x)-
      prefixLogLikelihood m q ρ x)) := by
  intro x y H
  have hfa := prefixLogLikelihood_prefix m q ρ
  have hp := hfa (push x) (push y) (by
    intro j hj
    cases j with
    | zero => rfl
    | succ j => exact H j (by omega))
  dsimp only
  rw [hp,hfa x y (fun j hj=>H j (by omega))]

lemma popEntropy_prefix (m : ℕ) (q : ℝ) (ρ : Measure State) :
    prefixObservable (m+1) (fun x => (1-q)*(if x 0 then prefixLogLikelihood m q ρ (pop x)-
      prefixLogLikelihood m q ρ x else 0)) := by
  intro x y H
  have h := H 0 (by omega)
  have hfa := prefixLogLikelihood_prefix m q ρ
  have hp := hfa (pop x) (pop y) (by
    intro j hj
    unfold pop
    rw [h]
    split
    · exact H (j+1) (by omega)
    · exact H j (by omega))
  change (1-q)*(if x 0 then _ else 0) = (1-q)*(if y 0 then _ else 0)
  rw [hp,hfa x y (fun j hj=>H j (by omega)),h]

lemma integrable_prefix {m : ℕ} {f : State → ℝ} (hf : prefixObservable m f)
    (ρ : Measure State) [IsFiniteMeasure ρ] : Integrable f ρ :=
  (BoundedContinuousFunction.mkOfCompact ⟨f,continuous_of_prefixObservable hf⟩).integrable _

def actualBulkEntropy (m : ℕ) (q : ℝ) (ρ : Measure State) : ℝ :=
  -∑ i ∈ Finset.range m, ∫ x,localEntropy (m+1) i q ρ x ∂ρ

/-- Exact stationary entropy balance (1), with bulk, endpoint and shifts of the actual
pinned generator and literal front drift. Site indices in this theorem are zero-based. -/
theorem actual_front_entropy_balance (m : ℕ) {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) :
    0 = -actualBulkEntropy m q ρ + (∫ x,localEntropy (m+1) m q ρ x ∂ρ) +
      (FA1F.theta (1-q) * (∫ x,frontDrift q x ∂ρ) -
        FA1F.J (actualR m ρ) (actualT m ρ) (1-q) q -
        q * FA1F.entropyIncrement (actualR m ρ) (proposalWeight q) +
        (1-q) * FA1F.entropyIncrement (actualT m ρ) (proposalWeight q) -
        FA1F.crossIncrement (actualR m ρ) (actualT m ρ) (1-q)) := by
  let f := prefixLogLikelihood (m+1) q ρ
  let loc : State → ℝ := fun x => ∑ i ∈ Finset.range (m+1), localEntropy (m+1) i q ρ x
  let up : State → ℝ := fun x => q*(f (push x)-f x)
  let down : State → ℝ := fun x => (1-q)*(if x 0 then f (pop x)-f x else 0)
  have E : frontGenerator (m+1) q f = (loc+up)+down := rfl
  have Il : Integrable loc ρ := integrable_finset_sum _ (fun i hi =>
    integrable_prefix (localEntropy_prefix _ (Finset.mem_range.mp hi) q ρ) ρ)
  have Iu : Integrable up ρ := integrable_prefix (pushEntropy_prefix _ q ρ) ρ
  have Id : Integrable down ρ := integrable_prefix (popEntropy_prefix _ q ρ) ρ
  let bf := BoundedContinuousFunction.mkOfCompact ⟨f,continuous_of_prefixObservable
    (prefixLogLikelihood_prefix _ q ρ)⟩
  have S : (∫ x,frontGenerator (m+1) q f x ∂ρ)=0 :=
    actual_stationary_front_cylinder_identity (m+1) hq.le hQ.le ρ hρ bf
      (prefixLogLikelihood_prefix _ q ρ)
  rw [E] at S
  change (∫ x, (loc x+up x)+down x ∂ρ)=0 at S
  have I0 : Integrable (fun x => loc x+up x) ρ := Il.add Iu
  rw [integral_add I0 Id] at S
  change (∫ x, loc x+up x ∂ρ) + (∫ x, down x ∂ρ)=0 at S
  rw [integral_add Il Iu] at S
  dsimp only [loc] at S
  rw [integral_finset_sum _ (fun i hi =>
    integrable_prefix (localEntropy_prefix _ (Finset.mem_range.mp hi) q ρ) ρ),
    Finset.sum_range_succ] at S
  have H := actual_front_shift_entropy m hq hQ ρ hρ
  rw [actual_shift_drift m q ρ] at H
  change _ + (∫ x,up x ∂ρ) + (∫ x,down x ∂ρ)=0 at S
  rw [add_assoc] at S
  change (∫ x,up x ∂ρ) + (∫ x,down x ∂ρ)=_ at H
  rw [H] at S
  simpa [actualBulkEntropy] using S.symm

#print axioms actual_front_entropy_balance
end FA1FFront
