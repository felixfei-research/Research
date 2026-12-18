import BoseMarkedDyson

open scoped BigOperators Matrix Matrix.Norms.Operator ENNReal
open Set MeasureTheory
noncomputable section
namespace BoseTransfer
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def traceCLM : Mat ι →L[ℝ] ℝ := (Matrix.traceLinearMap ι ℝ ℝ).toContinuousLinearMap

theorem timeWord_nn_on (A B : Mat ι) (ha : ∀ i j,i≠j → 0 ≤ A i j) (hb : EntryNonneg B)
    (n : ℕ) {T : ℝ} (hT : 0 ≤ T) (x : Times n) (hx : x ∈ timeSimplex n T) :
    EntryNonneg (timeWord A B n T x) := by
  induction n generalizing T with
  | zero => exact exp_metzler_nonneg ha T hT
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := (simplex_last_equiv _ _ _).mp hx
    rw [timeWord]
    exact mul_entry_nonneg (mul_entry_nonneg (exp_metzler_nonneg ha _ (sub_nonneg.mpr h₁.2.le)) hb)
      (ih h₁.1.le _ h₂)

theorem markedTimeWord_nn_on (A : Mat ι) (B : Bool → Mat ι)
    (ha : ∀ i j,i≠j → 0 ≤ A i j) (hb : ∀ b, EntryNonneg (B b))
    (n : ℕ) {T : ℝ} (hT : 0 ≤ T) (x : Times n) (hx : x ∈ timeSimplex n T)
    (d : Fin n → Bool) : EntryNonneg (markedTimeWord A B n T x d) := by
  induction n generalizing T with
  | zero => exact exp_metzler_nonneg ha T hT
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := (simplex_last_equiv _ _ _).mp hx
    rw [markedTimeWord]
    exact mul_entry_nonneg (mul_entry_nonneg (exp_metzler_nonneg ha _ (sub_nonneg.mpr h₁.2.le)) (hb _))
      (ih h₁.1.le _ h₂ _)

theorem trace_simplex_integral (A B : Mat ι)
    (ha : ∀ i j,i≠j → 0 ≤ A i j) (hb : EntryNonneg B)
    (n : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    (∫⁻ x in timeSimplex n T, ENNReal.ofReal (timeWord A B n T x).trace) =
      ENNReal.ofReal (simplexTerm A B n T).trace := by
  change (∫⁻ x in timeSimplex n T, ENNReal.ofReal (traceCLM (timeWord A B n T x))) =
    ENNReal.ofReal (traceCLM (simplexTerm A B n T))
  have hI := simplexTerm_integrable A B n T
  rw [← ofReal_integral_eq_lintegral_ofReal (traceCLM.integrable_comp hI)]
  · apply congrArg ENNReal.ofReal
    exact traceCLM.integral_comp_comm hI
  · filter_upwards [ae_restrict_mem (simplex_measurable n T)] with x hx
    exact Finset.sum_nonneg fun i _ => timeWord_nn_on A B ha hb n hT x hx i i

theorem markedTimeWord_scaling (A : Mat ι) (B : Bool → Mat ι) (c : ℝ)
    (n : ℕ) (T : ℝ) (x : Times n) (d : Fin n → Bool) :
    markedTimeWord A (fun b => c • B b) n T x d =
      (c ^ n) • markedTimeWord A B n T x d := by
  induction n generalizing T with
  | zero => simp [markedTimeWord]
  | succ n ih =>
    rw [markedTimeWord,markedTimeWord,ih]
    simp only [mul_smul_comm,smul_mul_assoc,smul_smul,pow_succ]
 
theorem timeWord_scaling (A B : Mat ι) (c : ℝ) (n : ℕ) (T : ℝ) (x : Times n) :
    timeWord A (c • B) n T x = (c ^ n) • timeWord A B n T x := by
  induction n generalizing T with
  | zero => simp [timeWord]
  | succ n ih =>
    rw [timeWord,timeWord,ih]
    simp only [mul_smul_comm,smul_mul_assoc,smul_smul,pow_succ]

theorem markedWord_continuous (A : Mat ι) (B : Bool → Mat ι) (n : ℕ) (d : Fin n → Bool) :
    Continuous (Function.uncurry (fun (T : ℝ) (x : Times n) => markedTimeWord A B n T x d)) := by
  induction n with
  | zero => exact (matExp_continuous A).comp continuous_fst
  | succ n ih =>
    have hx : Continuous fun p : ℝ × Times (n+1) => p.2 (Fin.last n) :=
      (continuous_apply _).comp continuous_snd
    have hD : Continuous (fun p : ℝ × Times (n+1) => (p.2 (Fin.last n),Fin.init p.2)) :=
      hx.prodMk (continuous_pi fun i => (continuous_apply i.castSucc).comp continuous_snd)
    exact (((matExp_continuous A).comp (continuous_fst.sub hx)).mul continuous_const).mul
      ((ih (Fin.init d)).comp hD)

theorem sum_marked_trace_integral (A : Mat ι) (B : Bool → Mat ι)
    (ha : ∀ i j,i≠j → 0 ≤ A i j) (hb : ∀ b, EntryNonneg (B b)) (n : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    (∑ d : Fin n → Bool, ∫⁻ x in timeSimplex n T,
      ENNReal.ofReal (markedTimeWord A B n T x d).trace) =
    ∫⁻ x in timeSimplex n T, ENNReal.ofReal (timeWord A (B true+B false) n T x).trace := by
  rw [← lintegral_finset_sum]
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (simplex_measurable n T)] with x hx
    rw [← markedDyson_sum A B n T x,Matrix.trace_sum,ENNReal.ofReal_sum_of_nonneg]
    intro d hd
    exact Finset.sum_nonneg fun i _ => markedTimeWord_nn_on A B ha hb n hT x hx d i i
  · intro d hd
    exact ((traceCLM.continuous.comp ((markedWord_continuous A B n d).comp
      (continuous_const.prodMk continuous_id))).measurable).ennreal_ofReal

end BoseTransfer
