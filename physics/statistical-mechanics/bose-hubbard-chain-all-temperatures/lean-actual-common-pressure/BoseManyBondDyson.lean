import BoseDysonTrace
import BoseWindingMatrix

open scoped BigOperators Matrix Matrix.Norms.Operator ENNReal
open Set MeasureTheory
noncomputable section
namespace BoseTransfer
set_option maxHeartbeats 3000000
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

def edgeMarkedTimeWord (A : Mat ι) (B : κ → Mat ι) :
    (n : ℕ) → ℝ → Times n → (Fin n → κ) → Mat ι
  | 0,T,_,_ => matExp A T
  | n+1,T,x,d =>
    matExp A (T-x (Fin.last n)) * B (d (Fin.last n)) *
      edgeMarkedTimeWord A B n (x (Fin.last n)) (Fin.init x) (Fin.init d)

theorem edgeMarkedDyson_sum (A : Mat ι) (B : κ → Mat ι) (n : ℕ) (T : ℝ) (x : Times n) :
    ∑ d : Fin n → κ, edgeMarkedTimeWord A B n T x d =
      timeWord A (∑ d, B d) n T x := by
  classical
  induction n generalizing T with
  | zero =>
    have : Unique (Fin 0 → κ) := Pi.uniqueOfIsEmpty _
    simp [edgeMarkedTimeWord,timeWord]
  | succ n ih =>
    letI : MeasurableSpace κ := ⊤
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => κ) (Fin.last n)).toEquiv
    rw [← (Equiv.sum_comp e.symm (edgeMarkedTimeWord A B (n+1) T x)), Fintype.sum_prod_type]
    have E (b : κ) (d : Fin n → κ) :
        edgeMarkedTimeWord A B (n+1) T x (e.symm (b,d)) =
          matExp A (T-x (Fin.last n)) * B b *
            edgeMarkedTimeWord A B n (x (Fin.last n)) (Fin.init x) d := by
      rw [edgeMarkedTimeWord]
      have hh := e.apply_symm_apply (b,d)
      have h1 : e.symm (b,d) (Fin.last n) = b := congrArg Prod.fst hh
      have h2 : Fin.init (e.symm (b,d)) = d := by
        funext i
        have h3 := congrFun (congrArg Prod.snd hh) i
        change e.symm (b,d) ((Fin.last n).succAbove i) = d i at h3
        simpa only [Fin.succAbove_last] using h3
      rw [h1,h2]
    simp_rw [E,←Finset.mul_sum,ih]
    rw [timeWord, Finset.mul_sum, Finset.sum_mul]

theorem edgeMarkedTimeWord_nn_on (A : Mat ι) (B : κ → Mat ι)
    (ha : ∀ i j,i≠j → 0 ≤ A i j) (hb : ∀ b, EntryNonneg (B b))
    (n : ℕ) {T : ℝ} (hT : 0 ≤ T) (x : Times n) (hx : x ∈ timeSimplex n T)
    (d : Fin n → κ) : EntryNonneg (edgeMarkedTimeWord A B n T x d) := by
  induction n generalizing T with
  | zero => exact exp_metzler_nonneg ha T hT
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := (simplex_last_equiv _ _ _).mp hx
    rw [edgeMarkedTimeWord]
    exact mul_entry_nonneg (mul_entry_nonneg (exp_metzler_nonneg ha _ (sub_nonneg.mpr h₁.2.le)) (hb _))
      (ih h₁.1.le _ h₂ _)


theorem edgeMarkedWord_continuous (A : Mat ι) (B : κ → Mat ι) (n : ℕ) (d : Fin n → κ) :
    Continuous (Function.uncurry (fun (T : ℝ) (x : Times n) => edgeMarkedTimeWord A B n T x d)) := by
  induction n with
  | zero => exact (matExp_continuous A).comp continuous_fst
  | succ n ih =>
    have hx : Continuous fun p : ℝ × Times (n+1) => p.2 (Fin.last n) :=
      (continuous_apply _).comp continuous_snd
    have hD : Continuous (fun p : ℝ × Times (n+1) => (p.2 (Fin.last n),Fin.init p.2)) :=
      hx.prodMk (continuous_pi fun i => (continuous_apply i.castSucc).comp continuous_snd)
    exact (((matExp_continuous A).comp (continuous_fst.sub hx)).mul continuous_const).mul
      ((ih (Fin.init d)).comp hD)

theorem sum_edgeMarked_trace_integral (A : Mat ι) (B : κ → Mat ι)
    (ha : ∀ i j,i≠j → 0 ≤ A i j) (hb : ∀ b, EntryNonneg (B b)) (n : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    (∑ d : Fin n → κ, ∫⁻ x in timeSimplex n T,
      ENNReal.ofReal (edgeMarkedTimeWord A B n T x d).trace) =
    ∫⁻ x in timeSimplex n T, ENNReal.ofReal (timeWord A (∑ d, B d) n T x).trace := by
  rw [← lintegral_finset_sum]
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (simplex_measurable n T)] with x hx
    rw [← edgeMarkedDyson_sum A B n T x,Matrix.trace_sum,ENNReal.ofReal_sum_of_nonneg]
    intro d hd
    exact Finset.sum_nonneg fun i _ => edgeMarkedTimeWord_nn_on A B ha hb n hT x hx d i i
  · intro d hd
    exact ((traceCLM.continuous.comp ((edgeMarkedWord_continuous A B n d).comp
      (continuous_const.prodMk continuous_id))).measurable).ennreal_ofReal


/-- Each physical hopping edge contributes the same two marked ladder hops. -/
def actualLatticeOpenMark {L Q : ℕ} (β J : ℝ) (d : Fin (L-1) × Bool) :
    Mat (WindingTilt.Config L Q) :=
  (β*J) • (if d.2 then BoseWinding.ordinaryHop (BoseWinding.right d.1) (BoseWinding.left d.1)
    else BoseWinding.ordinaryHop (BoseWinding.left d.1) (BoseWinding.right d.1))

theorem actualLatticeOpenGenerator {L Q : ℕ} (β U μ J : ℝ) :
    ((-β) • (BoseWinding.onsite U μ : Mat (WindingTilt.Config L Q))) +
      (∑ d, actualLatticeOpenMark β J d) = (-β) • BoseWinding.H U μ J := by
  classical
  unfold actualLatticeOpenMark BoseWinding.H
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_bool,← smul_add,← Finset.smul_sum,smul_sub,smul_smul,neg_mul,neg_smul]

end BoseTransfer
