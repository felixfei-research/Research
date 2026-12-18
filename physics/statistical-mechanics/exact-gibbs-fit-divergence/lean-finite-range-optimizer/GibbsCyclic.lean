import GibbsBinary
import GibbsPressure
import Mathlib.Logic.Equiv.Fin.Rotate
open scoped BigOperators
open Filter Set
namespace GibbsFit
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
noncomputable def sampleFlow {N : ℕ} (w : Fin N → E) (e : E) : ℝ := by
  classical
  exact (∑ i : Fin N, if w i = e then (1:ℝ) else 0) / N
theorem sampleFlow_mean {N : ℕ} (w : Fin N → E) (f : E → ℝ) :
    mean (sampleFlow w) f = (∑ i, f (w i)) / N := by
  classical
  unfold mean sampleFlow
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [ite_mul]

theorem periodic_sampleFlow {N : ℕ} (hN : N ≠ 0) (s t : E → V)
    (w : Fin N → E) (hw : ∀ i, t (w i) = s (w (finRotate N i))) :
    Flow s t (sampleFlow w) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro e; unfold sampleFlow
    exact div_nonneg (Finset.sum_nonneg (fun i _ => by split <;> norm_num)) (Nat.cast_nonneg _)
  · have hh := sampleFlow_mean w (fun _ => 1)
    simpa [mean, Nat.cast_ne_zero.mpr hN] using hh
  · intro v
    let z (z : E → V) := fun e => if z e = v then (1:ℝ) else 0
    have h (b : E → V) : outflow b (sampleFlow w) v = mean (sampleFlow w) (z b) := by
      simp [outflow,mean,z,mul_ite]
    rw [h, h, sampleFlow_mean, sampleFlow_mean]
    congr 1
    simp only [z, hw]
    symm
    exact Equiv.sum_comp (finRotate N) (fun i => if s (w i) = v then (1:ℝ) else 0)

namespace Binary
def cyclicWindow {k n : ℕ} (u : Fin (n+k+1) → Bool) (i : Fin (n+k+1)) :
    Fin (k+1) → Bool := fun j => u ⟨(i.val+j.val)%(n+k+1), Nat.mod_lt _ (by omega)⟩
theorem cyclicWindow_compatible {k n : ℕ} (u : Fin (n+k+1) → Bool) (i : Fin (n+k+1)) :
    dst (cyclicWindow u i) = src (cyclicWindow u (finRotate (n+k+1) i)) := by
  funext j
  apply congrArg u
  apply Fin.ext
  dsimp [src,dst,cyclicWindow]
  have hr : (finRotate (n+k+1) i).val = (i.val+1)%(n+k+1) := by
    rw [finRotate_succ_apply, Fin.add_def]
    have h₁ : (1 : Fin (n+k+1)).val = 1%(n+k+1) := by simp
    rw [h₁]
    exact (Nat.add_mod_mod _ _ _)
  rw [hr,Nat.mod_add_mod]
  congr 1
  omega

theorem cyclicWindow_open {k n : ℕ} (u : Fin (n+k+1) → Bool) (i : Fin (n+1)) :
    cyclicWindow u (Fin.cast ((by omega) : n+1+k=n+k+1) (Fin.castAdd k i)) =
      (wordToPath u).val i := by
  funext j
  apply congrArg u
  apply Fin.ext
  exact Nat.mod_eq_of_lt (by dsimp; omega)

theorem finite_open_null_bound {k n : ℕ} (u : Fin (n+k+1) → Bool)
    (f : (Fin (k+1) → Bool) → ℝ) (μ : ℝ)
    (hn : ∀ p, Flow (@src k) (@dst k) p → mean p f = μ) :
    |(∑ i : Fin (n+1), f ((wordToPath u).val i)) - (n+1 : ℕ)*μ| ≤
      (k:ℝ) * (|μ| + ‖f‖) := by
  let eq : n+1+k=n+k+1 := by omega
  let closed := cyclicWindow u
  have ha := hn _ (periodic_sampleFlow (by omega) (@src k) (@dst k) closed
    (cyclicWindow_compatible u))
  rw [sampleFlow_mean] at ha
  have hpos : (0:ℝ) < (n+k+1:ℕ) := by exact_mod_cast (show 0 < n+k+1 by omega)
  have hz := (div_eq_iff hpos.ne').mp ha
  have hsplit :
      (∑ i : Fin (n+k+1), f (closed i)) =
      (∑ i : Fin (n+1), f ((wordToPath u).val i)) +
        ∑ i : Fin k, f (closed (Fin.cast eq (Fin.natAdd (n+1) i))) := by
    rw [← Equiv.sum_comp (finCongr eq) (fun i => f (closed i)), Fin.sum_univ_add]
    congr 1
    apply Finset.sum_congr rfl
    exact fun i _ => congrArg f (cyclicWindow_open u i)
  rw [hsplit] at hz
  push_cast at hz ⊢
  have hid : (∑ i : Fin (n+1), f ((wordToPath u).val i)) - ((n:ℝ)+1)*μ =
      (k:ℝ)*μ - ∑ i : Fin k, f (closed (Fin.cast eq (Fin.natAdd (n+1) i))) := by linarith
  rw [hid]
  calc
    _ ≤ |(k:ℝ)*μ| + |∑ i : Fin k, f (closed (Fin.cast eq (Fin.natAdd (n+1) i)))| :=
      abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k), mul_add]
      apply add_le_add_left
      calc
        _ ≤ ∑ i : Fin k, |f (closed (Fin.cast eq (Fin.natAdd (n+1) i)))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin k, ‖f‖ := Finset.sum_le_sum (fun i _ => by
          simpa using norm_le_pi_norm f (closed (Fin.cast eq (Fin.natAdd (n+1) i))))
        _ = _ := by simp
end Binary
end GibbsFit
