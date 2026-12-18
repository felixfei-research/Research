import LLLActualMatrixFold
import LLLWeylDetectorTrace
open scoped BigOperators
namespace LLLCharge
noncomputable section

theorem residueClock_fin (n : ℕ) (j u : ZMod (n+1)) :
    residueClock (j*u) = char (n:=n) u ^ (j : Fin (n+1)).val := by
  have ej : ((j.val:ℤ):ZMod (n+1))=j := by simp [ZMod.natCast_val]
  have eu : ((u.val:ℤ):ZMod (n+1))=u := by simp [ZMod.natCast_val]
  have H := (intClock_eq_residueClock (M:=n+1) ((j.val:ℤ)*u.val)).symm
  push_cast at H
  change residueClock ((((j.val:ℤ):ZMod (n+1))) * (((u.val:ℤ):ZMod (n+1)))) = _ at H
  rw [ej,eu] at H
  rw [H]
  unfold char root
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  push_cast
  change Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (↑j.val * ↑u.val) / (↑n + 1)) = _
  congr 1
  change _ = (j.val:ℂ) * ((u.val:ℂ) * (2*(Real.pi:ℂ)*Complex.I/(n+1)))

  ring_nf

theorem residueWeyl_fin (n : ℕ) (j k : ZMod (n+1)) :
    residueMagneticWeyl j k = magneticWeyl (n:=n) j k := by
  ext u v
  unfold residueMagneticWeyl magneticWeyl
  rw [residueClock_fin]
  rfl

theorem actual_detector_fin_trace {n : ℕ} {r a L : ℝ}
    (hr : 0<r) (hr' : r<1) (ha : 0<a) (hL : 1≤L)
    (hgrid : ((n+1:ℕ):ℝ)*a=L) (harea : ((n+1:ℕ):ℝ)*a^2=2*Real.pi) :
    Matrix.trace (detectorEntry r L a : Matrix (ZMod (n+1)) (ZMod (n+1)) ℂ) =
      foldedDetectorCoefficient (M:=n+1) r a 0 0 * (n+1:ℂ) := by
  classical
  rw [detector_actual_finite_matrix_fold hr hr' ha hL hgrid harea]
  have HT (j k : ZMod (n+1)) : Matrix.trace (residueMagneticWeyl j k) =
      if j=0 ∧ k=0 then (n+1:ℂ) else 0 := by
    rw [residueWeyl_fin]
    exact magneticWeyl_trace (n:=n) j k
  simp [Matrix.trace_sum,Matrix.trace_smul,HT,ite_and]

#print axioms residueWeyl_fin
#print axioms actual_detector_fin_trace
end
end LLLCharge
