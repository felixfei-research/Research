import LLLDetectorParseval
open scoped BigOperators
namespace LLLCharge
noncomputable section

def spinOrb (n : ℕ) := Fin (n+1) × Fin 2

instance (n : ℕ) : Fintype (spinOrb n) := inferInstanceAs (Fintype (Fin (n+1) × Fin 2))
instance (n : ℕ) : DecidableEq (spinOrb n) := inferInstanceAs (DecidableEq (Fin (n+1) × Fin 2))

def spinMatrix {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    Matrix (spinOrb n) (spinOrb n) ℂ :=
  fun i j => if i.2=j.2 then A i.1 j.1 else 0

theorem spinMatrix_one (n : ℕ) :
    spinMatrix (n:=n) 1 = 1 := by
  ext i j
  have E : i=j ↔ i.1=j.1 ∧ i.2=j.2 :=
    ⟨fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩,fun h => Prod.ext h.1 h.2⟩
  by_cases hs : i.2=j.2 <;> by_cases ho : i.1=j.1 <;>
    simp [spinMatrix,Matrix.one_apply,hs,ho,E]

def detectorShiftTerm {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (ψ : (I → spinOrb n) → ℂ)
    (g : Fin (n+1) × Fin (n+1)) (x : I → spinOrb n) : ℂ :=
    dGamma (spinMatrix (shifted A g.1 g.2)) ψ x - A.trace * ψ x

def spinDensityMode {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (b : Fin (n+1) × Fin (n+1)) (ψ : (I → spinOrb n) → ℂ) (x : I → spinOrb n) :=
    dGamma (spinMatrix (magneticWeyl b.1 b.2)) ψ x

theorem detectorShiftTerm_fourier {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (c : Fin (n+1) × Fin (n+1) → ℂ)
    (hA : A = ∑ b, c b • magneticWeyl b.1 b.2)
    (ψ : (I → spinOrb n) → ℂ)
    (g : Fin (n+1) × Fin (n+1)) (x : I → spinOrb n) :
    detectorShiftTerm A ψ g x =
      ∑ b : Fin (n+1) × Fin (n+1), modePhase b.1 b.2 g.1 g.2 *
        (c b * spinDensityMode b ψ x - if b=0 then A.trace*ψ x else 0) := by
  classical
  have H (i j : spinOrb n) :
      spinMatrix (shifted A g.1 g.2) i j =
      ∑ b, (modePhase b.1 b.2 g.1 g.2 * c b) * spinMatrix (magneticWeyl b.1 b.2) i j := by
    rw [hA]
    unfold spinMatrix
    split
    · rename_i hs
      simp only [hs, if_true, shifted, Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      have E := shifted_magnetic_mode b.1 b.2 g.1 g.2 i.1 j.1
      unfold shifted at E
      rw [← mul_assoc, mul_comm _ (c b), mul_assoc, E]
      ring
    · rename_i hs
      simp [hs]
  have HM : (dGamma (spinMatrix (shifted A g.1 g.2)) ψ x) =
      ∑ b, (modePhase b.1 b.2 g.1 g.2 * c b) * spinDensityMode b ψ x := by
    simp only [spinDensityMode,dGamma,H,Finset.sum_mul,Finset.mul_sum]
    conv_lhs =>
      enter [2, i]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro o _
    ring
  unfold detectorShiftTerm
  rw [HM]
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  simp [mul_ite,modePhase,char_zero,mul_assoc]

theorem actual_spin_detector_parseval {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {r a L : ℝ} (hr : 0<r) (hr' : r<1) (ha : 0<a) (hL : 1≤L)
    (hgrid : ((n+1:ℕ):ℝ)*a=L) (harea : ((n+1:ℕ):ℝ)*a^2=2*Real.pi)
    (ψ : (I → spinOrb n) → ℂ) (x : I → spinOrb n) :
    let A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := detectorEntry (M:=n+1) r L a
    let c := fun b : Fin (n+1) × Fin (n+1) => foldedDetectorCoefficient (M:=n+1) r a b.1 b.2
    (∑ g, ‖detectorShiftTerm A ψ g x‖^2) = ((n:ℝ)+1)^2 *
       ∑ b, ‖c b * spinDensityMode b ψ x - if b=0 then A.trace*ψ x else 0‖^2 := by
  intro A c
  have HF := detector_actual_finite_matrix_fold (M:=n+1) hr hr' ha hL hgrid harea
  simp_rw [residueWeyl_fin] at HF
  have E := Fintype.sum_prod_type (fun b : ZMod (n+1) × ZMod (n+1) => c b • magneticWeyl (n:=n) b.1 b.2)
  have Hf : A = ∑ b, c b • magneticWeyl b.1 b.2 := HF.trans E.symm
  simp_rw [detectorShiftTerm_fourier A c Hf ψ _ x]
  exact weyl_mode_parseval_point _

#print axioms actual_spin_detector_parseval
#print axioms detectorShiftTerm_fourier
end
end LLLCharge
