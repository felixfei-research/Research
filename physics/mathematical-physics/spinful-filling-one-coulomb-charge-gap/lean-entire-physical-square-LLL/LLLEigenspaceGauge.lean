import LLLThetaUnfold
import LLLDistinctPair

namespace LLLCharge
noncomputable section

open Complex MeasureTheory

/-- Périce Eq. (39), at unit magnetic length; written with its normalized
vacuum oscillator rather than expanding the Gaussian prefactor. -/
def periceTerm (a L : ℝ) (l n : ℤ) (X Y : ℝ) : ℂ :=
  (oscillator 0 (Y + (n:ℝ)*L + (l:ℝ)*a):ℂ) *
    Complex.exp (Complex.I * (((l:ℝ)*a+(n:ℝ)*L):ℂ) * (X:ℂ))

def periceBasis (a L : ℝ) (l : ℤ) (X Y : ℝ) : ℂ :=
  (Real.sqrt L:ℂ)⁻¹ * ∑' n : ℤ, periceTerm a L l n X Y

theorem oscillator_zero_even (x : ℝ) :
    oscillator 0 (-x) = oscillator 0 x := by
  simp [oscillator, GinibreWall.pN, GinibreWall.herm, pow_two]

theorem perice_term_after_rotation_conjugation (a L : ℝ) (l n : ℤ) (x y : ℝ) :
    star (periceTerm a L l n y (-x)) = thetaSummand a L l n x y := by
  unfold periceTerm thetaSummand
  have h : -x + (n:ℝ)*L + (l:ℝ)*a = -(x - ((l:ℝ)*a+(n:ℝ)*L)) := by ring
  rw [h, oscillator_zero_even]
  change (starRingEnd ℂ) (_ * Complex.exp _) = _
  rw [map_mul, ← Complex.exp_conj]
  simp

theorem perice_basis_after_rotation_conjugation (a L : ℝ) (l : ℤ) (x y : ℝ)
    :
    star (periceBasis a L l y (-x)) = torusTheta a L l x y := by
  unfold periceBasis torusTheta
  change (starRingEnd ℂ) (_ * ∑' n : ℤ, periceTerm a L l n y (-x)) = _
  rw [map_mul, RCLike.conj_tsum]
  simp only [map_inv₀, Complex.conj_ofReal]
  congr 1
  exact tsum_congr (fun n => perice_term_after_rotation_conjugation a L l n x y)

theorem torusTheta_add_flux {M : ℕ} {a L : ℝ} (hgrid : (M:ℝ)*a=L)
    (l j : ℤ) (x y : ℝ) :
    torusTheta a L (l+j*(M:ℤ)) x y = torusTheta a L l x y := by
  unfold torusTheta
  congr 1
  rw [← (Equiv.addRight j).tsum_eq (fun n : ℤ => thetaSummand a L l n x y)]
  apply tsum_congr
  intro n
  change thetaSummand a L (l+j*(M:ℤ)) n x y = thetaSummand a L l (n+j) x y
  unfold thetaSummand
  have h : (((l+j*(M:ℤ):ℤ):ℝ)*a+(n:ℝ)*L) =
      (l:ℝ)*a+(((n+j:ℤ):ℝ)*L) := by
    push_cast
    rw [← hgrid]
    ring
  rw [h]
  have hc :
      ((l+j*(M:ℤ):ℤ):ℝ) • (a:ℂ) + (n:ℝ) • (L:ℂ) =
        (l:ℝ) • (a:ℂ) + ((n+j:ℤ):ℝ) • (L:ℂ) := by
    simpa only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul] using congrArg Complex.ofReal h
  simp only [Complex.real_smul] at hc
  rw [hc]

theorem centered_theta_is_perice_full_basis {M : ℕ} [NeZero M] {a L : ℝ}
    (hgrid : (M:ℝ)*a=L) (u : ZMod M) (x y : ℝ) :
    torusTheta a L (centeredResidue u) x y =
      star (periceBasis a L u.val y (-x)) := by
  rw [perice_basis_after_rotation_conjugation]
  unfold centeredResidue
  split
  · rfl
  · simpa using torusTheta_add_flux hgrid (u.val:ℤ) (-1) x y

end
end LLLCharge
