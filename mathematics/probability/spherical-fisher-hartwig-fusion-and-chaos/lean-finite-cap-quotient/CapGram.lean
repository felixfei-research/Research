import WeightedGram
import CapWeight
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Set Matrix
open scoped BigOperators ComplexConjugate
noncomputable section
namespace SphericalFH

/- Angular identities adapted from the same-author GinibreWall.lean, exact public
blob 6c7f7e20e64fb2d11261791c8a78f1263cb34555. -/
lemma exp_compare_edge (j k : ℕ) :
    Complex.exp (((j:ℂ)-k)*Complex.I*Real.pi) =
    Complex.exp (((j:ℂ)-k)*Complex.I*(-(Real.pi:ℂ))) := by
  have hπ : Complex.exp ((Real.pi:ℂ)*Complex.I) = -1 := by
    rw [Complex.exp_mul_I]; simp
  have hπ' : Complex.exp (-(Real.pi:ℂ)*Complex.I) = -1 := by
    rw [neg_mul, Complex.exp_neg, hπ]; norm_num
  calc
    _ = Complex.exp ((j:ℂ) * ((Real.pi:ℂ)*Complex.I)) *
        Complex.exp ((k:ℂ) * (-(Real.pi:ℂ)*Complex.I)) := by rw [← Complex.exp_add]; ring_nf
    _ = (-1 : ℂ)^j * (-1)^k := by rw [Complex.exp_nat_mul, Complex.exp_nat_mul, hπ,hπ']
    _ = Complex.exp ((j:ℂ) * (-(Real.pi:ℂ)*Complex.I)) *
        Complex.exp ((k:ℂ) * ((Real.pi:ℂ)*Complex.I)) := by rw [Complex.exp_nat_mul, Complex.exp_nat_mul, hπ,hπ']
    _ = _ := by rw [← Complex.exp_add]; ring_nf

lemma angular_orthogonal {j k : ℕ} (h : j ≠ k) :
    ∫ t in Ioo (-Real.pi) Real.pi, Complex.exp (((j:ℂ)-k)*Complex.I*t) = 0 := by
  have hc : (((j:ℂ)-k)*Complex.I) ≠ 0 := mul_ne_zero
    (sub_ne_zero.mpr (by exact_mod_cast h)) Complex.I_ne_zero
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_exp_mul_complex hc, Complex.ofReal_neg, exp_compare_edge]
  simp


def radialCap (N : ℕ) (a r : ℝ) :=
  (1+r^2/N)^(-(N:ℝ)-1+a) * max (r^2) (1+r^2/N)^(-a)

theorem capWeight_radial (N : ℕ) (a : ℝ) (z : ℂ) :
    capWeight N a z = radialCap N a ‖z‖ := by rfl

theorem capWeight_pos (N : ℕ) (a : ℝ) (z : ℂ) : 0 < capWeight N a z := by
  have hb : 0 < base N z := by unfold base radiusSq; positivity
  have hc : 0 < cap N z := hb.trans_le (le_max_right _ _)
  exact mul_pos (Real.rpow_pos_of_pos hb _) (Real.rpow_pos_of_pos hc _)

def capNorm (N : ℕ) (a : ℝ) (i : ℕ) : ℝ :=
  ∫ z : ℂ, ‖z‖ ^ (2*i) * capWeight N a z

theorem capMixed_offdiag (N : ℕ) (a : ℝ) {j k : ℕ} (hjk : j ≠ k) :
    (∫ z : ℂ, z^j * conj z^k * (↑(capWeight N a z):ℂ)) = 0 := by
  let F := fun z : ℂ => z^j * conj z^k * (↑(capWeight N a z):ℂ)
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  calc
    _ = ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        (((p.1^(j+k+1) * radialCap N a p.1 : ℝ) : ℂ)) *
          Complex.exp (((j:ℂ)-k)*Complex.I*p.2) := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      have hr : 0 < p.1 := hp.1
      have hpolar : Complex.polarCoord.symm p =
          (p.1:ℂ) * Complex.exp ((p.2:ℂ)*Complex.I) := by
        rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
        simp
      have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by simp [abs_of_pos hr]
      have hstar : conj (Complex.polarCoord.symm p) =
        (p.1:ℂ)*Complex.exp (-((p.2:ℂ)*Complex.I)) := by
        rw [hpolar, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
        congr 1
        simp
      change p.1 • F (Complex.polarCoord.symm p) =
        (↑(p.1^(j+k+1) * radialCap N a p.1):ℂ) * Complex.exp (((j:ℂ)-k)*Complex.I*p.2)
      unfold F
      rw [capWeight_radial,hnorm,hstar,hpolar,mul_pow,mul_pow,← Complex.exp_nat_mul,
        ← Complex.exp_nat_mul,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow,pow_add,pow_succ]
      have e : Complex.exp (((j:ℂ)-k)*Complex.I*p.2) =
          Complex.exp ((j:ℂ)*((p.2:ℂ)*Complex.I)) * Complex.exp ((k:ℂ)*(-((p.2:ℂ)*Complex.I))) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [e]
      ring
    _ = 0 := by
      rw [MeasureTheory.Measure.volume_eq_prod,
        setIntegral_prod_mul
          (fun r : ℝ => ((r^(j+k+1) * radialCap N a r:ℝ):ℂ))
          (fun t : ℝ => Complex.exp (((j:ℂ)-k)*Complex.I*t)),
        angular_orthogonal hjk, mul_zero]

theorem capGram_diagonal (N : ℕ) (a : ℝ) :
    originalGram (n := N) (capWeight N a) =
      Matrix.diagonal (fun i : Fin N => Complex.ofReal (capNorm N a i)) := by
  ext i j
  by_cases h : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    unfold originalGram capNorm
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with z
    rw [← mul_pow,Complex.mul_conj,← Complex.sq_norm, ← Complex.ofReal_pow, ← pow_mul, Complex.ofReal_mul]
  · rw [Matrix.diagonal_apply_ne _ h]
    exact capMixed_offdiag N a (fun hh=>h (Fin.ext hh))
#print axioms capGram_diagonal
end SphericalFH
end
