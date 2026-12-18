import LLLResidueGrid
namespace LLLCharge
noncomputable section

def residueClock {M : ℕ} (z : ZMod M) : ℂ :=
  Complex.exp (2*(Real.pi:ℂ)*Complex.I*(z.val:ℂ)/(M:ℂ))

theorem intClock_eq_residueClock {M : ℕ} [NeZero M] (z : ℤ) :
    Complex.exp (2*(Real.pi:ℂ)*Complex.I*(z:ℂ)/(M:ℂ)) =
      residueClock (z:ZMod M) := by
  have hm : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  let q := z / (M:ℤ)
  have H : z = ((z:ZMod M).val:ℤ) + (M:ℤ)*q := by
    rw [ZMod.val_intCast]
    exact (Int.emod_add_mul_ediv z (M:ℤ)).symm
  have Hc : (z:ℂ) = ((z:ZMod M).val:ℂ)+(M:ℂ)*(q:ℂ) := by exact_mod_cast H
  unfold residueClock
  have e : 2*(Real.pi:ℂ)*Complex.I*(z:ℂ)/(M:ℂ) =
      2*(Real.pi:ℂ)*Complex.I*((z:ZMod M).val:ℂ)/(M:ℂ) +
        (q:ℂ)*(2*(Real.pi:ℂ))*Complex.I := by
    nth_rw 1 [Hc]
    field_simp
  rw [e,Complex.exp_add,mul_assoc (q:ℂ),Complex.exp_int_mul_two_pi_mul_I,mul_one]

def residueMagneticWeyl {M : ℕ} (j k : ZMod M) : Matrix (ZMod M) (ZMod M) ℂ :=
  fun u v => if v=u+k then residueClock (j*u) else 0

def midpointAliasPhase (a : ℝ) (j k : ℤ) : ℂ :=
  Complex.exp (Complex.I * (j:ℂ) * (a:ℂ)^2 * ((k:ℂ)/2))

theorem midpointAliasPhase_norm (a : ℝ) (j k : ℤ) : ‖midpointAliasPhase a j k‖ = 1 := by
  unfold midpointAliasPhase
  rw [Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.normSq, pow_two]

theorem actual_grid_phase_factor {M : ℕ} [NeZero M] {a : ℝ}
    (harea : (M:ℝ)*a^2=2*Real.pi) (j k : ℤ) (u : ZMod M) :
    Complex.exp (Complex.I * (j:ℂ) * (a:ℂ)^2 *
      (((centeredResidue u:ℤ):ℂ)+(k:ℂ)/2)) =
    midpointAliasPhase a j k * residueClock ((j:ZMod M)*u) := by
  have hm : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hc : (M:ℂ)*(a:ℂ)^2=2*(Real.pi:ℂ) := by exact_mod_cast harea
  have ha : (a:ℂ)^2=2*(Real.pi:ℂ)/(M:ℂ) := by
    apply (eq_div_iff hm).mpr
    simpa [mul_comm] using hc
  have E : Complex.I * (j:ℂ) * (a:ℂ)^2 *
      (((centeredResidue u:ℤ):ℂ)+(k:ℂ)/2) =
      Complex.I * (j:ℂ) * (a:ℂ)^2 * ((k:ℂ)/2) +
        2*(Real.pi:ℂ)*Complex.I*((j*centeredResidue u:ℤ):ℂ)/(M:ℂ) := by
    rw [ha]
    push_cast
    ring
  rw [E,Complex.exp_add,intClock_eq_residueClock]
  simp [midpointAliasPhase]

#print axioms actual_grid_phase_factor
#print axioms midpointAliasPhase_norm
end
end LLLCharge
