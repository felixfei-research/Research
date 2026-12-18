import LLLResiduePhase
namespace LLLCharge
noncomputable section

def midpointCoefficient (r a : ℝ) (p : ℤ × ℤ) : ℂ :=
  gaussianWeylCharacteristic r ((p.1:ℝ)*a) ((p.2:ℝ)*a) * midpointAliasPhase a p.1 p.2

theorem midpointCoefficient_norm {r a : ℝ} (hr' : r<1) (p : ℤ × ℤ) :
    ‖midpointCoefficient r a p‖ =
      (1-r)⁻¹ * gridTerm (mehlerAlpha r*a^2) 1 0 p.1 *
        gridTerm (mehlerAlpha r*a^2) 1 0 p.2 := by
  unfold midpointCoefficient gaussianWeylCharacteristic gridTerm
  rw [norm_mul,midpointAliasPhase_norm,mul_one,norm_mul,norm_inv,Complex.norm_exp]
  have h : ‖(1:ℂ)-(r:ℂ)‖ = 1-r := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hr')]
  rw [h]
  rw [mul_assoc,← Real.exp_add]
  congr 2
  simp [Complex.mul_re,Complex.mul_im,Complex.add_re,pow_two]
  ring

set_option maxHeartbeats 1000000 in

theorem midpointCoefficient_summable {r a : ℝ} (hr : 0<r) (hr' : r<1) (ha : 0<a) :
    Summable (fun p => ‖midpointCoefficient r a p‖) := by
  have hp : 0 < mehlerAlpha r*a^2 := by
    unfold mehlerAlpha
    exact mul_pos (div_pos (by linarith) (by linarith)) (sq_pos_of_pos ha)
  have h0 : |(0:ℝ)| ≤ 1/2 := by norm_num
  obtain ⟨_,H⟩ := alias_uniform_sum hp
  have hg := (H 1 0 le_rfl h0).1
  simp_rw [midpointCoefficient_norm hr']
  refine (summable_prod_of_nonneg (fun p : ℤ × ℤ => ?_)).2 ⟨?_,?_⟩
  · exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hr').le)
      (Real.exp_pos _).le) (Real.exp_pos _).le
  · intro j
    change Summable (fun k => ((1-r)⁻¹ * gridTerm (mehlerAlpha r*a^2) 1 0 j) *
      gridTerm (mehlerAlpha r*a^2) 1 0 k)
    exact hg.mul_left _
  · simp_rw [tsum_mul_left]
    exact (hg.mul_left _).mul_right _

def physicalWeylMode {M : ℕ} (a : ℝ) (p : ℤ × ℤ) : Matrix (ZMod M) (ZMod M) ℂ :=
  midpointAliasPhase a p.1 p.2 • residueMagneticWeyl (p.1:ZMod M) (p.2:ZMod M)

def detectorEntry {M : ℕ} [NeZero M] (r L a : ℝ) : Matrix (ZMod M) (ZMod M) ℂ :=
  fun u v => ∑' n, ((r^n * periodize L a n ((centeredResidue u:ℝ)*a) *
    periodize L a n ((centeredResidue v:ℝ)*a) : ℝ):ℂ)

def shiftResidueEquiv {M : ℕ} [NeZero M] (u v : ZMod M) :
    integerDisplacement (M:ℤ) (centeredResidue v-centeredResidue u) ≃
      {k : ℤ // (k:ZMod M)=v-u} where
  toFun k := ⟨k.val, by
    have H := (physical_integer_shift_support u v k.val).mp k.property
    exact eq_sub_iff_add_eq.mpr ((add_comm ((k.val:ℤ):ZMod M) u).trans H.symm)⟩
  invFun k := ⟨k.val, (physical_integer_shift_support u v k.val).mpr (by rw [k.property]; abel)⟩
  left_inv _ := rfl
  right_inv _ := rfl

set_option maxHeartbeats 1000000 in
theorem actual_detector_shift_class {M : ℕ} [NeZero M] {r a L : ℝ}
    (hr : 0<r) (hr' : r<1) (ha : 0<a) (hL : 1≤L) (hgrid : (M:ℝ)*a=L)
    (harea : (M:ℝ)*a^2=2*Real.pi) (u v : ZMod M) :
    detectorEntry r L a u v =
    (1/(M:ℂ)) * ∑' k : {k : ℤ // (k:ZMod M)=v-u}, ∑' j : ℤ,
      midpointCoefficient r a (j,k.val) * residueClock ((j:ZMod M)*u) := by
  have hdual : a*L=2*Real.pi := by rw [← hgrid, ← harea]; ring
  have hm : (M:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hu := centeredWindow_inside ha hgrid (centeredResidue_mem u)
  have hv := centeredWindow_inside ha hgrid (centeredResidue_mem v)
  unfold detectorEntry
  rw [actual_detector_integer_weyl_entry hr hr' ha hL hdual hm (by exact_mod_cast hgrid)
      (centeredResidue u) (centeredResidue v) (by simpa [mul_comm] using hu)
      (by simpa [mul_comm] using hv), Int.cast_natCast]
  congr 1
  rw [← (shiftResidueEquiv u v).tsum_eq]
  apply tsum_congr
  intro k
  apply tsum_congr
  intro j
  rw [actual_grid_phase_factor harea]
  simp only [midpointCoefficient, mul_assoc]
  rfl

#print axioms actual_detector_shift_class
#print axioms midpointCoefficient_summable
end
end LLLCharge
