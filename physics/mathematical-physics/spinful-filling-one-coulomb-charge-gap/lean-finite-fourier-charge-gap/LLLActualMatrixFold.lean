import LLLFoldedDetector
open scoped BigOperators
namespace LLLCharge
noncomputable section

def intResidueFiber (M : ℕ) (b : ZMod M) := {j : ℤ // (j:ZMod M)=b}

def residueFiberEquiv (M : ℕ) : (Σ b : ZMod M, intResidueFiber M b) ≃ ℤ where
  toFun z := z.2.val
  invFun j := ⟨(j:ZMod M),⟨j,rfl⟩⟩
  left_inv z := by
    rcases z with ⟨b,⟨j,hj⟩⟩
    subst b
    rfl
  right_inv _ := rfl

def foldedDetectorCoefficient {M : ℕ} (r a : ℝ) (b c : ZMod M) : ℂ :=
  (1/(M:ℂ)) * ∑' k : intResidueFiber M c, ∑' j : intResidueFiber M b,
    midpointCoefficient r a (j.val,k.val)

theorem folded_rows_summable {M : ℕ} {r a : ℝ}
    (hr : 0<r) (hr' : r<1) (ha : 0<a) (b c : ZMod M) :
    Summable (fun k : intResidueFiber M c => ∑' j : intResidueFiber M b,
      midpointCoefficient r a (j.val,k.val)) := by
  let g : intResidueFiber M c × intResidueFiber M b → ℤ × ℤ := fun z => (z.2.val,z.1.val)
  have inj : Function.Injective g := by
    intro x y h
    exact Prod.ext (Subtype.ext (congrArg Prod.snd h)) (Subtype.ext (congrArg Prod.fst h))
  have H : Summable (fun z => ‖midpointCoefficient r a (g z)‖) :=
    (midpointCoefficient_summable hr hr' ha).comp_injective inj
  obtain ⟨H₁,H₂⟩ := (summable_prod_of_nonneg (fun z => norm_nonneg
    (midpointCoefficient r a (g z)))).mp H
  apply Summable.of_norm
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => norm_tsum_le_tsum_norm (H₁ k)) H₂

set_option maxHeartbeats 1000000 in
theorem detector_actual_finite_matrix_fold {M : ℕ} [NeZero M] {r a L : ℝ}
    (hr : 0<r) (hr' : r<1) (ha : 0<a) (hL : 1≤L)
    (hgrid : (M:ℝ)*a=L) (harea : (M:ℝ)*a^2=2*Real.pi) :
    (detectorEntry r L a : Matrix (ZMod M) (ZMod M) ℂ) =
      ∑ b : ZMod M, ∑ c : ZMod M, foldedDetectorCoefficient r a b c • residueMagneticWeyl b c := by
  classical
  ext u v
  rw [actual_detector_shift_class hr hr' ha hL hgrid harea]
  have HO (k : ℤ) : Summable (fun j : ℤ =>
      midpointCoefficient r a (j,k) * residueClock ((j:ZMod M)*u)) := by
    have H := (midpointCoefficient_summable hr hr' ha).prod_symm.prod_factor k
    apply Summable.of_norm
    convert H using 1
    funext j
    change ‖midpointCoefficient r a (j,k) * _‖ = ‖midpointCoefficient r a (j,k)‖
    rw [norm_mul, show ‖residueClock ((j:ZMod M)*u)‖ = 1 by
      generalize (j:ZMod M)*u = z
      unfold residueClock
      rw [Complex.norm_exp]
      let t : ℕ := z.val
      change Real.exp ((2*(Real.pi:ℂ)*Complex.I*(t:ℂ)/(M:ℂ)).re) = 1
      simp [Complex.div_re,Complex.mul_re,Complex.mul_im],mul_one]
  have EQ (k : intResidueFiber M (v-u)) :
      (∑' j : ℤ, midpointCoefficient r a (j,k.val) * residueClock ((j:ZMod M)*u)) =
      ∑ b : ZMod M, (∑' j : intResidueFiber M b,
        midpointCoefficient r a (j.val,k.val)) * residueClock (b*u) := by
    rw [← (residueFiberEquiv M).tsum_eq]
    have HH := (residueFiberEquiv M).summable_iff.mpr (HO k.val)
    have h := HH.tsum_sigma' (fun b => (HO k.val).subtype {z : ℤ | (z:ZMod M)=b})
    rw [show (∑' z : (Σ b : ZMod M, intResidueFiber M b),
        midpointCoefficient r a ((residueFiberEquiv M) z,k.val) *
          residueClock ((((residueFiberEquiv M) z:ℤ):ZMod M)*u)) =
        ∑' b : ZMod M, ∑' j : intResidueFiber M b,
          midpointCoefficient r a (j.val,k.val) * residueClock ((j.val:ZMod M)*u) from h]
    rw [tsum_fintype]
    apply Finset.sum_congr rfl
    intro b _
    rw [← tsum_mul_right]
    apply tsum_congr
    intro j
    change _ * residueClock ((j.val:ZMod M)*u) = _
    rw [j.property]
  change (1/(M:ℂ)) * (∑' k : intResidueFiber M (v-u), _) = _
  simp_rw [EQ]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  unfold residueMagneticWeyl
  have hpred (c : ZMod M) : v=u+c ↔ c=v-u := by rw [eq_sub_iff_add_eq, add_comm, eq_comm]
  simp only [hpred, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  unfold foldedDetectorCoefficient
  rw [tsum_finsetSum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [tsum_mul_right]
    ring
  · intro b _
    exact (folded_rows_summable hr hr' ha b (v-u)).mul_right _

#print axioms detector_actual_finite_matrix_fold
end
end LLLCharge
