import LLLLandauFourierODE
namespace LLLCharge
noncomputable section
open MeasureTheory Complex Set Filter
open scoped ENNReal

theorem landau_l1_l2 {L : ℝ} (u : LandauL2 L) :
    (∫ p, ‖u p‖ ∂landauSquareMeasure L) ≤
      ‖u‖ * Real.sqrt ((landauSquareMeasure L) univ).toReal := by
  have hp : (2:ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hu : MemLp (fun p => ‖u p‖) (ENNReal.ofReal 2) (landauSquareMeasure L) := by
    simpa using (Lp.memLp u).norm
  have h1 : MemLp (fun _ : ℝ × ℝ => (1:ℝ)) (ENNReal.ofReal 2) (landauSquareMeasure L) :=
    memLp_const 1
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg hp (Eventually.of_forall fun p => norm_nonneg (u p))
    (Eventually.of_forall fun _ : ℝ × ℝ => (by norm_num : (0:ℝ) ≤ 1)) hu h1
  simp only [mul_one,Real.rpow_two,integral_const,smul_eq_mul,mul_one] at H
  rw [← landau_Lp_square] at H
  simp only [one_pow,mul_one,← Real.sqrt_eq_rpow,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg u)] at H
  exact H

def landauIF (a : ℝ) (k : ℤ) (x : ℝ) :=
  Real.exp ((x-(k:ℝ)*a)^2/2)

def landauWeightedCoeff (L a : ℝ) (k : ℤ) (f : ℝ × ℝ → ℂ) (x : ℝ) :=
  (landauIF a k x:ℂ)*landauCoeff L a k f x

def landauResidual (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :=
  landauFirst p.1 (f p) (landauDx f p) (landauDy f p)

theorem landau_IF_derivative (a : ℝ) (k : ℤ) (x : ℝ) :
    HasDerivAt (fun t=> (landauIF a k t:ℂ))
      (((x-(k:ℝ)*a)*landauIF a k x:ℝ):ℂ) x := by
  have h := (((hasDerivAt_id x).sub_const ((k:ℝ)*a)).pow 2).div_const 2
  have E := h.exp.ofReal_comp
  convert E using 1
  simp [landauIF]
  ring

theorem landau_weighted_derivative {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    {L a : ℝ} (hL : 0≤L) (hdual : a*L=2*Real.pi) (ht : landauTwisted L f)
    (k : ℤ) (x : ℝ) :
    HasDerivAt (landauWeightedCoeff L a k f)
      ((landauIF a k x:ℂ)*landauCoeff L a k (landauResidual f) x) x := by
  have H := (landau_IF_derivative a k x).mul (landau_coeff_dx hf L a k x)
  have E := landau_coeff_residual hf hL hdual ht k x
  rw [(landau_coeff_dx hf L a k x).deriv] at E
  convert H using 1
  change _ = _
  unfold landauResidual at *
  rw [← E]
  push_cast
  ring

theorem landau_residual_cont {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 2 f) :
    Continuous (landauResidual f) := by
  unfold landauResidual landauFirst
  exact (landau_partial_x_contDiff hf).continuous.sub
    (continuous_const.mul (landau_magY_cont hf))

theorem landau_IF_pos (a : ℝ) (k : ℤ) (x : ℝ) : 0<landauIF a k x := Real.exp_pos _

theorem landau_IF_bound (a L : ℝ) (k : ℤ) :
    ∃ C : ℝ, 0≤C ∧ ∀ x∈Icc 0 L, landauIF a k x≤C := by
  have hc : Continuous (landauIF a k) := by unfold landauIF;fun_prop
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hc.continuousOn
  exact ⟨max 0 C,le_max_left _ _,fun x hx=>(hC (mem_image_of_mem _ hx)).trans (le_max_right _ _)⟩

theorem landau_coeff_norm_bound {f : ℝ × ℝ → ℂ} {L a : ℝ} (k : ℤ) (x : ℝ) :
    ‖landauCoeff L a k f x‖ ≤ ∫ y, ‖f (x,y)‖ ∂landauLineMeasure L := by
  unfold landauCoeff
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  congr 1
  funext y
  rw [norm_mul,landau_character_norm,one_mul]

#print axioms landau_l1_l2
#print axioms landau_weighted_derivative
#print axioms landau_coeff_norm_bound
end
end LLLCharge
