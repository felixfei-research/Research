import LLLLandauWeakGraph
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.AddCircle
set_option maxHeartbeats 1400000
namespace LLLCharge
noncomputable section
open MeasureTheory Set Complex
open scoped Topology

def landauCharacter (a : ℝ) (k : ℤ) (y : ℝ) : ℂ :=
  Complex.exp (I*((k:ℝ)*a:ℝ)*(y:ℂ))

def landauCoeff (L a : ℝ) (k : ℤ) (f : ℝ × ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y, landauCharacter a k y * f (x,y) ∂landauLineMeasure L

theorem landau_character_cont (a : ℝ) (k : ℤ) : Continuous (landauCharacter a k) := by
  unfold landauCharacter
  fun_prop

theorem landau_character_norm (a : ℝ) (k : ℤ) (y : ℝ) :
    ‖landauCharacter a k y‖=1 := by
  unfold landauCharacter
  rw [Complex.norm_exp]
  simp

theorem landau_character_deriv (a : ℝ) (k : ℤ) (y : ℝ) :
    HasDerivAt (landauCharacter a k) (I*((k:ℝ)*a:ℝ)*landauCharacter a k y) y := by
  have H := ((hasDerivAt_id y).ofReal_comp.const_mul (I*((k:ℝ)*a:ℝ))).cexp
  convert H using 1
  simp [landauCharacter]
  ring

theorem landau_character_endpoint {a L : ℝ} (hdual : a*L=2*Real.pi) (k : ℤ) :
    landauCharacter a k L=landauCharacter a k 0 := by
  unfold landauCharacter
  have E : I*((k:ℝ)*a:ℝ)*(L:ℂ) = (k:ℂ)*(2*(Real.pi:ℂ)*I) := by
    push_cast
    have h : (a:ℂ)*(L:ℂ)=2*(Real.pi:ℂ) := by exact_mod_cast hdual
    linear_combination ((k:ℂ)*I)*h
  rw [E,Complex.exp_int_mul_two_pi_mul_I]
  simp

theorem landau_coeff_dx {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (L a : ℝ) (k : ℤ) (x : ℝ) :
    HasDerivAt (landauCoeff L a k f) (landauCoeff L a k (landauDx f) x) x := by
  let F : ℝ → ℝ → ℂ := fun x y=>landauCharacter a k y*f (x,y)
  let D : ℝ → ℝ → ℂ := fun x y=>landauCharacter a k y*landauDx f (x,y)
  have hDcont := (landau_partial_x_contDiff hf).continuous
  have hDc : Continuous (fun p : ℝ × ℝ => ‖D p.1 p.2‖) :=
    (((landau_character_cont a k).comp continuous_snd).mul hDcont).norm
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (x-1) (x+1) ×ˢ Icc (0:ℝ) L)).bddAbove_image hDc.continuousOn
  have hmeas (t : ℝ) : Continuous (F t) :=
    (landau_character_cont a k).mul (hf.continuous.comp (continuous_const.prodMk continuous_id))
  have hdc (t : ℝ) : Continuous (D t) :=
    (landau_character_cont a k).mul (hDcont.comp (continuous_const.prodMk continuous_id))
  have hbound : ∀ᵐ y ∂landauLineMeasure L, ∀ t ∈ Metric.ball x 1, ‖D t y‖ ≤ C := by
    unfold landauLineMeasure
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy t ht
    have ht' : t∈Icc (x-1) (x+1) := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt] at ht
      constructor <;> linarith [ht.1,ht.2]
    have H : (t,y) ∈ Icc (x-1) (x+1) ×ˢ Icc (0:ℝ) L := ⟨ht',Ioc_subset_Icc_self hy⟩
    have HH : ‖D t y‖ ∈ (fun p : ℝ × ℝ => ‖D p.1 p.2‖) '' (Icc (x-1) (x+1) ×ˢ Icc (0:ℝ) L) := ⟨(t,y),H,rfl⟩
    exact hC HH
  have hdiff : ∀ᵐ y ∂landauLineMeasure L, ∀ t∈Metric.ball x 1, HasDerivAt (fun x=>F x y) (D t y) t := by
    filter_upwards with y t ht
    exact (landau_partial_x (hf.differentiable (by norm_num) (t,y))).const_mul _
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (by norm_num : (0:ℝ)<1)
    (Filter.Eventually.of_forall fun t=>(hmeas t).aestronglyMeasurable) ?_
    (hdc x).aestronglyMeasurable hbound (integrable_const C) hdiff).2
  unfold landauLineMeasure
  exact (hmeas x).integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem landau_coeff_twist {f : ℝ × ℝ → ℂ} {a L : ℝ} {M : ℕ}
    (ht : landauTwisted L f) (hgrid : (M:ℝ)*a=L) (k : ℤ) (x : ℝ) :
    landauCoeff L a k f (x+L)=landauCoeff L a (k-(M:ℤ)) f x := by
  unfold landauCoeff
  apply integral_congr_ae
  filter_upwards with y
  simp only [ht.1]
  rw [← mul_assoc]
  congr 1
  unfold landauCharacter landauPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  have h : (M:ℂ)*(a:ℂ)=L := by exact_mod_cast hgrid
  linear_combination (I*(y:ℂ))*h

#print axioms landau_coeff_dx
#print axioms landau_coeff_twist
end
end LLLCharge
