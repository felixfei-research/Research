import GinibreEdgeCriticalTrialLimit
import GinibreEdgeCriticalVariational

open MeasureTheory Filter Set
open scoped Topology Real InnerProductSpace SchwartzMap
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 2000000

def EdgeCriticalDenseness (P : BulkEnd) : Prop :=
  ∀ f : BulkL2, P f = f → ∀ ε > (0:ℝ), ∃ (F : EdgeSmoothCutoff) (φ : 𝓢(ℝ, ℂ)) (g : BulkL2),
    ‖g-f‖ < ε ∧ Tendsto (fun n => edgeCriticalCut n F.funF φ) atTop (𝓝 g)

lemma edgeQuad_limit_of_strong (T : ℕ → BulkEnd) (f : BulkL2) (x : BulkL2)
    (h : Tendsto (fun n => T n f) atTop (𝓝 x)) :
    Tendsto (fun n => edgeQuad (T n) f) atTop (𝓝 (⟪f,x⟫_ℂ).re) :=
  Complex.continuous_re.tendsto _ |>.comp ((tendsto_const_nhds (x:=f)).inner h)

private lemma edgeCritical_re_smul_inner (r : ℝ) (y z : BulkL2) :
    RCLike.re ⟪y,r • z⟫_ℂ = r*RCLike.re ⟪y,z⟫_ℂ := by
  change RCLike.re ⟪y,(r:ℂ) • z⟫_ℂ = _
  rw [inner_smul_right]
  change ((r:ℂ) * ⟪y,z⟫_ℂ).re = r * (⟪y,z⟫_ℂ).re
  simp [Complex.mul_re]

lemma edgeQuad_real_smul (f : BulkL2) (a : ℝ) :
    (⟪f,a • f⟫_ℂ).re = a*‖f‖^2 := by
  change RCLike.re ⟪f,a • f⟫_ℂ = _
  rw [edgeCritical_re_smul_inner,inner_self_eq_norm_sq]

theorem edgeCritical_inverse_quad (P : BulkEnd) (hself : P.adjoint = P)
    (hP : ∀ f, Tendsto (fun n => edgeProjector n f) atTop (𝓝 (P f)))
    (hcut : EdgeCriticalDenseness P)
    (f : BulkL2) (hf : P f = f) :
    Tendsto (fun n => edgeQuad (Ring.inverse (edgeGram n (Real.sqrt 2))) f) atTop
      (𝓝 (2*Real.sqrt 2*‖f‖^2)) := by
  let a := Real.sqrt 2
  let Q (n : ℕ) := edgeQuad (Ring.inverse (edgeGram n a)) f
  have ha : 0 < a := Real.sqrt_pos.2 (by norm_num)
  change Tendsto Q atTop (𝓝 (2*a*‖f‖^2))
  rw [tendsto_order]
  constructor
  · intro l hl
    let δ := Real.sqrt ((2*a*‖f‖^2-l)*a)
    have hδ : 0 < δ := Real.sqrt_pos.2 (mul_pos (sub_pos.mpr hl) ha)
    have hdf : P ((2*a) • f) = (2*a) • f := by
      rw [LinearMapClass.map_smul_of_tower,hf]
    obtain ⟨F,φ,g,hg,ht⟩ := hcut ((2*a) • f) hdf δ hδ
    let x (n : ℕ) := edgeCriticalCut n F.funF φ
    have hQ := edgeCritical_trial_form_limit F φ g ht
    have hInner := (Complex.continuous_re.tendsto _).comp ((tendsto_const_nhds (x:=f)).inner ht)
    have hT := (hInner.const_mul (2:ℝ)).sub hQ
    have hδ2 : δ^2 = (2*a*‖f‖^2-l)*a := Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hl.le) ha.le)
    have hsq : ‖g-(2*a) • f‖^2 < δ^2 := pow_lt_pow_left₀ hg (norm_nonneg _) (by decide)
    have he : ‖g-(2*a) • f‖^2 = ‖g‖^2 - 4*a*(⟪f,g⟫_ℂ).re + (2*a)^2*‖f‖^2 := by
      rw [norm_sub_sq (𝕜 := ℂ),edgeCritical_re_smul_inner,norm_smul,
        Real.norm_eq_abs,abs_of_pos (by positivity),mul_pow]
      change ‖g‖^2 - 2*((2*a)*(⟪g,f⟫_ℂ).re) + _ = _
      have hr : (⟪g,f⟫_ℂ).re = (⟪f,g⟫_ℂ).re := by rw [← inner_conj_symm g f,Complex.conj_re]
      rw [hr]
      ring
    rw [he,hδ2] at hsq
    have hl' : l < 2*(⟪f,g⟫_ℂ).re-(2*a)⁻¹*‖g‖^2 := by
      have hpos : 0 < 2*a := by positivity
      have ht : ‖g‖^2 < (2*(⟪f,g⟫_ℂ).re-l)*(2*a) := by
        nlinarith [mul_pos (sub_pos.mpr hl) ha]
      have hdiv := (div_lt_iff₀ hpos).2 ht
      rw [inv_mul_eq_div]
      linarith
    filter_upwards [hT.eventually (Ioi_mem_nhds hl')] with n hn
    exact lt_of_lt_of_le hn (edgeGram_variational n a f (x n))
  · intro u hu
    let ε := (u-2*a*‖f‖^2)/(4*(‖f‖^2+1))
    have hε : 0 < ε := div_pos (sub_pos.mpr hu) (by positivity)
    let b := a+ε
    have hab : a < b := by unfold b; linarith
    have hS := edgeQuad_limit_of_strong _ f _ (edgeGramInverse_strong P hself hP b hab f)
    rw [edgeQuad_real_smul] at hS
    have hu' : 2*b*‖f‖^2 < u := by
      have hID : ε*(4*(‖f‖^2+1)) = u-2*a*‖f‖^2 :=
        (div_mul_cancel₀ _ (by positivity : (4*(‖f‖^2+1):ℝ) ≠ 0))
      unfold b
      nlinarith [mul_nonneg hε.le (sq_nonneg ‖f‖)]
    filter_upwards [hS.eventually (Iio_mem_nhds hu')] with n hn
    exact lt_of_le_of_lt (edgeInverse_mono_parameter n hab.le f) hn
end
end GinibreWall
