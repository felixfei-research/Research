import GinibreBulkGramStrong
import Mathlib.Analysis.InnerProductSpace.Adjoint

open MeasureTheory Set Filter
open scoped Real ENNReal Topology ComplexConjugate InnerProductSpace

set_option maxHeartbeats 2000000

namespace GinibreWall
noncomputable section

theorem bulkFiniteShift_adjoint (N : ℝ) (hN : 0 < N) (y₀ e : ℝ) (he : 0 < e) :
    (bulkFiniteLower N hN y₀ e he).adjoint = bulkFiniteRaise N hN y₀ e he := by
  let L := bulkFiniteLower N hN y₀ e he
  let R := bulkFiniteRaise N hN y₀ e he
  let B := (bulkPhysicalBasis N hN y₀).repr
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_right ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪g,L f⟫_ℂ = ⟪R g,f⟫_ℂ
  rw [← B.inner_map_map g (L f),← B.inner_map_map (R g) f,lp.inner_eq_tsum,lp.inner_eq_tsum]
  have hs := (lp.summable_inner (𝕜 := ℂ) (B (R g)) (B f)).tsum_eq_zero_add
  rw [hs]
  have h0 : B (R g) 0 = 0 := bulkFiniteRaise_coeff_zero _ _ _ _ _ _
  rw [h0,inner_zero_left,zero_add]
  apply tsum_congr
  intro j
  have hL := bulkFiniteLower_coeff N hN y₀ e he f j
  have hR := bulkFiniteRaise_coeff_succ N hN y₀ e he g j
  change B (L f) j = _ at hL
  change B (R g) (j+1) = _ at hR
  rw [hL,hR]
  by_cases h : bulkOscEigen N (j+1) < e
  · simp only [if_pos h,RCLike.inner_apply, map_mul,Complex.conj_ofReal]
    ring
  · simp [h]

theorem bulkFiniteTranslation_adjoint (N : ℝ) (hN : 0 < N) (y₀ e : ℝ) (he : 0 < e) (u : ℝ) :
    (bulkFiniteTranslation N hN y₀ e he u).adjoint = bulkFiniteTranslationStar N hN y₀ e he u := by
  unfold bulkFiniteTranslation bulkFiniteTranslationStar
  change star (NormedSpace.exp ℂ _) = NormedSpace.exp ℂ _
  rw [NormedSpace.star_exp,star_smul]
  change NormedSpace.exp ℂ (star (-(u:ℂ)*Complex.I) • (bulkFiniteLower N hN y₀ e he).adjoint) =
    NormedSpace.exp ℂ _
  rw [bulkFiniteShift_adjoint]
  simp

theorem bulkFiniteTranslation_inverse (N : ℝ) (hN : 0 < N) (y₀ e : ℝ) (he : 0 < e) (u : ℝ) :
    bulkFiniteTranslation N hN y₀ e he (-u) * bulkFiniteTranslation N hN y₀ e he u = 1 := by
  unfold bulkFiniteTranslation
  have h : (-((-u : ℝ):ℂ)*Complex.I) • bulkFiniteLower N hN y₀ e he =
      -((-(u:ℂ)*Complex.I) • bulkFiniteLower N hN y₀ e he) := by
    simp [neg_smul]
  rw [h,← NormedSpace.exp_add_of_commute (Commute.refl _).neg_left,
    neg_add_cancel,NormedSpace.exp_zero]

theorem bulkFiniteTranslation_norm_lower (N : ℝ) (hN : 0 < N) (y₀ e : ℝ) (he : 0 < e)
    (u : ℝ) (v : BulkL2) :
    Real.exp (-|u| * Real.sqrt e) * ‖v‖ ≤ ‖bulkFiniteTranslation N hN y₀ e he u v‖ := by
  have hb := bulkFiniteTranslation_bound N hN y₀ e he (-u) (bulkFiniteTranslation N hN y₀ e he u v)
  have hI : bulkFiniteTranslation N hN y₀ e he (-u) (bulkFiniteTranslation N hN y₀ e he u v) = v := by
    rw [← ContinuousLinearMap.mul_apply,bulkFiniteTranslation_inverse,ContinuousLinearMap.one_apply]
  rw [hI,abs_neg] at hb
  rw [show -|u| * Real.sqrt e = -(|u| * Real.sqrt e) by ring,Real.exp_neg]
  have h := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (Real.exp_pos (|u| * Real.sqrt e)).le)
  rwa [← mul_assoc,inv_mul_cancel₀ (Real.exp_pos _).ne',one_mul] at h

def bulkPositiveBound (a e : ℝ) : ℝ := Real.exp (-(2*|a|+1+2*Real.sqrt e))

lemma bulkFiniteGram_qform (N : ℝ) (hN : 0 < N) (y₀ e : ℝ) (he : 0 < e)
    (a : ℝ) (v : BulkL2) :
    RCLike.re ⟪v,bulkFiniteGram N hN y₀ e he a v⟫_ℂ =
      ∫ u in Ioi 0, Real.exp (-2*a*u-u^2/N) * ‖bulkFiniteTranslation N hN y₀ e he u v‖^2 := by
  unfold bulkFiniteGram
  rw [ContinuousLinearMap.integral_apply (bulkFiniteGramTerm_integrable _ _ _ _ _ _) v]
  let L : BulkL2 →L[ℝ] ℝ := (RCLike.reCLM (K := ℂ)).comp ((innerSL ℂ v).restrictScalars ℝ)
  have hi : IntegrableOn (fun u => bulkFiniteGramTerm N hN y₀ e he a u v) (Ioi 0) :=
    (ContinuousLinearMap.apply ℂ BulkL2 v).integrable_comp (bulkFiniteGramTerm_integrable N hN y₀ e he a)
  change L (∫ u in Ioi 0, bulkFiniteGramTerm N hN y₀ e he a u v) = _
  rw [← L.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [] with u
  change RCLike.re ⟪v,bulkFiniteGramTerm N hN y₀ e he a u v⟫_ℂ = _
  unfold bulkFiniteGramTerm
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,← IsScalarTower.algebraMap_smul ℂ, inner_smul_right,
    ← bulkFiniteTranslation_adjoint,ContinuousLinearMap.adjoint_inner_right]
  change Complex.re ((Real.exp _ : ℂ) * ⟪_,_⟫_ℂ) = _
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  congr 1
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

theorem bulkFiniteGram_coercive (N : ℝ) (hN : 1 ≤ N) (y₀ e : ℝ) (he : 0 < e)
    (a : ℝ) (v : BulkL2) :
    bulkPositiveBound a e * ‖v‖^2 ≤ RCLike.re ⟪v,bulkFiniteGram N (by linarith) y₀ e he a v⟫_ℂ := by
  let hn : 0 < N := by linarith
  let f := fun u : ℝ => Real.exp (-2*a*u-u^2/N) * ‖bulkFiniteTranslation N hn y₀ e he u v‖^2
  have hi := (ContinuousLinearMap.apply ℂ BulkL2 v).integrable_comp
    (bulkFiniteGramTerm_integrable N hn y₀ e he a)
  have hf : IntegrableOn f (Ioi 0) := by
    have hh := (RCLike.reCLM (K := ℂ)).integrable_comp ((innerSL ℂ v).integrable_comp hi)
    refine hh.congr ?_
    filter_upwards [] with u
    change RCLike.re ⟪v,bulkFiniteGramTerm N hn y₀ e he a u v⟫_ℂ = _
    unfold bulkFiniteGramTerm f
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,← IsScalarTower.algebraMap_smul ℂ, inner_smul_right,
      ← bulkFiniteTranslation_adjoint,ContinuousLinearMap.adjoint_inner_right]
    change Complex.re ((Real.exp _ : ℂ) * ⟪_,_⟫_ℂ) = _
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    congr 1
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  have hm : ∀ u ∈ Ioc (0:ℝ) 1, bulkPositiveBound a e * ‖v‖^2 ≤ f u := by
    intro u hu
    have hl := bulkFiniteTranslation_norm_lower N hn y₀ e he u v
    have h2 := pow_le_pow_left₀ (by positivity) hl 2
    have hw : 0 ≤ u^2/N := by positivity
    have hw' : u^2/N ≤ 1 := (div_le_one hn).2 (by
      have h0 : (0:ℝ) ≤ u := hu.1.le
      nlinarith [mul_nonneg h0 (sub_nonneg.mpr hu.2)])
    have huabs : |u| = u := abs_of_nonneg hu.1.le
    have ha : a*u ≤ |a| := by
      exact (mul_le_mul_of_nonneg_right (le_abs_self a) hu.1.le).trans
        (by simpa using mul_le_mul_of_nonneg_left hu.2 (abs_nonneg a))
    have he' : u*Real.sqrt e ≤ Real.sqrt e := by
      simpa using mul_le_mul_of_nonneg_right hu.2 (Real.sqrt_nonneg _)
    calc
      _ ≤ Real.exp ((-2*a*u-u^2/N)+(-|u| * Real.sqrt e)+(-|u| * Real.sqrt e)) * ‖v‖^2 := by
        unfold bulkPositiveBound
        gcongr
        rw [huabs]
        linarith
      _ = Real.exp (-2*a*u-u^2/N) * (Real.exp (-|u| * Real.sqrt e)*‖v‖)^2 := by
        simp [Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  rw [bulkFiniteGram_qform]
  change _ ≤ ∫ u in Ioi 0, f u
  calc
    _ = ∫ _ : ℝ in Ioc (0:ℝ) 1, (bulkPositiveBound a e * ‖v‖^2) := by
      simp [Real.volume_Ioc]
    _ ≤ ∫ u in Ioc 0 1, f u :=
      setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioc])) (hf.mono_set Ioc_subset_Ioi_self)
        measurableSet_Ioc hm
    _ ≤ _ := setIntegral_mono_set hf (Eventually.of_forall (fun _ => by unfold f; positivity))
      (Eventually.of_forall (fun _ hu => Ioc_subset_Ioi_self hu))

#print axioms bulkFiniteGram_coercive

end
end GinibreWall
