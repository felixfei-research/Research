import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

open Set Filter MeasureTheory
open scoped Topology
namespace MZResidue
set_option maxHeartbeats 800000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable def semigroupLaplace (U : ℝ → H →L[ℂ] H) (z : ℂ) (v : H) : H :=
  ∫ s in Ioi (0:ℝ), Complex.exp (-z*(s:ℂ)) • U s v

theorem laplace_integrable (U : ℝ → H →L[ℂ] H)
    (hcont : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hcontract : ∀ s≥0, ∀ v, ‖U s v‖≤‖v‖)
    (z : ℂ) (hz : 0<z.re) (v : H) :
    IntegrableOn (fun s : ℝ => Complex.exp (-z*(s:ℂ)) • U s v) (Ioi 0) := by
  have h := (integrableOn_exp_mul_Ioi (a := -z.re) (by linarith) 0).const_mul ‖v‖
  apply h.mono'
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn.smul
      ((hcont v).mono Ioi_subset_Ici_self))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [norm_smul,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact (mul_le_mul_of_nonneg_left (hcontract s hs.le v) (Real.exp_nonneg _)).trans_eq (mul_comm _ _)

theorem semigroupLaplace_tail (U : ℝ → H →L[ℂ] H)
    (hcont : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hcontract : ∀ s≥0, ∀ v, ‖U s v‖≤‖v‖)
    (semigroup : ∀ t≥0, ∀ s≥0, ∀ v, U t (U s v)=U (t+s) v)
    (z : ℂ) (hz : 0<z.re) (v : H) (t : ℝ) (ht : 0≤t) :
    Complex.exp (-z*(t:ℂ)) • U t (semigroupLaplace U z v) =
      semigroupLaplace U z v - ∫ s in (0:ℝ)..t, Complex.exp (-z*(s:ℂ)) • U s v := by
  let F := fun s : ℝ => Complex.exp (-z*(s:ℂ)) • U s v
  have hF : IntegrableOn F (Ioi 0) := laplace_integrable U hcont hcontract z hz v
  have hs : ∫ s in Ioi 0, F (s+t) = ∫ s in Ioi t, F s := by
    have hPres : MeasurePreserving (fun s : ℝ => s+t) volume volume :=
      measurePreserving_add_right volume t
    have hEmb : MeasurableEmbedding (fun s : ℝ => s+t) :=
      (Homeomorph.addRight t).isClosedEmbedding.measurableEmbedding
    have H := hPres.setIntegral_preimage_emb hEmb F (Ioi t)
    simpa [show ((fun s : ℝ => s+t) ⁻¹' Ioi t)=Ioi 0 by ext s; simp] using H
  have hUnion : (∫ s in Ioi 0, F s) =
      (∫ s in Ioc 0 t, F s) + ∫ s in Ioi t, F s := by
    rw [← Ioc_union_Ioi_eq_Ioi ht]
    exact setIntegral_union (disjoint_left.mpr (fun x hx hy => not_lt_of_ge hx.2 hy))
      measurableSet_Ioi (hF.mono_set Ioc_subset_Ioi_self) (hF.mono_set (Ioi_subset_Ioi ht))
  have hSplit : (∫ s in Ioi t, F s) =
      (∫ s in Ioi 0, F s) - ∫ s in (0:ℝ)..t, F s := by
    rw [intervalIntegral.integral_of_le ht,hUnion,add_sub_cancel_left]
  change Complex.exp (-z*(t:ℂ)) • U t (∫ s in Ioi 0, F s) = _
  rw [← (U t).integral_comp_comm hF, ← integral_smul]
  have heq : (∫ s in Ioi 0, Complex.exp (-z*(t:ℂ)) • U t (F s)) =
      ∫ s in Ioi 0, F (s+t) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs'
    have hs₀ : 0<s := hs'
    dsimp [F]
    rw [map_smul,semigroup t ht s hs₀.le,smul_smul,← Complex.exp_add]
    rw [show (-z * (t:ℂ) + -z * (s:ℂ)) = -z*((s+t:ℝ):ℂ) by push_cast; ring,
      add_comm t s]
  rw [heq,hs,hSplit]
  rfl

/-- The contractive semigroup Laplace transform obeys the stronger
numerical inequality needed for true inverse-response positivity. There is
no hypothesis that v belongs to the infinitesimal generator's domain. -/
theorem semigroupLaplace_positive_energy (U : ℝ → H →L[ℂ] H)
    (hcont : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hcontract : ∀ s≥0, ∀ v, ‖U s v‖≤‖v‖)
    (semigroup : ∀ t≥0, ∀ s≥0, ∀ v, U t (U s v)=U (t+s) v)
    (atZero : ∀ v, U 0 v=v)
    (z : ℂ) (hz : 0<z.re) (v : H) :
    z.re*‖semigroupLaplace U z v‖^2 ≤ (inner ℂ (semigroupLaplace U z v) v).re := by
  let u := semigroupLaplace U z v
  let F := fun s : ℝ => Complex.exp (-z*(s:ℂ)) • U s v
  let W := fun t => u-∫ s in (0:ℝ)..t,F s
  have hFc : ContinuousOn F (Ici 0) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn.smul (hcont v)
  have hF0 : F 0=v := by simp [F,atZero]
  have hW0 : W 0=u := by simp [W]
  have h := intervalIntegral.integral_hasDerivWithinAt_right
    (a := (0:ℝ)) (b := 0) (s := Ici (0:ℝ)) (t := Ioi 0)
    (by simp [intervalIntegrable_iff])
    (⟨Ioi 0,self_mem_nhdsWithin,(hFc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩)
    ((hFc 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self)
  have hW : HasDerivWithinAt W (-v) (Ici 0) 0 := by
    have hd := h.const_sub u
    simpa only [W,hF0] using hd
  have hnorm : HasDerivWithinAt (fun t => ‖W t‖^2) (-2*(inner ℂ u v).re) (Ici 0) 0 := by
    letI : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
    have hd := HasDerivWithinAt.norm_sq hW
    simp only [hW0,real_inner_eq_re_inner ℂ,inner_neg_right] at hd
    change HasDerivWithinAt (fun t => ‖W t‖^2) (2*(-inner ℂ u v).re) (Ici 0) 0 at hd
    simpa only [Complex.neg_re,mul_neg,neg_mul] using hd
  let T := fun t : ℝ => Real.exp (-2*z.re*t)*‖u‖^2
  have hT : HasDerivWithinAt T ((-2*z.re)*‖u‖^2) (Ici 0) 0 := by
    have ht : HasDerivAt (fun t : ℝ => (-2*z.re)*t) (-2*z.re) 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_mul (-2*z.re)
    simpa [T] using (ht.exp.mul_const (‖u‖^2)).hasDerivWithinAt
  let D := fun t : ℝ => T t-‖W t‖^2
  have hD0 : D 0=0 := by simp [D,T,hW0]
  have hDpos (t : ℝ) (ht : 0≤t) : 0≤D t := by
    change 0 ≤ T t-‖W t‖^2
    apply sub_nonneg.mpr
    have he : W t = Complex.exp (-z*(t:ℂ)) • U t u :=
      (semigroupLaplace_tail U hcont hcontract semigroup z hz v t ht).symm
    rw [he,norm_smul,Complex.norm_exp]
    simp only [T,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      mul_pow,←Real.exp_nat_mul]
    have hp := hcontract t ht u
    have hsq : ‖U t u‖^2 ≤ ‖u‖^2 := by nlinarith [norm_nonneg (U t u),norm_nonneg u]
    convert mul_le_mul_of_nonneg_left hsq (Real.exp_nonneg (2*(-z.re*t))) using 2 <;> ring
  have hD : HasDerivWithinAt D ((-2*z.re)*‖u‖^2 - (-2*(inner ℂ u v).re)) (Ici 0) 0 := hT.sub hnorm
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Ici_diff_left] at hD
  have hl : 0 ≤ (-2*z.re)*‖u‖^2 - (-2*(inner ℂ u v).re) := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hD
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0<t := ht
    simpa [slope,hD0] using mul_nonneg (inv_nonneg.mpr ht'.le) (hDpos t ht'.le)
  linarith

end MZResidue
