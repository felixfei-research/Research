import SemidiskActualNormalTrace
import Mathlib.Analysis.Complex.Harmonic.Analytic
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace
namespace SemidiskPhysical

theorem smooth_harmonic_complex {f:Point→ℝ} (hf:ContDiff ℝ ∞ f)
    (hLap:∀ p,planarLaplacian f p=0) :
    AnalyticOnNhd ℝ (f ∘ Complex.equivRealProdCLM) univ := by
  let e:ℂ→L[ℝ] Point:=Complex.equivRealProdCLM.toContinuousLinearMap
  let F:ℂ→ℝ:=f ∘ e
  have hF:ContDiff ℝ ∞ F:=hf.comp e.contDiff
  have H:(InnerProductSpace.laplacian F)=0 := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    funext z
    change iteratedFDeriv ℝ 2 F z ![1,1]+iteratedFDeriv ℝ 2 F z ![Complex.I,Complex.I]=0
    have hh:=e.iteratedFDeriv_comp_right hf z (i:=2) (by exact WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))
    change iteratedFDeriv ℝ 2 F z=_ at hh
    rw [hh]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,iteratedFDeriv_two_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    have h1:e 1=axis 0:=by rfl
    have hI:e Complex.I=axis 1:=by rfl
    rw [h1,hI]
    have H:=hLap (e z)
    unfold planarLaplacian at H
    rw [Fin.sum_univ_two] at H
    have he (i:Fin 2) :
        fderiv ℝ (fun w=>fderiv ℝ f w (axis i)) (e z) (axis i)=
          fderiv ℝ (fderiv ℝ f) (e z) (axis i) (axis i) := by
      rw [fderiv_clm_apply ((firstJet_smooth hf).differentiable (by simp) (e z)) (by fun_prop)]
      simp
    rw [he,he] at H
    exact H
  intro z hz
  have hH : InnerProductSpace.HarmonicAt F z := ⟨(hF.of_le (by exact WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))).contDiffAt,Filter.EventuallyEq.of_eq H⟩
  exact _root_.HarmonicAt.analyticAt hH

theorem smooth_harmonic_zero_halfplane {f:Point→ℝ} (hf:ContDiff ℝ ∞ f)
    (hLap:∀ p,planarLaplacian f p=0) (a:ℝ)
    (hz:∀ p:Point,p.2<a→f p=0) : f=0 := by
  have ha:=smooth_harmonic_complex hf hLap
  let z0:=Complex.equivRealProdCLM.symm (0,a-1)
  have he : (f ∘ Complex.equivRealProdCLM) =ᶠ[𝓝 z0] (fun _=>0) := by
    have H:∀ᶠ z : ℂ in 𝓝 z0,(Complex.equivRealProdCLM z).2<a :=
      (continuous_snd.comp Complex.equivRealProdCLM.continuous).continuousAt (Iio_mem_nhds (by simp [z0]))
    filter_upwards [H] with z h using hz _ h
  have hall:=ha.eq_of_eventuallyEq analyticOnNhd_const he
  funext p
  have h:=congrFun hall (Complex.equivRealProdCLM.symm p)
  simpa using h

#print axioms smooth_harmonic_complex
#print axioms smooth_harmonic_zero_halfplane
end SemidiskPhysical
