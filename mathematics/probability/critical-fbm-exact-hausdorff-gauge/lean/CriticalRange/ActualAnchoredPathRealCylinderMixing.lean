import CriticalRange.ActualAnchoredPathFourierMixing
import CriticalRange.ActualDensePathFourierL2
import Mathlib.Tactic.Ring

/-! Real and imaginary finite cylinder correlations for the actual
anchored compact path. Testing both signed characters gives exact
real-part and imaginary-part product limits. -/

open Bornology Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal ComplexConjugate Topology

namespace CriticalRange
noncomputable section

private def realOrImag (r : Bool) (z : ℂ) : ℝ :=
  if r then z.im else z.re

private def realCharPair (r s : Bool) (u v : ℂ) : ℝ :=
  match r,s with
  | false,false => (u.re+v.re)/2
  | false,true  => (u.im+v.im)/2
  | true,false  => (u.im-v.im)/2
  | true,true   => (v.re-u.re)/2

private theorem realCharPair_products (r s : Bool) (z w : ℂ) :
    realCharPair r s (z*w) (conj z*w) = realOrImag r z * realOrImag s w := by
  cases r <;> cases s <;>
    simp only [realCharPair,realOrImag,Bool.false_eq_true,if_false,if_true,
      Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im] <;> ring

private theorem integral_realCharPair_products {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (r s : Bool) (z w : Ω → ℂ)
    (hA : Integrable (fun ω => z ω*w ω) P)
    (hB : Integrable (fun ω => conj (z ω)*w ω) P) :
    (∫ ω, realOrImag r (z ω) * realOrImag s (w ω) ∂P) =
      realCharPair r s (∫ ω, z ω*w ω ∂P) (∫ ω, conj (z ω)*w ω ∂P) := by
  calc
    _ = ∫ ω, realCharPair r s (z ω*w ω) (conj (z ω)*w ω) ∂P := by
      exact integral_congr_ae (Eventually.of_forall fun ω => (realCharPair_products r s _ _).symm)
    _ = _ := by
      have hAr : Integrable (fun ω => (z ω*w ω).re) P := hA.re
      have hBr : Integrable (fun ω => (conj (z ω)*w ω).re) P := hB.re
      have hAi : Integrable (fun ω => (z ω*w ω).im) P := hA.im
      have hBi : Integrable (fun ω => (conj (z ω)*w ω).im) P := hB.im
      have eAr : (∫ ω, (z ω*w ω).re ∂P) = (∫ ω, z ω*w ω ∂P).re := integral_re hA
      have eBr : (∫ ω, (conj (z ω)*w ω).re ∂P) = (∫ ω, conj (z ω)*w ω ∂P).re :=
        integral_re hB
      have eAi : (∫ ω, (z ω*w ω).im ∂P) = (∫ ω, z ω*w ω ∂P).im := integral_im hA
      have eBi : (∫ ω, (conj (z ω)*w ω).im ∂P) = (∫ ω, conj (z ω)*w ω ∂P).im :=
        integral_im hB
      cases r <;> cases s <;> simp only [realCharPair,integral_div]
      · exact congrArg (fun u : ℝ => u/2) ((integral_add hAr hBr).trans (congrArg₂ (·+·) eAr eBr))
      · exact congrArg (fun u : ℝ => u/2) ((integral_add hAi hBi).trans (congrArg₂ (·+·) eAi eBi))
      · exact congrArg (fun u : ℝ => u/2) ((integral_sub hAi hBi).trans (congrArg₂ (·-·) eAi eBi))
      · exact congrArg (fun u : ℝ => u/2) ((integral_sub hBr hAr).trans (congrArg₂ (·-·) eBr eAr))

variable {Ω T V : Type} [MeasurableSpace Ω] [MetricSpace T]
variable [MeasurableSpace V] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [BorelSpace V]
variable [CompactSpace T] [SecondCountableTopology T] {d : ℕ}
variable [MeasurableSpace C(T,EuclideanSpace ℝ (Fin d))]
variable [BorelSpace C(T,EuclideanSpace ℝ (Fin d))]

private theorem dense_fourier_character_neg (D : Set T) (I : Finset D)
    (L : (I → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) (f : C(T,EuclideanSpace ℝ (Fin d))) :
    densePathFourierCharacter D I (-L) f = conj (densePathFourierCharacter D I L f) := by
  unfold densePathFourierCharacter
  rw [← Complex.exp_conj]
  simp only [ContinuousLinearMap.neg_apply,Complex.ofReal_neg,map_mul,Complex.conj_ofReal,
    Complex.conj_I,mul_neg,neg_mul]

/-- Actual decorrelation for all sine/cosine finite cylinders on two
compact anchored paths of the original fBM sample. -/
theorem literal_fbm_anchored_compact_path_real_cylinder_mixing
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × V → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun v => x (ω,v)))
    (H : ℝ) (hH : H<1) (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (t : T → V) (ht : Continuous t) (b : V) (D : Set T) (I J : Finset D)
    (L : (I → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ)
    (R : (J → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) (r s : Bool) :
    Tendsto (fun k : V => ∫ ω,
      densePathRealFourierPart D I L r (literalFBMAnchoredCompactPath x t b ω) *
      densePathRealFourierPart D J R s (literalFBMAnchoredCompactPath x t (b+k) ω) ∂P)
      (cobounded V) (𝓝
        ((∫ ω, densePathRealFourierPart D I L r (literalFBMAnchoredCompactPath x t b ω) ∂P) *
         (∫ ω, densePathRealFourierPart D J R s (literalFBMAnchoredCompactPath x t b ω) ∂P))) := by
  let Z : Ω → ℂ := fun ω => densePathFourierCharacter D I L (literalFBMAnchoredCompactPath x t b ω)
  let W (k : V) : Ω → ℂ := fun ω =>
    densePathFourierCharacter D J R (literalFBMAnchoredCompactPath x t (b+k) ω)
  let EZ : ℂ := ∫ ω, Z ω ∂P
  let EW : ℂ := ∫ ω, W 0 ω ∂P
  have hp (c : V) := literal_fbm_anchored_compact_path_aemeasurable P x hx hcx t ht c
  have hZ : AEMeasurable Z P := (densePathFourierCharacter_measurable D I L).comp_aemeasurable (hp b)
  have hW (k : V) : AEMeasurable (W k) P :=
    (densePathFourierCharacter_measurable D J R).comp_aemeasurable (hp (b+k))
  have hZb (ω : Ω) : ‖Z ω‖ = 1 := densePathFourierCharacter_norm D I L _
  have hWb (k : V) (ω : Ω) : ‖W k ω‖ = 1 := densePathFourierCharacter_norm D J R _
  have hZi : Integrable Z P := memLp_one_iff_integrable.1
    (MemLp.of_bound hZ.aestronglyMeasurable 1 (Eventually.of_forall fun ω => (hZb ω).le))
  have hWi (k : V) : Integrable (W k) P := memLp_one_iff_integrable.1
    (MemLp.of_bound (hW k).aestronglyMeasurable 1 (Eventually.of_forall fun ω => (hWb k ω).le))
  have hA (k : V) : Integrable (fun ω => Z ω*W k ω) P :=
    (hWi k).bdd_mul hZ.aestronglyMeasurable ⟨1,fun ω => (hZb ω).le⟩
  have hCZ : AEMeasurable (fun ω => conj (Z ω)) P := Complex.continuous_conj.measurable.comp_aemeasurable hZ
  have hB (k : V) : Integrable (fun ω => conj (Z ω)*W k ω) P :=
    (hWi k).bdd_mul hCZ.aestronglyMeasurable ⟨1,fun ω => by rw [Complex.norm_conj,hZb]⟩
  have hFirst : Tendsto (fun k : V => ∫ ω, Z ω * W k ω ∂P) (cobounded V) (𝓝 (EZ*EW)) := by
    simpa only [EZ,EW,Z,W,add_zero] using
      literal_fbm_anchored_compact_path_fourier_mixing P x hx hcx H hH law t ht b D I J L R
  have hSecond : Tendsto (fun k : V => ∫ ω, conj (Z ω) * W k ω ∂P)
      (cobounded V) (𝓝 (conj EZ*EW)) := by
    have hh := literal_fbm_anchored_compact_path_fourier_mixing P x hx hcx H hH law t ht b D I J (-L) R
    simpa only [dense_fourier_character_neg,integral_conj,Z,W,EW,EZ,add_zero] using hh
  have hCorr (k : V) : (∫ ω,
      densePathRealFourierPart D I L r (literalFBMAnchoredCompactPath x t b ω) *
      densePathRealFourierPart D J R s (literalFBMAnchoredCompactPath x t (b+k) ω) ∂P) =
    realCharPair r s (∫ ω, Z ω*W k ω ∂P) (∫ ω, conj (Z ω)*W k ω ∂P) :=
      integral_realCharPair_products P r s Z (W k) (hA k) (hB k)
  have hEZ : (∫ ω, densePathRealFourierPart D I L r (literalFBMAnchoredCompactPath x t b ω) ∂P)
      = realOrImag r EZ := by
    cases r
    · exact integral_re hZi
    · exact integral_im hZi
  have hEW : (∫ ω, densePathRealFourierPart D J R s (literalFBMAnchoredCompactPath x t b ω) ∂P)
      = realOrImag s EW := by
    cases s
    · simpa [densePathRealFourierPart,realOrImag,EW,W] using integral_re (hWi 0)
    · simpa [densePathRealFourierPart,realOrImag,EW,W] using integral_im (hWi 0)
  have hcont : Continuous (fun z : ℂ × ℂ => realCharPair r s z.1 z.2) := by
    cases r <;> cases s <;> dsimp only [realCharPair] <;> fun_prop
  rw [hEZ,hEW,← realCharPair_products]
  simp_rw [hCorr]
  exact (hcont.tendsto _).comp (hFirst.prodMk_nhds hSecond)

end
end CriticalRange
