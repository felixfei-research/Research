import QMCDoubleWellWedge
import Mathlib.Analysis.Fourier.Inversion
open Set Filter MeasureTheory
open scoped Topology FourierTransform
namespace QMC
noncomputable section

section General
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NeBot (𝓝[≠] (0:E))] (μ : Measure E) [μ.IsOpenPosMeasure]

def coulombSpectralDensity (F : E → ℂ) (k : E) : ℝ := ‖F k‖^2/‖k‖^2

theorem actual_fourier_coulomb_pair_positive (F : E → ℂ) (hC : Continuous F)
    (hI : Integrable (coulombSpectralDensity F) μ) (hn : ∃ k, F k≠0) :
    0<(∫ k,coulombSpectralDensity F k ∂μ) := by
  have hpos : ∀ k, 0≤coulombSpectralDensity F k := fun _ => by unfold coulombSpectralDensity; positivity
  have hOpen : IsOpen {k | F k≠0} := isOpen_ne.preimage hC
  obtain ⟨k,hk⟩ := hn
  have hs : (({k | F k≠0} : Set E) \ {0}).Nonempty := by
    by_contra hEmpty
    have hSub : {k | F k≠0} ⊆ ({0}:Set E) := Set.diff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hEmpty)
    have hEq : {k | F k≠0} = ({0}:Set E) := by
      have hk0 := Set.mem_singleton_iff.mp (hSub (show k∈{k | F k≠0} from hk))
      subst k
      exact hSub.antisymm (singleton_subset_iff.mpr hk)
    have hh : IsOpen ({0}:Set E) := hEq ▸ hOpen
    exact not_isOpen_singleton 0 hh
  have ho : IsOpen (({k | F k≠0}:Set E) \ {0}) := hOpen.inter isClosed_singleton.isOpen_compl
  rw [integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall hpos) hI]
  refine (ho.measure_pos μ hs).trans_le (measure_mono ?_)
  rintro z ⟨h₁,h₂⟩
  exact ne_of_gt (div_pos (sq_pos_of_pos (norm_pos_iff.mpr h₁))
    (sq_pos_of_pos (norm_pos_iff.mpr h₂)))
end General

section Fourier
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NeBot (𝓝[≠] (0:E))]

def actualCoulombPair (f : E → ℝ) : ℝ :=
  (1/Real.pi)*(∫ k, coulombSpectralDensity (𝓕 (fun x => Complex.ofReal (f x))) k)

theorem actual_coulomb_pair_nonneg (f : E→ℝ) : 0≤actualCoulombPair f := by
  apply mul_nonneg (by positivity)
  exact integral_nonneg (fun _ => by unfold coulombSpectralDensity; positivity)

theorem actual_coulomb_pair_strict (f : E→ℝ) (h : Continuous f) (hf : Integrable f)
    (hk : Integrable (coulombSpectralDensity (𝓕 (fun x => Complex.ofReal (f x)))))
    (hn : ∃ x, f x≠0) :
    0<actualCoulombPair f := by
  let g := fun x => Complex.ofReal (f x)
  have hgc : Continuous g := Complex.continuous_ofReal.comp h
  have hgi : Integrable g := (Complex.ofRealCLM.integrable_comp hf)
  have hFn : ∃ k, 𝓕 g k≠0 := by
    by_contra hnone
    have he : 𝓕 g = fun _=>0 := funext (fun k => not_ne_iff.mp (fun he=>hnone ⟨k,he⟩))
    have hinv := hgc.fourier_inversion hgi (he.symm ▸ integrable_zero _ _ _)
    have hZ : 𝓕⁻ (fun _ : E => (0:ℂ)) = fun _=>0 := by
      funext k
      unfold Real.fourierIntegralInv VectorFourier.fourierIntegral
      simp
    rw [he,hZ] at hinv
    obtain ⟨x,hx⟩:=hn
    exact hx (Complex.ofReal_eq_zero.mp (congrFun hinv x).symm)
  have hFc : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hgi
  exact mul_pos (by positivity) (actual_fourier_coulomb_pair_positive volume (𝓕 g) hFc hk hFn)
end Fourier
end
end QMC
