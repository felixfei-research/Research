import WassersteinShearSquare
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Constructions.Polish.Basic

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 1100000

def gaussInverse : ℝ → ℝ := Function.extend gaussianCDF id (fun _ => 0)

theorem gaussInverse_left (x : ℝ) : gaussInverse (gaussianCDF x) = x :=
  gaussianCDF_strictMono.injective.extend_apply _ _ _

theorem gaussInverse_right {y : ℝ} (hy : y ∈ Ioo 0 1) : gaussianCDF (gaussInverse y) = y := by
  rw [←GaussianCDF_range] at hy
  obtain ⟨x,rfl⟩ := hy
  rw [gaussInverse_left]

theorem gaussInverse_meas : Measurable gaussInverse := by
  have E : MeasurableEmbedding gaussianCDF := gaussianCDF_meas.measurableEmbedding
    gaussianCDF_strictMono.injective
  exact E.measurable_extend measurable_id measurable_const

theorem gaussInverse_continuousAt {y : ℝ} (hy : y ∈ Ioo 0 1) :
    ContinuousAt gaussInverse y := by
  let x := gaussInverse y
  have hx : gaussianCDF x = y := gaussInverse_right hy
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  have h₁ : gaussianCDF (x-ε) < y := hx ▸ gaussianCDF_strictMono (by linarith)
  have h₂ : y < gaussianCDF (x+ε) := hx ▸ gaussianCDF_strictMono (by linarith)
  filter_upwards [Ioo_mem_nhds h₁ h₂,Ioo_mem_nhds hy.1 hy.2] with z hz hz'
  have hz₁ : x-ε < gaussInverse z := gaussianCDF_strictMono.lt_iff_lt.mp (by
    rw [gaussInverse_right hz']; exact hz.1)
  have hz₂ : gaussInverse z < x+ε := gaussianCDF_strictMono.lt_iff_lt.mp (by
    rw [gaussInverse_right hz']; exact hz.2)
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith,by linarith⟩

theorem gaussInverse_deriv {y : ℝ} (hy : y ∈ Ioo 0 1) :
    HasDerivAt gaussInverse (gaussianPDFReal 0 1 (gaussInverse y))⁻¹ y := by
  apply HasDerivAt.of_local_left_inverse (gaussInverse_continuousAt hy) (gauss_cdf_deriv 1 (by norm_num) _)
    (gaussianPDFReal_pos _ _ _ (by norm_num)).ne'
  filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
  exact gaussInverse_right hz

def unCoordinate (z : ℝ×ℝ) : ℝ×ℝ := (gaussInverse z.1,gaussInverse z.2)

theorem unCoordinate_meas : Measurable unCoordinate :=
  (gaussInverse_meas.comp measurable_fst).prodMk (gaussInverse_meas.comp measurable_snd)

theorem coordinatePair_meas : Measurable gaussianCoordinatePair :=
  (gaussianCDF_meas.comp measurable_fst).prodMk (gaussianCDF_meas.comp measurable_snd)

theorem unCoordinate_left (z : ℝ×ℝ) : unCoordinate (gaussianCoordinatePair z)=z := by
  ext <;> simp [unCoordinate,gaussianCoordinatePair,gaussInverse_left]

theorem unCoordinate_pushforward : uniform2.map unCoordinate = gaussian2 := by
  rw [← GaussianPair_pushforward,Measure.map_map unCoordinate_meas coordinatePair_meas]
  rw [show unCoordinate ∘ gaussianCoordinatePair = id from funext unCoordinate_left,Measure.map_id]

def physicalPerturbation (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g) (s : ℝ)
    (z : ℝ×ℝ) : ℝ×ℝ :=
  unCoordinate (commutator f g hf hg s (gaussianCoordinatePair z))

theorem physicalPerturbation_preserves_gaussian (f g : ℝ → ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (s δ M : ℝ) (hδ : 0<δ) (hM : |s| * M ≤ δ/2)
    (hfM : ∀ x, |f x| ≤ M) (hgM : ∀ x, |g x| ≤ M)
    (hfs : ∀ x ∉ Ioo δ (1-δ), f x=0) (hgs : ∀ x ∉ Ioo δ (1-δ), g x=0) :
    MeasurePreserving (physicalPerturbation f g hf hg s) gaussian2 gaussian2 := by
  exact (show MeasurePreserving unCoordinate uniform2 gaussian2 from
    ⟨unCoordinate_meas,unCoordinate_pushforward⟩).comp
      ((commutator_preserves_square f g hf hg s δ M hδ hM hfM hgM hfs hgs).comp
        (show MeasurePreserving gaussianCoordinatePair gaussian2 uniform2 from ⟨coordinatePair_meas,GaussianPair_pushforward⟩))

end HermiteGap
