import IwaniecActualProjectedCapVariation
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-! Actual L² composition by a measure-preserving measurable equivalence.
The genuine pointwise representatives and inverse establish the cap
invariance and Hilbert isometry, rather than postulating shifts as
abstract norm-preserving operations. The intended torus translations are
instances of this result; weak test covariance remains explicit. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace IwaniecMartin
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
set_option synthInstance.maxHeartbeats 100000
variable {Q E : Type*} [MeasurableSpace Q]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (μ : Measure Q)

def actualPull (e : Q≃ᵐ Q) (he : MeasurePreserving e μ μ) : H2 μ E→ₗᵢ[ℝ]H2 μ E :=
  Lp.compMeasurePreservingₗᵢ ℝ e he

theorem actualPull_rep (e : Q≃ᵐ Q) (he : MeasurePreserving e μ μ) (z : H2 μ E) :
    (actualPull μ e he z : Q→E)=ᵐ[μ] fun x=>z (e x) :=
  Lp.coeFn_compMeasurePreserving z he

theorem actualPull_inverse (e : Q≃ᵐ Q) (he : MeasurePreserving e μ μ) (z : H2 μ E) :
    actualPull μ e.symm he.symm (actualPull μ e he z)=z := by
  apply Lp.ext
  have h := (actualPull_rep μ e he z).comp_tendsto he.symm.quasiMeasurePreserving.tendsto_ae
  filter_upwards [actualPull_rep μ e.symm he.symm (actualPull μ e he z),h] with x h1 h2
  exact h1.trans (h2.trans (by simp))

def actualPullIso (e : Q≃ᵐ Q) (he : MeasurePreserving e μ μ) : H2 μ E≃ₗᵢ[ℝ]H2 μ E :=
  LinearIsometryEquiv.ofSurjective (actualPull μ e he) (by
    intro z
    exact ⟨actualPull μ e.symm he.symm z,by simpa using actualPull_inverse μ e.symm he.symm z⟩)

theorem actualPullIso_apply (e : Q≃ᵐ Q) (he : MeasurePreserving e μ μ) (z : H2 μ E) :
    actualPullIso μ e he z=actualPull μ e he z := rfl

theorem actualPullIso_symm (e : Q≃ᵐ Q) (he : MeasurePreserving e μ μ) (z : H2 μ E) :
    (actualPullIso μ e he).symm z=actualPullIso μ e.symm he.symm z := by
  apply (actualPullIso μ e he).injective
  rw [LinearIsometryEquiv.apply_symm_apply,actualPullIso_apply,actualPullIso_apply]
  exact (actualPull_inverse μ e.symm he.symm z).symm

theorem actualPull_radius_preserved (e : Q≃ᵐ Q) (he : MeasurePreserving e μ μ) (R : ℝ)
    (z : H2 μ E) (hz : z∈pointRadius μ R) : actualPullIso μ e he z∈pointRadius μ R := by
  change ∀ᵐ x ∂μ,‖actualPull μ e he z x‖≤R
  change ∀ᵐ x ∂μ,‖z x‖≤R at hz
  have hp := he.quasiMeasurePreserving.tendsto_ae.eventually hz
  filter_upwards [actualPull_rep μ e he z,hp] with x h1 h2
  change ‖z (e x)‖≤R at h2
  change actualPull μ e he z x=z (e x) at h1
  rw [h1]
  exact h2

#print axioms IwaniecMartin.actualPull_inverse
#print axioms IwaniecMartin.actualPullIso_symm
#print axioms IwaniecMartin.actualPull_radius_preserved
end IwaniecMartin
