import MZFilteredWeightedStabilityDraft
import MZFilteredHolomorphicDraft

open Matrix MeasureTheory Set
open scoped Matrix.Norms.Elementwise ENNReal
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "M" => Matrix I I ℂ
local notation "L2" => MeasureTheory.Lp E 2 MeasureTheory.volume

def linePoint (a ξ : ℝ) : ℂ := (a:ℂ)+(2*Real.pi*ξ:ℝ)*Complex.I
@[simp] theorem linePoint_re (a ξ : ℝ) : (linePoint a ξ).re=a := by
  simp [linePoint,Complex.add_re,Complex.mul_re]

theorem continuous_linePoint (a : ℝ) : Continuous (linePoint a) := by
  unfold linePoint
  fun_prop

theorem matrix_action_continuous :
    Continuous (fun p : M × E => p.1.toEuclideanLin p.2) := by
  let L := PiLp.continuousLinearEquiv 2 ℂ (fun _ : I => ℂ)
  apply L.symm.continuous.comp
  change Continuous (fun p : M × E => (p.1.mulVec (WithLp.ofLp p.2)))
  apply continuous_pi
  intro i
  simp only [Matrix.mulVec, dotProduct]
  apply continuous_finset_sum
  intro j hj
  exact (continuous_apply j |>.comp ((continuous_apply i).comp continuous_fst)).mul
    ((continuous_apply j).comp (L.continuous.comp continuous_snd))

open scoped Matrix.Norms.L2Operator in
theorem filtered_action_bound
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hUc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hUs : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (hU0 : ∀ v,U 0 v=v) (z : ℂ) (hz : 0<z.re) (ρ : ℝ) (hρ : 0<ρ) (v : E) :
    ‖(filteredMatrix (actualG U J z) z ρ).toEuclideanLin v‖ ≤ (1/ρ)*‖v‖ :=
  (Matrix.l2_opNorm_mulVec _ v).trans <| mul_le_mul_of_nonneg_right
    (filteredMatrix_norm_le _ z ρ hρ
      (actualG_right_invertible U J hU hUc hUs hU0 z hz)
      (actualG_strong_real U J hU hUc hUs hU0 z hz)) (norm_nonneg _)

set_option maxHeartbeats 500000 in
/-- True Fourier-line response exists in weighted L², prior to the separate causality identification. -/
theorem filtered_l2_response_exists
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hUc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hUs : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (hU0 : ∀ v,U 0 v=v)
    (a ρ : ℝ) (ha : 0<a) (hρ : 0<ρ)
    (f : L2) :
    ∃ r : L2, ∀ᵐ ξ : ℝ ∂volume,
      ((MZVectorLine.FourierL2 (I:=I)) r) ξ =
        (filteredMatrix (actualG U J (linePoint a ξ)) (linePoint a ξ) ρ).toEuclideanLin
          (((MZVectorLine.FourierL2 (I:=I)) f) ξ) := by
  let A : ℝ → M := fun ξ => filteredMatrix (actualG U J (linePoint a ξ)) (linePoint a ξ) ρ
  have hA : Continuous A := by
    apply continuous_iff_continuousAt.mpr
    intro ξ
    apply (filtered_actual_analytic U J hU hUc hUs hU0 ρ hρ (z:=linePoint a ξ) (by simpa using ha)).continuousAt.comp
    exact (continuous_linePoint a).continuousAt
  let g : L2 := (MZVectorLine.FourierL2 (I:=I)) f
  let w : ℝ → E := fun ξ => (A ξ).toEuclideanLin (g ξ)
  have haesm : AEStronglyMeasurable A (volume : Measure ℝ) := hA.aestronglyMeasurable
  have hgesm : AEStronglyMeasurable (fun ξ : ℝ => g ξ) (volume : Measure ℝ) :=
    Lp.aestronglyMeasurable g
  have hpair : AEStronglyMeasurable (fun ξ : ℝ => (A ξ,g ξ)) (volume : Measure ℝ) :=
    haesm.prodMk hgesm
  have hm : AEStronglyMeasurable w (volume : Measure ℝ) := by
    change AEStronglyMeasurable ((fun p : M × E => p.1.toEuclideanLin p.2) ∘
      (fun ξ : ℝ => (A ξ,g ξ))) (volume : Measure ℝ)
    exact matrix_action_continuous.comp_aestronglyMeasurable hpair
  have hbound : ∀ ξ, ‖w ξ‖ ≤ (1/ρ)*‖g ξ‖ := by
    intro ξ
    let z := linePoint a ξ
    have hz : 0<z.re := by simpa [z] using ha
    exact filtered_action_bound U J hU hUc hUs hU0 z hz ρ hρ (g ξ)
  have hLp : MemLp w 2 volume := (Lp.memLp g).of_le_mul hm (Filter.Eventually.of_forall hbound)
  refine ⟨(MZVectorLine.FourierL2 (I:=I)).symm (hLp.toLp w), ?_⟩
  simpa only [LinearIsometryEquiv.apply_symm_apply] using hLp.coeFn_toLp

#print axioms filtered_l2_response_exists
end MZResidue
