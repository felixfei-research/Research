import MZFilteredSmoothInputDraft
import MZFilteredGraphEnergyDraft

open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.Elementwise ENNReal SchwartzMap FourierTransform ContDiff
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "L2" => MeasureTheory.Lp E 2 (volume : Measure ℝ)

def unweight (a : ℝ) {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] (f : ℝ → A) : ℝ → A :=
  fun t => Real.exp (a*t) • f t

set_option maxHeartbeats 1300000 in
theorem smooth_core_actual_graph_solution
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (a ρ : ℝ) (ha : 0<a) (hρ : 0<ρ)
    (g : 𝓢(ℝ,E)) (hgc : HasCompactSupport g) (hg0 : ∀ t≤0,g t=0) :
    let f := unweight a g
    ∃ (q : ℝ → H) (r : ℝ → E) (hrp : MemLp (weightedHalf a r) 2 volume),
      Differentiable ℝ q ∧ Continuous r ∧ (∀ t≤0,q t=0 ∧ r t=0) ∧
      (∀ t,J.toContinuousLinearMap.adjoint (q t)=0) ∧
      (∀ t, InGeneratorGraph U (primitive (fun s => q s+J (r s)) t)
        (q t+J ((ρ:ℂ) • primitive r t-primitive f t))) ∧
      hrp.toLp (weightedHalf a r) =
        filteredLineMap U J hU hc hu h0 a ρ ha hρ (g.toLp 2 volume) := by
  let f := unweight a g
  let b := a/2
  have hb : 0<b := by dsimp [b]; linarith
  have hab : b<a := by dsimp [b]; linarith
  have hfc : HasCompactSupport f := hgc.smul_left (f:=fun t => Real.exp (a*t))
  have hfs : ContDiff ℝ ∞ f := (contDiff_const.mul contDiff_id).exp.smul g.smooth'
  have hf0 (t : ℝ) (ht : t≤0) : f t=0 := by change Real.exp (a*t) • g t=0; rw [hg0 t ht,smul_zero]
  have hdec := smooth_compact_causal_laplace_decay f hfs hfc hf0 5 hb
  have hforce := smooth_compact_recovered_by_contour f hfs hfc hf0 hb
  let R := fun z => (filteredMatrix (actualG U J z) z ρ).toEuclideanLin (vectorLaplace f z)
  let r := inverseContour R b
  obtain ⟨q,hqd,hqc,hrc,hzero,horth,hgraph⟩ :=
    actual_rapid_graph_history U J hU hc hu h0 ρ b hρ hb (vectorLaplace f) hdec
  have hRd : SymbolDecay b 5 R := filtered_symbol_decay U J hU hc hu h0 ρ hρ hb hdec
  obtain ⟨hra,D,hD,S,hS⟩ := (hRd.lower (show 4≤5 by decide)).contour
  obtain ⟨-, -,⟨B,hB,hbnd⟩,hLap⟩ := actual_contour_inverse_basic hD hS hra
  have hwf : weightedHalf a f = g := by
    funext t
    by_cases ht : t∈Ioi (0:ℝ)
    · rw [weightedHalf,indicator_of_mem ht]
      change Real.exp (-a*t) • (Real.exp (a*t) • g t)=_
      rw [smul_smul, ← Real.exp_add, show -a*t+a*t=0 by ring, Real.exp_zero,one_smul]
    · rw [weightedHalf,indicator_of_notMem ht,hg0 t (le_of_not_gt ht)]
  let L := MZVectorLine.FourierL2 (I:=I)
  have hFG : (fun ξ : ℝ => vectorLaplace f (linePoint a ξ)) = (SchwartzMap.fourierTransformCLM ℂ g : ℝ → E) := by
    funext ξ
    rw [← weightedHalf_fourier_eq_vectorLaplace,hwf]
    rfl
  have hF₀ : MemLp (fun ξ : ℝ => vectorLaplace f (linePoint a ξ)) 2 volume := by
    rw [hFG]
    exact (SchwartzMap.fourierTransformCLM ℂ g).memLp 2 volume
  have hRF : MemLp (fun ξ : ℝ => R (linePoint a ξ)) 2 volume := by
    have hC : Continuous (fun ξ : ℝ => R (linePoint a ξ)) :=
      continuous_iff_continuousAt.mpr fun ξ =>
        (hra _ (by simpa using hab.le)).continuousAt.comp (continuous_linePoint a).continuousAt
    have hA (ξ : ℝ) : ‖R (linePoint a ξ)‖≤(1/ρ)*‖vectorLaplace f (linePoint a ξ)‖ :=
      filtered_action_bound U J hU hc hu h0 _ (by simpa) ρ hρ _
    exact hF₀.of_le_mul hC.aestronglyMeasurable (Filter.Eventually.of_forall hA)
  have he : 𝓕 (weightedHalf a r) = (fun ξ : ℝ => R (linePoint a ξ)) := by
    funext ξ
    rw [weightedHalf_fourier_eq_vectorLaplace]
    exact hLap _ (by simpa using hab)
  obtain ⟨hi,hLp⟩ := weightedHalf_integrable a b B hab r hrc hbnd
  have hP : MemLp (𝓕 (weightedHalf a r)) 2 volume := he.symm ▸ hRF
  have hp := MZVectorLine.fourierL2_eq_fourier_of_integrable _ hi hLp hP
  refine ⟨q,r,hLp,hqd,hrc,hzero,horth,?_,?_⟩
  · rw [hforce] at hgraph
    exact hgraph
  · apply filteredLineMap_unique U J hU hc hu h0 a ρ ha hρ
    rw [hp,MZVectorLine.FourierL2_apply_test]
    filter_upwards [hP.coeFn_toLp,((SchwartzMap.fourierTransformCLM ℂ g).memLp 2 (volume : Measure ℝ)).coeFn_toLp]
      with ξ h1 h2
    change ((SchwartzMap.fourierTransformCLM ℂ g).toLp 2 volume) ξ = _ at h2
    rw [h1,h2,congrFun he ξ,← congrFun hFG ξ]

#print axioms smooth_core_actual_graph_solution
end MZResidue
