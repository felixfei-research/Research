import SemidiskGlobalRigidity
import SemidiskNearZero
import SemidiskFirstMode

noncomputable section
namespace SemidiskModel
open Set Filter MeasureTheory Metric
open scoped Topology NNReal

abbrev chartFunction (U : Point→ℝ) (o n : Point) : Point→ℝ := U ∘ localToSpatial o n

structure ChartAnalyticReadout (U : Point→ℝ) (k j g : ℝ) where
  C : ℝ≥0
  lipschitz : LipschitzWith C U
  vanishesBelow : ∀ z : Point,z.2≤0 → U z=0
  Dr : ℝ→ℝ→ℝ
  Dθ : ℝ→ℝ→ℝ
  green : ChartGreenData U k j Dr Dθ
  tangent : ∀ φ : CartesianTest,TangentGreenInput U k g φ
  lapMeas : ∀ φ : CartesianTest,Measurable φ.laplacian
  compact : ∀ r : ℕ→ℝ,Tendsto r atTop (𝓝[>] 0) →
      ∃ σ : ℕ→ℕ,StrictMono σ ∧ ∃ W : Point→ℝ,Continuous W ∧
        ∀ K : Set Point,IsCompact K →
          TendstoUniformlyOn (fun m=>blowupProfile U (r (σ m))) W atTop K
  localQuotientLip : ∀ a∈Ioo (0:ℝ) (j/k),∀ b∈Ioo (0:ℝ) (j/k),a≤b →
    ∃ C : ℝ≥0,LipschitzOnWith C (fun r=>angularMoment U r/scaledJ k r) (Icc a b)
  compactProductLip : ∀ a b p q,0<a → a<b → b≤p → p<q → q<j/k →
    ∃ C : ℝ≥0,LipschitzWith C
      (fun r=>r*scaledJ₁ k r*angularMoment U r*radialTrap a b p q r)
  wronskianInt : LocallyIntegrable (angularW (angularMoment U) (scaledJ k)
      (radialDerivativeMoment Dr) (scaledJ₁ k)) volume
  termInt : ∀ a b p q,0<a → a<b → b≤p → p<q → q<j/k →
       let A := angularMoment U
       let A₁ := radialDerivativeMoment Dr
       let J := scaledJ k
       let J₁ := scaledJ₁ k
       let c := radialPotential k
       Integrable (fun r => -(r*A₁ r*(J₁ r*radialTrap a b p q r+J r*stepDerivative a b p q r))+
         c r*A r*J r*radialTrap a b p q r) ∧
       Integrable (fun r => (r*J₁ r*A₁ r-c r*J r*A r)*radialTrap a b p q r+
         r*J₁ r*A r*stepDerivative a b p q r)

theorem actual_chart_flux_overlap (U : Point→ℝ) (hU : Continuous U)
    {k j g : ℝ} (hk : 0<k) (hj : 0<j) (hz : j1 j=0)
    (hFirst : ∀ t∈Ioo 0 j,0<j1 t)
    (o n : Point) (hn : n∈UnitNormals)
    (weyl : ∀ w : Point→ℝ, Continuous w → IsWeakHarmonic w → AnalyticOnNhd ℝ w univ)
    (s : ChartAnalyticReadout (chartFunction U o n) k j g) :
    g/fluxCap k j≤∫ p,U p*rigidMode k j o n p := by
  let Q := chartFunction U o n
  have hFlat := actual_blowup_angular_uniform Q k g (fun p hp=>s.vanishesBelow p hp.le)
    s.tangent s.lapMeas weyl s.compact
  have hAr : ∀ᵐ r ∂volume.restrict (Ioo (0:ℝ) (j/k)),
      HasDerivAt (angularMoment Q) (radialDerivativeMoment s.Dr r) r := by
    filter_upwards [s.green.radialChain] with r hr
    exact actual_radial_moment_derivative Q s.lipschitz s.Dr r (s.green.hMeas r) hr
  have hAz := actual_wronskian_small_origin Q s.lipschitz (s.vanishesBelow (0,0) le_rfl)
    s.Dr hk hj hAr
  have hA := actual_chart_angular_comparison Q s.lipschitz hk hj hFirst s.vanishesBelow s.Dr s.Dθ
    s.green hFlat s.localQuotientLip s.compactProductLip s.wronskianInt hAz s.termInt
  have hI := actual_inner_product_lower_from_angular s.lipschitz.continuous hk hj hz hFirst hA
  have hFlux : g/fluxCap k j=2*normFactor k j*g/k := by unfold fluxCap; rw [div_div_eq_mul_div,mul_comm g]
  rw [hFlux]
  refine hI.trans_eq ?_
  have hMP := localToSpatial_measurePreserving o n hn
  let F (p : Point) := U p*rigidMode k j o n p
  have hF : Continuous F := by
    unfold F rigidMode
    exact hU.mul ((semidiskExtended_continuous hk hz).comp (by unfold spatialToLocal; fun_prop))
  have hMap := integral_map hMP.measurable.aemeasurable
    (hF.aestronglyMeasurable (μ:=Measure.map (localToSpatial o n) volume))
  rw [hMP.map_eq] at hMap
  rw [hMap]
  apply integral_congr_ae
  filter_upwards with p
  simp only [Q,chartFunction,Function.comp_apply,F,rigidMode,to_from_spatial_inverse o n p hn]

/-- Universal sharp comparison and equality rigidity under the explicit
physical convex-boundary Green, tangent-chart and weak regularity readouts.
The semantic boundary measure is the physical boundary measure supplied
with these readouts, not a normalized counting surrogate. -/
theorem universal_sharp_semidisk_comparison_and_rigidity
    (Ω K : Set Point) (hK : IsCompact K) (U : Point→ℝ) (hU : Continuous U)
    (iU : Integrable U) (iU2 : Integrable (fun p=>(U p)^2)) (nU : (∫ p,(U p)^2)=1)
    (hΩ : ∀ p,0<U p ↔ p∈Ω)
    (k j : ℝ) (hk : 0<k) (hj : 0<j) (hz : j1 j=0) (hFirst : ∀ t∈Ioo 0 j,0<j1 t)
    (μ : Measure Point) (g : Point→ℝ)
    (weyl : ∀ w : Point→ℝ, Continuous w → IsWeakHarmonic w → AnalyticOnNhd ℝ w univ)
    (charts : ∀ᵐ o ∂μ,o∈K ∧ ∃ n∈UnitNormals,
      Nonempty (ChartAnalyticReadout (chartFunction U o n) k j (g o))) :
    (∀ᵐ o ∂μ,(g o)/k^2≤1/(Real.sqrt Real.pi*j*|j0 j|)) ∧
    (IsLeast {L : ℝ | ∀ᵐ o ∂μ,g o/k^2≤L} (1/(Real.sqrt Real.pi*j*|j0 j|)) →
      ∃ o∈K,∃ n∈UnitNormals,Ω=spatialToLocal o n ⁻¹' domain (j/k)) := by
  have hChart : ∀ᵐ o ∂μ,o∈K ∧ ∃ n∈UnitNormals,
      g o/fluxCap k j ≤ ∫ p,U p*rigidMode k j o n p := by
    filter_upwards [charts] with o ho
    obtain ⟨hoo,n,hn,⟨s⟩⟩ := ho
    exact ⟨hoo,n,hn,actual_chart_flux_overlap U hU hk hj hz hFirst o n hn weyl s⟩
  obtain ⟨hBound,hRigid⟩ := shape_from_ae_sharp_chart_overlap U hU iU iU2 nU Ω hΩ
    hk hj hz hFirst μ g K hK hChart
  have M : 0<normFactor k j := normFactor_pos hk hj (j0_nonzero_at_firstRoot hj hz hFirst)
  have hF : fluxCap k j/k^2 = 1/(Real.sqrt Real.pi*j*|j0 j|) := by
    unfold fluxCap normFactor
    have ha : Real.sqrt Real.pi≠0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    field_simp [hk.ne',hj.ne',ha,abs_ne_zero.2 (j0_nonzero_at_firstRoot hj hz hFirst)]
  constructor
  · rw [← hF]
    exact hBound.mono fun _ h=>div_le_div_of_nonneg_right h (sq_nonneg _)
  · intro h
    rw [← hF] at h
    apply hRigid
    refine ⟨hBound,?_⟩
    intro L hL
    change (∀ᵐ o ∂μ,g o≤L) at hL
    have M := h.2 (show ∀ᵐ o ∂μ,g o/k^2≤L/k^2 from hL.mono
      (fun _ ho=>div_le_div_of_nonneg_right ho (sq_nonneg _)))
    exact (div_le_div_iff_of_pos_right (sq_pos_of_pos hk)).1 M

#print axioms universal_sharp_semidisk_comparison_and_rigidity
end SemidiskModel
