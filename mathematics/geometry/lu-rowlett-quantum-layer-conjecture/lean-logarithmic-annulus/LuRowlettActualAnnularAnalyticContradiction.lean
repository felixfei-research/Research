import LuRowlettActualThreeCoordinatePoissonExtraction
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal
namespace LuRowlettLogPotential
noncomputable section

def actualGradientVectorX (V:Fin 3→AnnularGradientL2) (w:ℂ) : Vector3:=
  WithLp.toLp 2 (fun i=>(V i).1 w)

def actualGradientVectorY (V:Fin 3→AnnularGradientL2) (w:ℂ) : Vector3:=
  WithLp.toLp 2 (fun i=>(V i).2 w)

theorem actualHarmonicLaplacianCoordinates (W:ℂ→ℝ) (z:ℂ)
    (h:HarmonicAt W z):
    fderiv ℝ (fderiv ℝ W) z 1 1+fderiv ℝ (fderiv ℝ W) z Complex.I Complex.I=0 := by
  have he:=h.2.eq_of_nhds
  simp only [laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_two_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,Pi.zero_apply] at he
  exact he

/-- The fully composed analytic contradiction of the manuscript: actual
signed logarithmic normalized conformal metrics, actual bounded L² coordinate
values and weak gradients, and actual vanishing annular signed-dual tests
force the impossible harmonic conical limit. No harmonic regularity,
compactness, Poisson solver, derivative product limit, or planarity premise
remains. The geometric construction of these actual analytic inputs from the
asymptotically flat embedded surface is still separate. -/
theorem actualAnnularAnalyticContradiction (μ:SignedMeasure ℂ) (h0:μ.totalVariation {0}=0) (Rμ:ℝ)
    (hμ:∀ᵐ ζ∂μ.totalVariation,‖ζ‖≤Rμ)
    (h f:ℂ→ℝ) (hm:Measurable h) (hc:ContinuousAt h 0)
    (fm:Measurable f) (fc:ContinuousAt f 0) (hf0:f 0=0)
    (γ:ℝ) (hlo:-2<γ) (hhi:γ≤ -1)
    (rad:ℕ→{r:ℝ // 0<r}) (hrad:Tendsto rad atTop positiveRadiusFilter)
    (Y:ℕ→Fin 3→AnnularScalarL2) (V:ℕ→Fin 3→AnnularGradientL2)
    (M:ℝ) (hM:∀ n i,‖Y n i‖+‖V n i‖≤M)
    (hweak:∀ n i (T:AnnularSmoothTest),⟪Y n i,T.grad.1⟫_ℝ= -⟪(V n i).1,T.value⟫_ℝ ∧
      ⟪Y n i,T.grad.2⟫_ℝ= -⟪(V n i).2,T.value⟫_ℝ)
    (hsmall:∀ i ε,0<ε→∀ᶠ n in atTop,∀ T:AnnularSmoothTest,|⟪V n i,T.grad⟫_ℝ|≤ε*Real.sqrt T.energy)
    (hmetricX:∀ n,∀ᵐ w∂annulusMeasure,‖actualGradientVectorX (V n) w‖^2=
      unsmoothedNormalizedMetric μ h f γ (rad n).val w)
    (hmetricY:∀ n,∀ᵐ w∂annulusMeasure,‖actualGradientVectorY (V n) w‖^2=
      unsmoothedNormalizedMetric μ h f γ (rad n).val w)
    (hmetricXY:∀ n,∀ᵐ w∂annulusMeasure,⟪actualGradientVectorX (V n) w,actualGradientVectorY (V n) w⟫_ℝ=0) :
    False := by
  obtain ⟨φ,W,Y₀,V₀,hφ,hWs,hWh,hWe,hStrong⟩:=actualThreeCoordinatePoissonExtraction Y V M hM hweak hsmall
  have hW2:∀ i,ContDiffOn ℝ 2 (W i) annulus:=fun i=>(hWs i).of_le
    (show (2:WithTop ℕ∞)≤(↑(⊤:ℕ∞):WithTop ℕ∞) from WithTop.coe_le_coe.mpr le_top)
  apply actualHarmonicMetricContradiction μ h0 Rμ hμ h f hm hc fm fc hf0 γ hlo hhi atTop (rad ∘ φ) (hrad.comp hφ.tendsto_atTop)
    (fun n=>actualGradientVectorX (V (φ n))) (fun n=>actualGradientVectorY (V (φ n))) W hW2
    (fun i z hz=>actualHarmonicLaplacianCoordinates (W i) z (hWh i z hz))
  intro z hz
  obtain ⟨δ,hδ,hδU⟩:=Metric.isOpen_iff.mp LuRowlettActual.open_annulus z hz
  let R:=δ/9
  have hR:0<R:=by unfold R;positivity
  have hA:closedBall z (8*R)⊆annulus:=(closedBall_subset_ball (by unfold R;linarith)).trans hδU
  let U:=ball z R
  have hU:U⊆annulus:=ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans hA)
  have hu:∀ n i,MemLp (fun w=>(V (φ n) i).1 w) 2 (volume.restrict U):=
    fun n i=>(Lp.memLp (V (φ n) i).1).mono_measure (Measure.restrict_mono hU le_rfl)
  have hv:∀ n i,MemLp (fun w=>(V (φ n) i).2 w) 2 (volume.restrict U):=
    fun n i=>(Lp.memLp (V (φ n) i).2).mono_measure (Measure.restrict_mono hU le_rfl)
  have hu':∀ i,MemLp (complexPartial (W i) 1) 2 (volume.restrict U):=fun i=>
    MemLp.ae_eq (show (fun w=>(V₀ i).1 w)=ᶠ[ae (volume.restrict U)] complexPartial (W i) 1 from
      ae_restrict_of_ae_restrict_of_subset hU (hWe i).2.1)
      ((Lp.memLp (V₀ i).1).mono_measure (Measure.restrict_mono hU le_rfl))
  have hv':∀ i,MemLp (complexPartial (W i) Complex.I) 2 (volume.restrict U):=fun i=>
    MemLp.ae_eq (show (fun w=>(V₀ i).2 w)=ᶠ[ae (volume.restrict U)] complexPartial (W i) Complex.I from
      ae_restrict_of_ae_restrict_of_subset hU (hWe i).2.2)
      ((Lp.memLp (V₀ i).2).mono_measure (Measure.restrict_mono hU le_rfl))
  refine ⟨U,mem_ball_self hR,hU,isOpen_ball,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro n
    exact vector3CoordinateMemLp _ (hu n)
  · intro n
    exact vector3CoordinateMemLp _ (hv n)
  · exact vector3CoordinateMemLp _ hu'
  · exact vector3CoordinateMemLp _ hv'
  · exact vector3StrongL2 _ _ hu hu' (fun i=>(hStrong z R hR hA i).2.1)
  · exact vector3StrongL2 _ _ hv hv' (fun i=>(hStrong z R hR hA i).2.2)
  · intro n;exact ae_restrict_of_ae_restrict_of_subset hU (hmetricX (φ n))
  · intro n;exact ae_restrict_of_ae_restrict_of_subset hU (hmetricY (φ n))
  · intro n;exact ae_restrict_of_ae_restrict_of_subset hU (hmetricXY (φ n))

#print axioms actualAnnularAnalyticContradiction
end
end LuRowlettLogPotential
