import LuRowlettActualMetricUniformMass
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal BigOperators
namespace LuRowlettLogPotential
noncomputable section

theorem actualConformalGradientCoordinateNorms (V:Fin 3→AnnularGradientL2) (a:ℂ→ℝ) (C:ℝ)
    (ha:∫ w in annulus,a w≤C)
    (hX:∀ᵐ w∂annulusMeasure,‖actualGradientVectorX V w‖^2=a w)
    (hY:∀ᵐ w∂annulusMeasure,‖actualGradientVectorY V w‖^2=a w):
    ∀ i,‖(V i).1‖^2≤C ∧ ‖(V i).2‖^2≤C := by
  intro i
  have hxMem:MemLp (actualGradientVectorX V) 2 annulusMeasure:=vector3CoordinateMemLp _ (fun i=>Lp.memLp (V i).1)
  have hyMem:MemLp (actualGradientVectorY V) 2 annulusMeasure:=vector3CoordinateMemLp _ (fun i=>Lp.memLp (V i).2)
  have hxI:Integrable (fun w=>‖actualGradientVectorX V w‖^2) annulusMeasure:=by
    simpa [ENNReal.toReal_ofNat,Real.rpow_two] using hxMem.integrable_norm_rpow (by norm_num) (by norm_num)
  have hyI:Integrable (fun w=>‖actualGradientVectorY V w‖^2) annulusMeasure:=by
    simpa [ENNReal.toReal_ofNat,Real.rpow_two] using hyMem.integrable_norm_rpow (by norm_num) (by norm_num)
  have hix:Integrable (fun w=>‖(V i).1 w‖^2) annulusMeasure:=by
    simpa [ENNReal.toReal_ofNat,Real.rpow_two] using (Lp.memLp (V i).1).integrable_norm_rpow (by norm_num) (by norm_num)
  have hiy:Integrable (fun w=>‖(V i).2 w‖^2) annulusMeasure:=by
    simpa [ENNReal.toReal_ofNat,Real.rpow_two] using (Lp.memLp (V i).2).integrable_norm_rpow (by norm_num) (by norm_num)
  constructor
  · rw [l2NormIntegral]
    have hb:∀ w,‖(V i).1 w‖^2≤‖actualGradientVectorX V w‖^2:=by
      intro w
      unfold actualGradientVectorX
      rw [vector3NormSqSum]
      exact Finset.single_le_sum (f:=fun j:Fin 3=>‖(V j).1 w‖^2) (fun j _=>sq_nonneg _) (Finset.mem_univ i)
    exact (integral_mono hix hxI hb).trans ((integral_congr_ae hX).trans_le ha)
  · rw [l2NormIntegral]
    have hb:∀ w,‖(V i).2 w‖^2≤‖actualGradientVectorY V w‖^2:=by
      intro w
      unfold actualGradientVectorY
      rw [vector3NormSqSum]
      exact Finset.single_le_sum (f:=fun j:Fin 3=>‖(V j).2 w‖^2) (fun j _=>sq_nonneg _) (Finset.mem_univ i)
    exact (integral_mono hiy hyI hb).trans ((integral_congr_ae hY).trans_le ha)

/-- The actual mean-centered scalar value and its actual coordinate weak
gradient have a uniform H¹ bound from the native annular mean Poincaré and
the upper bound on the actual normalized metric mass. -/
theorem actualMeanCenteredCoordinateH1Bound (F:ℂ→ℝ)
    (hF:ContinuousOn F closedAnnulus)
    (hFd:∀ w∈closedAnnulus,DifferentiableAt ℝ F w)
    (hFc:ContinuousOn (fderiv ℝ F) closedAnnulus)
    (Y:AnnularScalarL2) (V:AnnularGradientL2)
    (hY:(fun w=>Y w)=ᶠ[ae annulusMeasure] (fun w=>F w-annularMean F))
    (hVx:(fun w=>V.1 w)=ᶠ[ae annulusMeasure] complexPartial F 1)
    (hVy:(fun w=>V.2 w)=ᶠ[ae annulusMeasure] complexPartial F Complex.I)
    (C:ℝ) (hC:0≤C) (hx:‖V.1‖^2≤C) (hy:‖V.2‖^2≤C) :
    ‖Y‖+‖V‖≤Real.sqrt ((4+64*Real.pi^2)*(2*C))+Real.sqrt (2*C) := by
  have hX:Integrable (fun w=>‖V.1 w‖^2) annulusMeasure:=by
    simpa [ENNReal.toReal_ofNat,Real.rpow_two] using (Lp.memLp V.1).integrable_norm_rpow (by norm_num) (by norm_num)
  have hYy:Integrable (fun w=>‖V.2 w‖^2) annulusMeasure:=by
    simpa [ENNReal.toReal_ofNat,Real.rpow_two] using (Lp.memLp V.2).integrable_norm_rpow (by norm_num) (by norm_num)
  have hE:(∫ w in annulus,‖complexPartial F 1 w‖^2+‖complexPartial F Complex.I w‖^2)=‖V.1‖^2+‖V.2‖^2:=by
    rw [l2NormIntegral,l2NormIntegral,←integral_add hX hYy]
    apply integral_congr_ae
    filter_upwards [hVx,hVy] with w hwx hwy
    simp [hwx,hwy]
  have hYY:‖Y‖^2=(∫ w in annulus,‖F w-annularMean F‖^2):=by
    rw [l2NormIntegral]
    apply integral_congr_ae
    filter_upwards [hY] with w hw
    rw [hw]
  have hP:0≤4+64*Real.pi^2:=by positivity
  have hbY:‖Y‖^2≤(4+64*Real.pi^2)*(2*C):=by
    rw [hYY]
    apply (actualAnnularMeanPoincare F hF hFd hFc).trans
    rw [hE]
    exact mul_le_mul_of_nonneg_left (by linarith) hP
  have hbV:‖V‖≤Real.sqrt (2*C):=by
    rw [WithLp.prod_norm_eq_of_L2]
    exact Real.sqrt_le_sqrt (by linarith)
  have hbYY:‖Y‖≤Real.sqrt ((4+64*Real.pi^2)*(2*C)):=by
    rw [←Real.sqrt_sq (norm_nonneg Y)]
    exact Real.sqrt_le_sqrt hbY
  exact add_le_add hbYY hbV

theorem actualMeanCenteredMetricH1Uniform (μ:SignedMeasure ℂ) (h0:μ.totalVariation {0}=0) (Rμ:ℝ)
    (hμ:∀ᵐ ζ∂μ.totalVariation,‖ζ‖≤Rμ)
    (h f:ℂ→ℝ) (hm:Measurable h) (hc:ContinuousAt h 0)
    (fm:Measurable f) (fc:ContinuousAt f 0) (hf0:f 0=0)
    (γ:ℝ) (hγ:γ≤0)
    (rad:ℕ→{r:ℝ // 0<r}) (hrad:Tendsto rad atTop positiveRadiusFilter)
    (F:ℕ→Fin 3→ℂ→ℝ)
    (hF:∀ n i,ContinuousOn (F n i) closedAnnulus)
    (hFd:∀ n i w,w∈closedAnnulus→DifferentiableAt ℝ (F n i) w)
    (hFc:∀ n i,ContinuousOn (fderiv ℝ (F n i)) closedAnnulus)
    (Y:ℕ→Fin 3→AnnularScalarL2) (V:ℕ→Fin 3→AnnularGradientL2)
    (hY:∀ n i,(fun w=>Y n i w)=ᶠ[ae annulusMeasure] (fun w=>F n i w-annularMean (F n i)))
    (hVx:∀ n i,(fun w=>(V n i).1 w)=ᶠ[ae annulusMeasure] complexPartial (F n i) 1)
    (hVy:∀ n i,(fun w=>(V n i).2 w)=ᶠ[ae annulusMeasure] complexPartial (F n i) Complex.I)
    (hmetricX:∀ n,∀ᵐ w∂annulusMeasure,‖actualGradientVectorX (V n) w‖^2=
      unsmoothedNormalizedMetric μ h f γ (rad n).val w)
    (hmetricY:∀ n,∀ᵐ w∂annulusMeasure,‖actualGradientVectorY (V n) w‖^2=
      unsmoothedNormalizedMetric μ h f γ (rad n).val w):
    ∃ M:ℝ,∀ n i,‖Y n i‖+‖V n i‖≤M := by
  obtain ⟨C,hC,hMass⟩:=actualMetricUniformMass μ h0 Rμ hμ h f hm hc fm fc hf0 γ hγ rad hrad V hmetricX
  refine ⟨Real.sqrt ((4+64*Real.pi^2)*(2*C))+Real.sqrt (2*C),?_⟩
  intro n i
  have hb:=actualConformalGradientCoordinateNorms (V n) _ C (hMass n) (hmetricX n) (hmetricY n) i
  exact actualMeanCenteredCoordinateH1Bound (F n i) (hF n i) (hFd n i) (hFc n i)
    (Y n i) (V n i) (hY n i) (hVx n i) (hVy n i) C hC hb.1 hb.2

#print axioms actualConformalGradientCoordinateNorms
#print axioms actualMeanCenteredCoordinateH1Bound
#print axioms actualMeanCenteredMetricH1Uniform
end
end LuRowlettLogPotential
