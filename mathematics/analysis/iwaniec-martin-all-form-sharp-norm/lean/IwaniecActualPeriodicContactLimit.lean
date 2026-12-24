import IwaniecActualPeriodicApproximateIdentity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

/-! From the actual even-averaged variational estimate, the literal
bounded cutoff pairing tends to zero. Strong L² approximate identity,
a genuine a.e. subsequence, and dominated convergence supply the limit;
no asserted convergence of the tests or pairing is an extra premise. -/
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
attribute [local instance] Real.fact_zero_lt_one
variable {d : Type*} [Fintype d] [DecidableEq d]
variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
local notation "μ" => actualTorusHaar d

theorem actualSlackTest_pairing_integral (S : ℝ) (h : H2 μ U)
    (z : ActualTorusC1Test d E) (φ : ActualTorusC1Test d U) :
    ⟪h,torusContinuousL2 (actualSlackTest S z φ).value⟫ =
      ∫ q,⟪h q,actualSlackCutoff S (z.value q) • φ.value q⟫ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  have hre : (torusContinuousL2 (actualSlackTest S z φ).value : ActualTorus d→U)
      =ᵐ[μ] (actualSlackTest S z φ).value := ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ _
  filter_upwards [hre] with q hq
  rw [hq]
  rfl

theorem actualSlackTest_pairing_subsequence_limit (S : ℝ)
    (h : H2 μ U) (z : H2 μ E) (zs : ℕ→ActualTorusC1Test d E)
    (φ : ActualTorusC1Test d U)
    (hz : Tendsto (fun k=>torusContinuousL2 (zs k).value) atTop (𝓝 z)) :
    ∃ j : ℕ→ℕ,StrictMono j ∧
      Tendsto (fun k=>⟪h,torusContinuousL2 (actualSlackTest S (zs (j k)) φ).value⟫)
        atTop (𝓝 (∫ q,⟪h q,actualSlackCutoff S (z q) • φ.value q⟫ ∂μ)) := by
  obtain ⟨j,hj,hAE⟩ := (tendstoInMeasure_of_tendsto_Lp hz).exists_seq_tendsto_ae
  refine ⟨j,hj,?_⟩
  simp_rw [actualSlackTest_pairing_integral]
  let F (k : ℕ) (q : ActualTorus d) := ⟪h q,actualSlackCutoff S ((zs (j k)).value q) • φ.value q⟫
  let G (q : ActualTorus d) := ⟪h q,actualSlackCutoff S (z q) • φ.value q⟫
  have hχ : Continuous (actualSlackCutoff S : E→ℝ) :=
    Real.smoothTransition.continuous.comp (continuous_const.sub (continuous_norm.pow 2))
  have hF (k : ℕ) : AEStronglyMeasurable (F k) μ := by
    exact (Lp.aestronglyMeasurable h).inner ((hχ.comp (zs (j k)).value.continuous).smul
      φ.value.continuous).aestronglyMeasurable
  have hhI : Integrable (h:ActualTorus d→U) μ :=
    memLp_one_iff_integrable.mp ((Lp.memLp h).mono_exponent (by norm_num))
  have hBoundI : Integrable (fun q=>‖h q‖*‖φ.value‖) μ := hhI.norm.mul_const _
  have hBound (k : ℕ) : ∀ᵐ q ∂μ,‖F k q‖≤‖h q‖*‖φ.value‖ := by
    filter_upwards [] with q
    dsimp [F]
    apply (abs_real_inner_le_norm _ _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    unfold actualSlackCutoff
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans
      (ContinuousMap.norm_coe_le_norm φ.value q)
  have hReps : ∀ᵐ q ∂μ,∀ k,(torusContinuousL2 (zs k).value) q=(zs k).value q :=
    ae_all_iff.mpr (fun k=>ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ (zs k).value)
  have hLim : ∀ᵐ q ∂μ,Tendsto (fun k=>F k q) atTop (𝓝 (G q)) := by
    filter_upwards [hReps,hAE] with q hrep hlim
    have hlim' : Tendsto (fun k=>(zs (j k)).value q) atTop (𝓝 (z q)) := by
      apply hlim.congr'
      filter_upwards [] with k
      exact hrep (j k)
    exact (tendsto_const_nhds.inner (((hχ.continuousAt.tendsto).comp hlim').smul tendsto_const_nhds))
  exact tendsto_integral_of_dominated_convergence (fun q=>‖h q‖*‖φ.value‖) hF hBoundI hBound hLim

variable {n : ℕ}

theorem literal_periodic_slack_pairing_zero
    (B : Fin (n+1)→U→L[ℝ]E) (a : E) (R ε c L : ℝ)
    (hR : 0≤R) (hS : 0≤R-ε) (hc:0<c) (hL:0≤L)
    (η ζ : H2 (actualTorusHaar (Fin (n+1))) U) (z : H2 (actualTorusHaar (Fin (n+1))) E)
    (hη : weakGaugePi (actualTorusHaar (Fin (n+1))) (actualWeakTestAdjoint (fun j=>(B j).adjoint)) η=η)
    (hζ : weakGaugePi (actualTorusHaar (Fin (n+1))) (actualWeakTestAdjoint (fun j=>(B j).adjoint)) ζ=ζ)
    (hz : z∈pointRadius (actualTorusHaar (Fin (n+1))) R)
    (hZ : ∀ φ,⟪actualWeakTestValue φ,z⟫=⟪actualWeakTestValue φ,actualConstantL2 a⟫+
        ⟪actualWeakTestAdjoint (fun j=>(B j).adjoint) φ,ζ⟫)
    (hmin : ‖η-ζ‖=⨅ v : actualPeriodicConstraint (fun j=>(B j).adjoint) a R,‖η-(v:H2 (actualTorusHaar (Fin (n+1))) U)‖)
    (ts : ℕ→ℝ) (ht : ∀ k,0<ts k) (ht0 : Tendsto ts atTop (𝓝 0))
    (ν : ℕ→Measure (ActualTorus (Fin (n+1)))) [∀ k,IsProbabilityMeasure (ν k)]
    (heven : ∀ k,MeasurePreserving (fun y : ActualTorus (Fin (n+1))=>-y) (ν k) (ν k))
    (hSupport : ∀ s : Set (ActualTorus (Fin (n+1))),s∈𝓝 0→ ∀ᶠ k in atTop,∀ᵐ y ∂(ν k),y∈s)
    (hbound : ∀ k,∀ᵐ y ∂(ν k),‖η-actualTorusShift y η‖≤L*ts k)
    (zs : ℕ→ActualTorusC1Test (Fin (n+1)) E)
    (hRep : ∀ k,torusContinuousL2 (zs k).value=actualPeriodicAverage (ν k) z)
    (φ : ActualTorusC1Test (Fin (n+1)) U)
    (hJet : ∀ k q,‖(c*ts k) • actualExteriorContinuous B (actualSlackTest (R-ε) (zs k) φ) q‖≤ε) :
    (∫ q,⟪(η-ζ) q,actualSlackCutoff (R-ε) (z q) • φ.value q⟫ ∂(actualTorusHaar (Fin (n+1))))=0 := by
  have hApprox := actualPeriodicApproximateIdentity_L2 ν hSupport z
  have hLim : Tendsto (fun k=>torusContinuousL2 (zs k).value) atTop (𝓝 z) := by simpa only [hRep] using hApprox
  obtain ⟨j,hj,hPairLim⟩ := actualSlackTest_pairing_subsequence_limit (R-ε) (η-ζ) z zs φ hLim
  have hBound (k : ℕ) := literal_periodic_slack_perturbation_estimate B a R ε (ts (j k)) c L
    hR hS (ht (j k)) hc hL η ζ z hη hζ hz hZ hmin (ν (j k)) (heven (j k))
    (hbound (j k)) (zs (j k)) (hRep (j k)) φ (hJet (j k))
  have hSmall : Tendsto (fun k=>(L^2/c)*ts (j k)) atTop (𝓝 0) := by
    simpa using (ht0.comp hj.tendsto_atTop).const_mul (L^2/c)
  have h := le_of_tendsto_of_tendsto hPairLim.abs hSmall (Eventually.of_forall hBound)
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

#print axioms IwaniecMartin.actualSlackTest_pairing_integral
#print axioms IwaniecMartin.actualSlackTest_pairing_subsequence_limit
#print axioms IwaniecMartin.literal_periodic_slack_pairing_zero
end IwaniecMartin

