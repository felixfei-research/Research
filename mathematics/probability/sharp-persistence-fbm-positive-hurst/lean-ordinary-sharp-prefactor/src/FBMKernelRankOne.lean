import FBMKernelWeightedStrict
import FBMActualKilledCompact

/-!
The exact compact killed kernel for ordinary fBM has real rank-one
operator-norm asymptotics at a fixed sufficiently large time step.
This replaces a black-box complex Jentzsch theorem with the positive
resolvent and strict weighted-norm compactness argument.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

section Kernel
variable {X : Type*} [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]
local notation "E" => (Lp ℝ 2 m)
local notation "End" => (E →L[ℝ] E)

theorem positiveKernel_rankOne_at_discrete_times {D : Set X} (hD : MeasurableSet D)
    (hMass : 0 < m D) {k : X × X → ℝ} (hk : Measurable k)
    (hk2 : MemLp k 2 (m.prod m)) (hk₀ : ∀ z, 0 ≤ k z)
    (hkPos : ∀ᵐ z ∂(m.prod m).restrict (D ×ˢ D), 0 < k z)
    (T : End) (hT : T = realKernelOp m m (hk2.toLp k))
    (hMask : T = (wallMaskL2 m hD).comp (T.comp (wallMaskL2 m hD))) :
    let r := positivePowerGrowth T
    0 < r ∧ ∃ ψ v : E, 0 ≤ ψ ∧ 0 ≤ v ∧
      (∀ᵐ x ∂m.restrict D, 0 < ψ x) ∧ (∀ᵐ x ∂m.restrict D, 0 < v x) ∧
      (∀ᵐ x ∂m, x ∉ D → ψ x = 0) ∧ (∀ᵐ x ∂m, x ∉ D → v x = 0) ∧
      T ψ = r • ψ ∧ T.adjoint v = r • v ∧ ⟪v,ψ⟫_ℝ = 1 ∧
      Tendsto (fun n : ℕ ↦ ((r⁻¹ : ℝ) • T)^n) atTop
        (𝓝 (positiveModeProjection (innerSL ℝ v) ψ)) := by
  let r := positivePowerGrowth T
  have hr : 0 < r := by
    rw [show r = positivePowerGrowth T from rfl,hT]
    exact realKernelOp_positivePowerGrowth_on_negative_domain m hD hMass hk hk2 hk₀ hkPos
  obtain ⟨ψ,v,hψ,hv,hψD,hvD,hψCut,hvCut,hRight,hLeft,hPair⟩ :=
    positiveKernel_exact_real_modes m hD hk2 hk₀ hkPos T hT hMask hr
  refine ⟨hr,ψ,v,hψ,hv,hψD,hvD,hψCut,hvCut,hRight,hLeft,hPair,?_⟩
  let S := (r⁻¹ : ℝ) • T
  let M := wallMaskL2 m hD
  let φ := innerSL ℝ v
  let p := killedWeightedNorm m hD v
  have hRightS : S ψ = ψ := by
    change r⁻¹ • T ψ = ψ
    rw [hRight,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  have hLeftS : S.adjoint v = v := by
    change (star S) v = v
    rw [show S = (r⁻¹ : ℝ) • T from rfl,star_smul,ContinuousLinearMap.star_eq_adjoint]
    change r⁻¹ • T.adjoint v = v
    rw [hLeft,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  have hTcomp : IsCompactOperator T := hT.symm ▸ realKernelOp_compact m m (hk2.toLp k)
  have hScomp : IsCompactOperator S := by
    change IsCompactOperator (⇑((r⁻¹ : ℝ) • T))
    rw [ContinuousLinearMap.coe_smul']
    exact hTcomp.smul (r⁻¹ : ℝ)
  have hTpos : ConePreserving (realL2PositiveCone m) T := by
    intro x hx
    apply (mem_realL2PositiveCone m _).2
    rw [hT]
    exact (Lp.coeFn_nonneg _).mp (realKernelOp_nonnegative m hk2 hk₀ x
      ((Lp.coeFn_nonneg x).mpr ((mem_realL2PositiveCone m _).1 hx)))
  have hSpos : ConePreserving (realL2PositiveCone m) S := hTpos.smul_nonneg (inv_nonneg.mpr hr.le)
  have hCut (x : E) : M (S x) = S x := by
    have hTx : T x = M (T (M x)) := congrArg (fun U : End ↦ U x) hMask
    change M ((r⁻¹ : ℝ) • T x) = (r⁻¹ : ℝ) • T x
    rw [map_smul,hTx,wallMaskL2_apply_twice]
  have hStrict (x : E) (hx₀ : 0 ≤ x) (hx : x ≠ 0)
      (hXD : ∀ᵐ y ∂m, y ∉ D → x y = 0) : ∀ᵐ y ∂m.restrict D, 0 < S x y := by
    have hSupp := realL2_support_mass_on_domain m hD x hx hXD
    have hP := realKernelOp_strict_on_support m hD hk2 hk₀ hkPos x
      ((Lp.coeFn_nonneg x).mpr hx₀) hSupp
    filter_upwards [hP,ae_restrict_of_ae (s := D) (Lp.coeFn_smul (r⁻¹ : ℝ) (T x))] with y hy hz
    change 0 < ((r⁻¹ : ℝ) • T x : E) y
    rw [hz,Pi.smul_apply,smul_eq_mul,hT]
    exact mul_pos (inv_pos.mpr hr) hy
  have hp := continuous_killedWeightedNorm m hD v
  have hp0 := killedWeightedNorm_nonnegative m hD hv
  have hpDef (x : E) (hx : x ≠ 0) : 0 < p x := killedWeightedNorm_definite m hD hv hvD hx
  have hpSmul := killedWeightedNorm_smul m hD v
  have hpMono := killedWeightedNorm_decrease m hD hSpos hv hLeftS hCut
  have hL0 : 0 ≤ ‖v‖+2 := by positivity
  have hL := killedWeightedNorm_norm_bound m hD v
  obtain ⟨B,hB,hPower⟩ := positiveCompact_powers_uniform_bound S hScomp p hp hp0 hpDef hpSmul hpMono hL0 hL
  let U : Submodule ℝ E := LinearMap.ker φ.toLinearMap
  have hUClosed : IsClosed (U : Set E) := isClosed_eq φ.continuous continuous_const
  have hφS (x : E) : φ (S x) = φ x := by
    change ⟪v,S x⟫_ℝ = ⟪v,x⟫_ℝ
    rw [← ContinuousLinearMap.adjoint_inner_left,hLeftS]
  have hU (x : E) (hx : x ∈ U) : S x ∈ U := by
    change φ (S x) = 0
    rw [hφS]
    exact hx
  have hDrop (x : E) (hx : x ∈ U) (hxNe : x ≠ 0) : p (S x) < p x :=
    killedWeightedNorm_strict_mean_zero m hD hMass hSpos hv hvD hLeftS hCut hStrict hxNe hx
  have hVanish := positiveCompact_powers_vanish_on_strict_subspace S hScomp p hp hp0
    hpMono U hUClosed hU hDrop hL hL0 hB hPower
  exact compactPowers_to_positiveModeProjection S φ ψ hPair hRightS hVanish

end Kernel

section Actual
variable {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ω') [IsFiniteMeasure ν]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
variable [IsCountablyGenerated (atTop : Filter (Finset I))]

theorem actualKilled_discrete_rank_one (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν) :
    let m := stationaryEndpointLaw μ G b H
    ∃ (s : ℝ) (O : LatentSampleSpace → ℝ) (r : ℝ) (ψ v : Lp ℝ 2 m),
      let D := genuineNegState O
      0 < s ∧ Measurable O ∧
      (∀ t, lampertiModified μ G b H t =ᵐ[μ] O ∘ sampledLatentCoordinates μ G b H t) ∧
      0 < r ∧ r ≤ 1 ∧ 0 ≤ ψ ∧ 0 ≤ v ∧
      (∀ᵐ x ∂m.restrict D, 0 < ψ x) ∧ (∀ᵐ x ∂m.restrict D, 0 < v x) ∧
      (∀ᵐ x ∂m, x ∉ D → ψ x = 0) ∧ (∀ᵐ x ∂m, x ∉ D → v x = 0) ∧
      actualKilledL2 μ G b H s ψ = r • ψ ∧
      (actualKilledL2 μ G b H s).adjoint v = r • v ∧ ⟪v,ψ⟫_ℝ = 1 ∧
      Tendsto (fun n : ℕ ↦ ((r⁻¹ : ℝ) • actualKilledL2 μ G b H s)^n) atTop
        (𝓝 (positiveModeProjection (innerSL ℝ v) ψ)) := by
  let m := stationaryEndpointLaw μ G b H
  letI : IsProbabilityMeasure m :=
    Measure.isProbabilityMeasure_map (measurable_latentStateSample μ G b H 0).aemeasurable
  have hBound : ∀ᶠ s : ℝ in atTop, ‖endpointCross H s‖ < 1/8 :=
    (endpointCross_tendsto_zero H).eventually (gt_mem_nhds (by norm_num))
  obtain ⟨s,hs,hN⟩ := ((eventually_gt_atTop (0 : ℝ)).and hBound).exists
  obtain ⟨w,hw,hw2,_,hwPos,hwLaw⟩ := exactUnkilledEndpointPair_positive_L2_density μ G b H hs hN
  obtain ⟨O,hO,hObs,hK0,hMask⟩ := actualKilledL2_continuous_clock_on_negative_cutoff μ ν G b H R
  let D := genuineNegState O
  have hD : MeasurableSet D := measurableSet_genuineNegState hO
  have hMass : 0 < m D := genuineNegState_positive_stationary μ ν G b H R hO hObs
  obtain ⟨k,hk,hk2,hk₀,hkP,hkLaw⟩ :=
    actualKilledStatePair_positive_L2_of_fullGaussian_density μ ν G b H R hs hO hObs hw hw2 hwPos hwLaw
  let T := actualKilledL2 μ G b H s
  have hKT : T = realKernelOp m m (hk2.toLp k) :=
    actualKilledL2_eq_endpoint_kernel μ G b H s hk hk₀ hk2 hkLaw
  obtain ⟨hr,ψ,v,hRest⟩ := positiveKernel_rankOne_at_discrete_times m hD hMass hk hk2 hk₀ hkP T hKT (hMask s hs.le)
  have hContract : ‖T‖ ≤ 1 := actualKilledL2_contracts μ G b H s
  have hGrowthLe : positivePowerGrowth T ≤ 1 := by
    apply csInf_le (positivePowerGrowthSet_bddBelow T)
    refine ⟨zero_lt_one,1,zero_le_one,?_⟩
    intro n
    simp only [one_pow,one_mul]
    induction n with
    | zero => exact ContinuousLinearMap.norm_id_le
    | succ n ih =>
      rw [pow_succ]
      exact (norm_mul_le _ _).trans (by
        simpa using mul_le_mul ih hContract (norm_nonneg T) (by norm_num : (0 : ℝ) ≤ 1))
  exact ⟨s,O,positivePowerGrowth T,ψ,v,hs,hO,hObs,hr,hGrowthLe,hRest⟩

end Actual

#print axioms positiveKernel_rankOne_at_discrete_times
#print axioms actualKilled_discrete_rank_one

end PositiveHurstFBM
