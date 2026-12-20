import FBMBridgeResample
import FBMContinuousModification
import FBMBridgeSurvival

/-!
Exact coupling of the original continuous Lamperti observation and the
independent rank-one resampled observation path. The equality in law
retains both full latent endpoints, both observed endpoints, and all
rational interior clocks. The resampled path is justified by the real-time
modification and the actual bump, not pre-supplied bridge path laws.
-/

noncomputable section
set_option maxHeartbeats 700000
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

variable {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (ν : Measure Ω') [IsFiniteMeasure ν]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)

def lampertiModified (H : PositiveHurst) (t : ℝ) (ω : Ω) : ℝ :=
  Real.exp (-H.h*t) * modifiedOriginalProcess μ G b H ⟨Real.exp t,(Real.exp_pos t).le⟩ ω

theorem measurable_lampertiModified (H : PositiveHurst) (t : ℝ) :
    Measurable (lampertiModified μ G b H t) :=
  (measurable_modifiedOriginalProcess μ G b H _).const_mul _

theorem ae_continuous_lampertiModified [IsCountablyGenerated (atTop : Filter (Finset I))]
    (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν) :
    ∀ᵐ ω ∂μ, Continuous (fun t ↦ lampertiModified μ G b H t ω) := by
  filter_upwards [ae_continuous_modifiedOriginalProcess μ ν G b H R] with ω hω
  have hexp : Continuous (fun t : ℝ ↦ (⟨Real.exp t,(Real.exp_pos t).le⟩ : ℝ≥0)) :=
    Real.continuous_exp.subtype_mk _
  exact (by fun_prop : Continuous (fun t : ℝ ↦ Real.exp (-H.h*t))).mul (hω.comp hexp)

theorem ae_lampertiModified_isonormal [IsCountablyGenerated (atTop : Filter (Finset I))]
    (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν) (t : ℝ) :
    lampertiModified μ G b H t =ᵐ[μ] isonormalSample μ G b (aggregateX H t) := by
  let A := latentWhiteRealization μ G b
  let c : ℝ := Real.exp (H.h*t)
  have hk : originalKernel H (Real.exp t) = c • aggregateX H t := by
    rw [originalKernel, if_pos (Real.exp_pos t), Real.log_exp]
    simp only [Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp, c, mul_comm t H.h]
  have ha := modifiedOriginalProcess_ae_eq μ ν G b H R ⟨Real.exp t,(Real.exp_pos t).le⟩
  change modifiedOriginalProcess μ G b H _ =ᵐ[μ] A (originalKernel H (Real.exp t)) at ha
  rw [hk,map_smul] at ha
  filter_upwards [ha, Lp.coeFn_smul c (A (aggregateX H t)),
    ae_isonormalSample μ G b (aggregateX H t)] with ω h1 h2 h3
  change Real.exp (-H.h*t)*modifiedOriginalProcess μ G b H _ ω = isonormalSample μ G b _ ω
  rw [h1,h2,h3]
  change Real.exp (-H.h*t)*(Real.exp (H.h*t)*A (aggregateX H t) ω) = _
  rw [← mul_assoc, ← Real.exp_add]
  simp only [neg_mul, neg_add_cancel, Real.exp_zero, one_mul] <;> rfl

def bridgeResidualPath (H : PositiveHurst) (s : ℝ) (h : WhiteChannels) (ω : Ω) (t : ℝ) : ℝ :=
  lampertiModified μ G b H t ω + (isonormalSample μ G b h ω/‖h‖^2)*bridgeBump s t

def bridgeContinuousShift (H : PositiveHurst) (s : ℝ) (h : WhiteChannels) (ω : Ω × ℝ)
    (t : ℝ) : ℝ :=
  bridgeResidualPath μ G b H s h ω.1 t - (ω.2/‖h‖)*bridgeBump s t

theorem measurable_bridgeResidualPath (H : PositiveHurst) (s : ℝ) (h : WhiteChannels) (t : ℝ) :
    Measurable (fun ω ↦ bridgeResidualPath μ G b H s h ω t) :=
  (measurable_lampertiModified μ G b H t).add
    (((measurable_isonormalSample μ G b h).div_const _).mul_const _)

theorem measurable_bridgeContinuousShift (H : PositiveHurst) (s : ℝ) (h : WhiteChannels) (t : ℝ) :
    Measurable (fun ω ↦ bridgeContinuousShift μ G b H s h ω t) :=
  ((measurable_bridgeResidualPath μ G b H s h t).comp measurable_fst).sub
    ((measurable_snd.div_const _).mul_const _)

theorem ae_continuous_bridgeResidualPath [IsCountablyGenerated (atTop : Filter (Finset I))]
    (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν) (s : ℝ) (h : WhiteChannels) :
    ∀ᵐ ω ∂μ, Continuous (bridgeResidualPath μ G b H s h ω) := by
  filter_upwards [ae_continuous_lampertiModified μ ν G b H R] with ω hω
  exact hω.add (continuous_const.mul (bridgeBump_continuous s))

@[simp] theorem bridgeContinuousShift_at_zero (H : PositiveHurst) (s : ℝ)
    (h : WhiteChannels) (ω : Ω × ℝ) :
    bridgeContinuousShift μ G b H s h ω 0 = lampertiModified μ G b H 0 ω.1 := by
  simp [bridgeContinuousShift,bridgeResidualPath,bridgeBump]

@[simp] theorem bridgeContinuousShift_at_end (H : PositiveHurst) (s : ℝ)
    (h : WhiteChannels) (ω : Ω × ℝ) :
    bridgeContinuousShift μ G b H s h ω s = lampertiModified μ G b H s ω.1 := by
  simp [bridgeContinuousShift,bridgeResidualPath,bridgeBump]

private theorem ae_isonormalSample_rankResidual (h v : WhiteChannels) :
    isonormalSample μ G b (bridgeResidual h v) =ᵐ[μ] fun ω ↦
      isonormalSample μ G b v ω - (bridgeCoeff h v/‖h‖)*isonormalSample μ G b h ω := by
  let A := latentWhiteRealization μ G b
  let c := bridgeCoeff h v/‖h‖
  have hr : bridgeResidual h v = v - c • h := rfl
  have ha : A (bridgeResidual h v) = A v - c • A h := by rw [hr,map_sub,map_smul]
  have he := ae_isonormalSample μ G b (bridgeResidual h v)
  rw [show latentWhiteRealization μ G b (bridgeResidual h v) = A v - c • A h from ha] at he
  filter_upwards [he, Lp.coeFn_sub (A v) (c • A h), Lp.coeFn_smul c (A h),
    (ae_isonormalSample μ G b v).symm, (ae_isonormalSample μ G b h).symm] with ω h1 h2 h3 hv hh
  rw [h1,h2]
  simp only [Pi.sub_apply]
  rw [h3]
  simp only [Pi.smul_apply, smul_eq_mul]
  change latentWhiteRealization μ G b v ω - (bridgeCoeff h v/‖h‖)*latentWhiteRealization μ G b h ω = _
  rw [hv,hh]

private theorem ae_bridgeContinuousShift_resampled [IsCountablyGenerated (atTop : Filter (Finset I))]
    (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν) {s : ℝ} {h : WhiteChannels}
    (hh : h ≠ 0) {t : ℝ} (hobs : ⟪aggregateX H t,h⟫_ℝ = -bridgeBump s t) :
    (fun ω ↦ bridgeContinuousShift μ G b H s h ω t) =ᵐ[bridgeGaussianProduct μ]
      resampledBridge μ G b h (aggregateX H t) := by
  have hF := (measurePreserving_fst (μ := μ) (ν := gaussianReal 0 1)).quasiMeasurePreserving
  have hA := hF.ae_eq_comp (ae_lampertiModified_isonormal μ ν G b H R t)
  have hB := hF.ae_eq_comp (ae_isonormalSample_rankResidual μ G b h (aggregateX H t))
  have hC : bridgeCoeff h (aggregateX H t) = -bridgeBump s t / ‖h‖ := by
    change ⟪h,aggregateX H t⟫_ℝ / ‖h‖ = _
    rw [(real_inner_comm (aggregateX H t) h).trans hobs]
  filter_upwards [hA,hB] with ω h1 h2
  change lampertiModified μ G b H t ω.1 = isonormalSample μ G b (aggregateX H t) ω.1 at h1
  change isonormalSample μ G b (bridgeResidual h (aggregateX H t)) ω.1 =
    isonormalSample μ G b (aggregateX H t) ω.1 -
      (bridgeCoeff h (aggregateX H t)/‖h‖)*isonormalSample μ G b h ω.1 at h2
  unfold bridgeContinuousShift bridgeResidualPath resampledBridge
  rw [h1,h2,hC]
  field_simp [norm_ne_zero_iff.mpr hh] <;> ring

abbrev BridgeEndpointIndex := (Bool × LatentCoordinate) ⊕ Bool
abbrev BridgeWindowIndex (s : ℝ) := BridgeEndpointIndex ⊕ {q : ℚ // (q : ℝ) ∈ Icc (0 : ℝ) s}

def bridgeEndpointClock (s : ℝ) (e : Bool) : ℝ := if e then s else 0

def bridgeWindowVector (H : PositiveHurst) (s : ℝ) : BridgeWindowIndex s → WhiteChannels
  | .inl (.inl (e,i)) => latentVector H (bridgeEndpointClock s e) i
  | .inl (.inr e) => aggregateX H (bridgeEndpointClock s e)
  | .inr q => aggregateX H (q.1 : ℝ)

def bridgeWindowBase (H : PositiveHurst) (s : ℝ) (ω : Ω) : BridgeWindowIndex s → ℝ
  | .inl (.inl (e,i)) => isonormalSample μ G b (latentVector H (bridgeEndpointClock s e) i) ω
  | .inl (.inr e) => lampertiModified μ G b H (bridgeEndpointClock s e) ω
  | .inr q => lampertiModified μ G b H (q.1 : ℝ) ω

def bridgeWindowShift (H : PositiveHurst) (s : ℝ) (h : WhiteChannels) (ω : Ω × ℝ) : BridgeWindowIndex s → ℝ
  | .inl e => bridgeWindowBase μ G b H s ω.1 (.inl e)
  | .inr q => bridgeContinuousShift μ G b H s h ω (q.1 : ℝ)

theorem measurable_bridgeWindowBase (H : PositiveHurst) (s : ℝ) :
    Measurable (bridgeWindowBase μ G b H s) := by
  apply measurable_pi_iff.mpr
  rintro ((⟨e,i⟩ | e) | q)
  · exact measurable_isonormalSample μ G b _
  · exact measurable_lampertiModified μ G b H _
  · exact measurable_lampertiModified μ G b H _

theorem measurable_bridgeWindowShift (H : PositiveHurst) (s : ℝ) (h : WhiteChannels) :
    Measurable (bridgeWindowShift μ G b H s h) := by
  apply measurable_pi_iff.mpr
  rintro (e | q)
  · exact (measurable_pi_iff.mp (measurable_bridgeWindowBase μ G b H s) (.inl e)).comp measurable_fst
  · exact measurable_bridgeContinuousShift μ G b H s h _

theorem bridgeWindowShift_law [IsCountablyGenerated (atTop : Filter (Finset I))]
    (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν) {s : ℝ} (hs : 0 < s)
    {h : WhiteChannels} (hh : h ≠ 0)
    (hend : ∀ i, ⟪latentVector H 0 i,h⟫_ℝ = 0 ∧ ⟪latentVector H s i,h⟫_ℝ = 0)
    (hobs : ∀ t ∈ Icc (0 : ℝ) s, ⟪aggregateX H t,h⟫_ℝ = -bridgeBump s t) :
    (bridgeGaussianProduct μ).map (bridgeWindowShift μ G b H s h) =
      μ.map (bridgeWindowBase μ G b H s) := by
  have hbase (j : BridgeWindowIndex s) :
      (fun ω ↦ bridgeWindowBase μ G b H s ω j) =ᵐ[μ]
        isonormalSample μ G b (bridgeWindowVector H s j) := by
    rcases j with (⟨e,i⟩ | e) | q
    · exact EventuallyEq.rfl
    · exact ae_lampertiModified_isonormal μ ν G b H R _
    · exact ae_lampertiModified_isonormal μ ν G b H R _
  have hshift (j : BridgeWindowIndex s) :
      (fun ω ↦ bridgeWindowShift μ G b H s h ω j) =ᵐ[bridgeGaussianProduct μ]
        resampledBridge μ G b h (bridgeWindowVector H s j) := by
    rcases j with (⟨e,i⟩ | e) | q
    · have hi : ⟪latentVector H (bridgeEndpointClock s e) i,h⟫_ℝ = 0 := by
        cases e
        · exact (hend i).1
        · exact (hend i).2
      exact EventuallyEq.of_eq (funext fun ω ↦ (resampledBridge_invisible μ G b h _ hi ω).symm)
    · cases e
      · have he := ae_bridgeContinuousShift_resampled μ ν G b H R hh (hobs 0 ⟨le_rfl,hs.le⟩)
        simpa only [bridgeWindowShift,bridgeWindowBase,bridgeWindowVector,bridgeEndpointClock,
          Bool.false_eq_true,if_false,bridgeContinuousShift_at_zero] using he
      · have he := ae_bridgeContinuousShift_resampled μ ν G b H R hh (hobs s ⟨hs.le,le_rfl⟩)
        simpa only [bridgeWindowShift,bridgeWindowBase,bridgeWindowVector,bridgeEndpointClock,
          if_true,bridgeContinuousShift_at_end] using he
    · exact ae_bridgeContinuousShift_resampled μ ν G b H R hh (hobs _ q.2)
  have hb' := (ae_all_iff.mpr hbase).mono (fun ω hw ↦ funext hw)
  have hs' := (ae_all_iff.mpr hshift).mono (fun ω hw ↦ funext hw)
  calc
    _ = (bridgeGaussianProduct μ).map (fun ω j ↦ resampledBridge μ G b h (bridgeWindowVector H s j) ω) :=
      Measure.map_congr hs'
    _ = μ.map (fun ω j ↦ isonormalSample μ G b (bridgeWindowVector H s j) ω) :=
      resampledBridge_joint_law μ G b h hh _
    _ = _ := (Measure.map_congr hb').symm

#print axioms ae_lampertiModified_isonormal
#print axioms bridgeWindowShift_law

end PositiveHurstFBM
