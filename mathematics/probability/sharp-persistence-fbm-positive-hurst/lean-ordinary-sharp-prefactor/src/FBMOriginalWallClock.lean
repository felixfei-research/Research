import FBMKilledTransition
import Mathlib.Topology.Instances.Real.Lemmas

/-!
Exact continuous original unit-wall event, including t=0, split into
the whole unshifted early history and the future log-clock window
after subtracting the decaying deterministic unit wall.
-/

noncomputable section
set_option maxHeartbeats 750000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

abbrev EarlyWallClock := {q : ℚ // (q : ℝ) ≤ 0}

def nonnegativeOriginalClock (r : ℝ) : ℝ≥0 := ⟨max r 0,le_max_right _ _⟩

theorem continuous_nonnegativeOriginalClock : Continuous nonnegativeOriginalClock :=
  (continuous_id.max continuous_const).subtype_mk _

def earlyStateWall (H : PositiveHurst) (O : LatentSampleSpace → ℝ) :
    Set (MarkovPastIndex EarlyWallClock → ℝ) :=
  {x | ∀ q : EarlyWallClock, O (fun i ↦ x (.inr q,i)) ≤ Real.exp (-H.h*(q.1 : ℝ))}

theorem measurableSet_earlyStateWall (H : PositiveHurst) {O : LatentSampleSpace → ℝ}
    (hO : Measurable O) : MeasurableSet (earlyStateWall H O) := by
  have he : earlyStateWall H O =
      ⋂ q : EarlyWallClock, {x | O (fun i ↦ x (.inr q,i)) ≤ Real.exp (-H.h*(q.1 : ℝ))} := by
    ext x
    simp only [earlyStateWall,Set.mem_setOf_eq,Set.mem_iInter]
  rw [he]
  apply MeasurableSet.iInter
  intro q
  exact measurableSet_le (hO.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _))
    measurable_const

theorem early_rational_wall_iff {H : PositiveHurst} {X : ℝ → ℝ} (hX : Continuous X) :
    (∀ q : EarlyWallClock, X (q.1 : ℝ) ≤ Real.exp (-H.h*(q.1 : ℝ))) ↔
      ∀ u ≤ 0, X u ≤ Real.exp (-H.h*u) := by
  constructor
  · intro h u hu
    obtain ⟨q,_,hbelow,hq⟩ := Real.exists_seq_rat_strictMono_tendsto u
    have hE : Continuous (fun t : ℝ ↦ Real.exp (-H.h*t)) := by fun_prop
    exact le_of_tendsto_of_tendsto' (hX.continuousAt.tendsto.comp hq) (hE.continuousAt.tendsto.comp hq)
      (fun n ↦ h ⟨q n,(hbelow n).le.trans hu⟩)
  · exact fun h q ↦ h q q.property

variable {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ω') [IsFiniteMeasure ν]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
variable [IsCountablyGenerated (atTop : Filter (Finset I))]

def actualEarlyWall (H : PositiveHurst) : Set Ω :=
  {ω | ∀ q : EarlyWallClock, lampertiModified μ G b H q ω ≤ Real.exp (-H.h*(q.1 : ℝ))}

theorem measurableSet_actualEarlyWall (H : PositiveHurst) :
    MeasurableSet (actualEarlyWall μ G b H) := by
  have he : actualEarlyWall μ G b H =
      ⋂ q : EarlyWallClock, {ω | lampertiModified μ G b H q ω ≤ Real.exp (-H.h*(q.1 : ℝ))} := by
    ext ω
    simp only [actualEarlyWall,Set.mem_setOf_eq,Set.mem_iInter]
  rw [he]
  exact MeasurableSet.iInter (fun q ↦ measurableSet_le (measurable_lampertiModified μ G b H q)
    measurable_const)

theorem ae_actualEarlyWall_state_test (H : PositiveHurst) {O : LatentSampleSpace → ℝ}
    (hObs : ∀ t, lampertiModified μ G b H t =ᵐ[μ] O ∘ sampledLatentCoordinates μ G b H t) :
    (actualEarlyWall μ G b H : Set Ω) =ᵐ[μ]
      (trueMarkovPast μ G b H 0 (fun q : EarlyWallClock ↦ (q.1 : ℝ)) ⁻¹' earlyStateWall H O : Set Ω) := by
  have h (q : EarlyWallClock) := hObs (q.1 : ℝ)
  filter_upwards [ae_all_iff.mpr h] with ω hω
  apply propext
  change (∀ q : EarlyWallClock, lampertiModified μ G b H q ω ≤ Real.exp (-H.h*(q.1 : ℝ))) ↔
    (∀ q : EarlyWallClock,
      O (sampledLatentCoordinates μ G b H q ω) ≤ Real.exp (-H.h*(q.1 : ℝ)))
  exact forall_congr' fun q ↦ by rw [hω q]; rfl

def actualOriginalUnitWall (H : PositiveHurst) (s : ℝ) : Set Ω :=
  {ω | wallCheck 0 (Real.exp s) 1
    (fun r ↦ modifiedOriginalProcess μ G b H (nonnegativeOriginalClock r) ω)}

theorem measurableSet_actualOriginalUnitWall (H : PositiveHurst) (s : ℝ) :
    MeasurableSet (actualOriginalUnitWall μ G b H s) :=
  measurable_wallCheck _ _ _ _ (fun r ↦ measurable_modifiedOriginalProcess μ G b H _)

def unitWallShiftedObservation (H : PositiveHurst) (u : ℝ) (ω : Ω) : ℝ :=
  lampertiModified μ G b H u ω - Real.exp (-H.h*u)

def actualLateUnitShiftedWall (H : PositiveHurst) (s : ℝ) : Set Ω :=
  {ω | unitWallShiftedObservation μ G b H 0 ω < 0 ∧
    unitWallShiftedObservation μ G b H s ω < 0 ∧
    ∀ q : WallLocalRat s, unitWallShiftedObservation μ G b H q ω ≤ 0}

theorem ae_unitWallShiftedObservation_ne_zero (H : PositiveHurst)
    (R : ContinuousOrdinaryFBM H ν) (u : ℝ) :
    ∀ᵐ ω ∂μ, unitWallShiftedObservation μ G b H u ω ≠ 0 := by
  let c := Real.exp (-H.h*u)
  have h := congrArg (fun m : Measure ℝ ↦ m ({c} : Set ℝ))
    (lampertiModified_standard_normal μ G b ν H R u)
  change (μ.map (lampertiModified μ G b H u)) {c} = gaussianReal 0 1 {c} at h
  rw [Measure.map_apply (measurable_lampertiModified μ G b H u) (measurableSet_singleton c)] at h
  letI := noAtoms_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hSet : {ω | ¬ unitWallShiftedObservation μ G b H u ω ≠ 0} =
      lampertiModified μ G b H u ⁻¹' ({c} : Set ℝ) := by
    ext ω
    change (¬ (lampertiModified μ G b H u ω-c ≠ 0)) ↔ lampertiModified μ G b H u ω ∈ ({c} : Set ℝ)
    simp only [not_not,sub_eq_zero,Set.mem_singleton_iff]
  rw [ae_iff,hSet]
  simpa only [measure_singleton] using h

theorem ae_modified_original_initial_zero (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν) :
    modifiedOriginalProcess μ G b H 0 =ᵐ[μ] fun _ ↦ 0 := by
  have h := modifiedOriginalProcess_ae_eq μ ν G b H R (0 : ℝ≥0)
  have hz : originalProcess μ G b H ((0 : ℝ≥0) : ℝ) = 0 := by
    simp [originalProcess,originalKernel]
  rw [hz] at h
  exact h.trans (Lp.coeFn_zero ℝ 2 μ)

theorem logClock_unit_le_iff (H : PositiveHurst) (u : ℝ) (ω : Ω) :
    lampertiModified μ G b H u ω ≤ Real.exp (-H.h*u) ↔
      modifiedOriginalProcess μ G b H (nonnegativeOriginalClock (Real.exp u)) ω ≤ 1 := by
  have he : nonnegativeOriginalClock (Real.exp u) = ⟨Real.exp u,(Real.exp_pos u).le⟩ :=
    Subtype.ext (max_eq_left (Real.exp_pos u).le)
  rw [he]
  unfold lampertiModified
  simpa only [mul_one] using (mul_le_mul_left (Real.exp_pos (-H.h*u)) : 
    Real.exp (-H.h*u) * modifiedOriginalProcess μ G b H ⟨Real.exp u,(Real.exp_pos u).le⟩ ω ≤
      Real.exp (-H.h*u)*1 ↔ _)

theorem ae_actual_original_unitWall_splits (H : PositiveHurst)
    (R : ContinuousOrdinaryFBM H ν) {s : ℝ} (hs : 0 ≤ s) :
    (actualOriginalUnitWall μ G b H s : Set Ω) =ᵐ[μ]
      (actualEarlyWall μ G b H ∩ actualLateUnitShiftedWall μ G b H s : Set Ω) := by
  filter_upwards [ae_continuous_modifiedOriginalProcess μ ν G b H R,
    ae_continuous_lampertiModified μ ν G b H R,ae_modified_original_initial_zero μ ν G b H R,
    ae_unitWallShiftedObservation_ne_zero μ ν G b H R 0,ae_unitWallShiftedObservation_ne_zero μ ν G b H R s]
    with ω hOrig hLog hZero hNZ hNZs
  apply propext
  let P (r : ℝ) := modifiedOriginalProcess μ G b H (nonnegativeOriginalClock r) ω
  let X (u : ℝ) := lampertiModified μ G b H u ω
  let Y (u : ℝ) := unitWallShiftedObservation μ G b H u ω
  have hP : Continuous P := hOrig.comp continuous_nonnegativeOriginalClock
  have hY : Continuous Y := hLog.sub (by fun_prop)
  have hOriginal := wallCheck_iff_all (Real.exp_pos s).le hP.continuousOn (c := 1)
  have hFuture := wallCheck_iff_all hs hY.continuousOn (c := 0)
  have hStart : P 0 = 0 := by
    have he : nonnegativeOriginalClock 0 = (0 : ℝ≥0) := Subtype.ext (by simp [nonnegativeOriginalClock])
    change modifiedOriginalProcess μ G b H (nonnegativeOriginalClock 0) ω = 0
    rw [he]
    exact hZero
  have hPast : (∀ q : EarlyWallClock, X q ≤ Real.exp (-H.h*(q.1 : ℝ))) ↔
      ∀ u ≤ 0, X u ≤ Real.exp (-H.h*u) := early_rational_wall_iff hLog
  have hOneAll (u : ℝ) :
      X u ≤ Real.exp (-H.h*u) ↔ P (Real.exp u) ≤ 1 :=
    logClock_unit_le_iff μ G b H u ω
  change wallCheck 0 (Real.exp s) 1 P ↔
      (∀ q : EarlyWallClock, X q ≤ Real.exp (-H.h*(q.1 : ℝ))) ∧
      (Y 0 < 0 ∧ Y s < 0 ∧ ∀ q : WallLocalRat s, Y q ≤ 0)
  rw [hOriginal,hPast]
  constructor
  · intro h
    have hBound (u : ℝ) (hu : u ≤ s) : X u ≤ Real.exp (-H.h*u) :=
      (hOneAll u).mpr (h (Real.exp u) ⟨(Real.exp_pos u).le,Real.exp_le_exp.mpr hu⟩)
    have hShift (u : ℝ) (hu : u ≤ s) : Y u ≤ 0 := sub_nonpos.mpr (hBound u hu)
    exact ⟨fun u hu ↦ hBound u (hu.trans hs),
      lt_of_le_of_ne (hShift 0 hs) hNZ,lt_of_le_of_ne (hShift s le_rfl) hNZs,
      fun q ↦ hShift q q.property.2⟩
  · rintro ⟨hEarly,h0,hS,hQ⟩ r hr
    by_cases hr0 : r = 0
    · simpa only [hr0,hStart] using (zero_le_one : (0 : ℝ) ≤ 1)
    have hrp : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
    let u := Real.log r
    have hex : Real.exp u = r := Real.exp_log hrp
    have hus : u ≤ s := by
      rw [← Real.log_exp s]
      exact Real.log_le_log hrp hr.2
    have hAfter : ∀ v ∈ Icc (0 : ℝ) s, Y v ≤ 0 :=
      hFuture.mp ⟨h0.le,hS.le,fun q hq ↦ hQ ⟨q,hq⟩⟩
    have hX : X u ≤ Real.exp (-H.h*u) := by
      by_cases hu : u ≤ 0
      · exact hEarly u hu
      · exact sub_nonpos.mp (hAfter u ⟨(lt_of_not_ge hu).le,hus⟩)
    simpa only [hex] using (hOneAll u).mp hX

#print axioms ae_actualEarlyWall_state_test
#print axioms ae_actual_original_unitWall_splits

end PositiveHurstFBM
