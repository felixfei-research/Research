import MZUnrestrictedObservedH4

open Set Filter MeasureTheory
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace MZFeedbackUnrestricted
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "L2" => MeasureTheory.Lp E 2 (volume : Measure ℝ)
abbrev HorizonMeasure (T : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 T)
abbrev HorizonL2 (E : Type*) [NormedAddCommGroup E] (T : ℝ) := MeasureTheory.Lp E 2 (HorizonMeasure T)

def extendHorizon (T : ℝ) (f : HorizonL2 E T) : L2 :=
  ((memLp_indicator_iff_restrict measurableSet_Ioc).2 (Lp.memLp f)).toLp
    ((Ioc (0:ℝ) T).indicator (f : ℝ→E))

def restrictHorizon (T : ℝ) (f : L2) : HorizonL2 E T :=
  ((Lp.memLp f).mono_measure Measure.restrict_le_self).toLp f

theorem extendHorizon_ae (T : ℝ) (f : HorizonL2 E T) :
    (extendHorizon T f : ℝ→E) =ᵐ[volume] (Ioc (0:ℝ) T).indicator f :=
  MemLp.coeFn_toLp _

theorem restrictHorizon_ae (T : ℝ) (f : L2) :
    (restrictHorizon T f : ℝ→E) =ᵐ[HorizonMeasure T] f :=
  MemLp.coeFn_toLp _

theorem extendHorizon_ae_local (T : ℝ) (f : HorizonL2 E T) :
    (extendHorizon T f : ℝ→E) =ᵐ[HorizonMeasure T] f :=
  ((extendHorizon_ae T f).filter_mono (ae_mono Measure.restrict_le_self)).trans
    (indicator_ae_eq_restrict measurableSet_Ioc)

theorem norm_extendHorizon (T : ℝ) (f : HorizonL2 E T) : ‖extendHorizon T f‖=‖f‖ := by
  unfold extendHorizon
  rw [Lp.norm_toLp,eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc,Lp.norm_def]

theorem norm_restrictHorizon (T : ℝ) (f : L2) : ‖restrictHorizon T f‖≤‖f‖ := by
  unfold restrictHorizon
  rw [Lp.norm_toLp,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

theorem restrict_extendHorizon (T : ℝ) (f : HorizonL2 E T) :
    restrictHorizon T (extendHorizon T f)=f := by
  apply Lp.ext
  exact (restrictHorizon_ae T (extendHorizon T f)).trans (extendHorizon_ae_local T f)

theorem extend_restrictHorizon_local (T : ℝ) (f : L2) :
    (extendHorizon T (restrictHorizon T f) : ℝ→E) =ᵐ[HorizonMeasure T] f :=
  (extendHorizon_ae_local T (restrictHorizon T f)).trans (restrictHorizon_ae T f)

def extendHorizonCLM (T : ℝ) : HorizonL2 E T →L[ℂ] L2 := by
  let A : HorizonL2 E T →ₗ[ℂ] L2 := {
    toFun := extendHorizon T
    map_add' := by
      intro f g
      apply Lp.ext
      have he := (ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioc).mp (Lp.coeFn_add f g)
      filter_upwards [he,extendHorizon_ae T (f+g),extendHorizon_ae T f,
        extendHorizon_ae T g,Lp.coeFn_add (extendHorizon T f) (extendHorizon T g)] with t ht h₀ h₁ h₂ h₃
      rw [h₀,h₃,Pi.add_apply,h₁,h₂,ht]
      by_cases h : t∈Ioc (0:ℝ) T <;> simp [h]
    map_smul' := by
      intro a f
      apply Lp.ext
      have he := (ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioc).mp (Lp.coeFn_smul a f)
      filter_upwards [he,extendHorizon_ae T (a • f),extendHorizon_ae T f,
        Lp.coeFn_smul a (extendHorizon T f)] with t ht h₀ h₁ h₂
      simp only [RingHom.id_apply]
      rw [h₀,h₂,Pi.smul_apply,h₁,ht]
      by_cases h : t∈Ioc (0:ℝ) T <;> simp [h]
  }
  exact A.mkContinuous 1 (fun f=>by change ‖extendHorizon T f‖≤1*‖f‖; rw [norm_extendHorizon,one_mul])

def restrictHorizonCLM (T : ℝ) : L2 →L[ℂ] HorizonL2 E T := by
  let A : L2 →ₗ[ℂ] HorizonL2 E T := {
    toFun := restrictHorizon T
    map_add' := by
      intro f g
      apply Lp.ext
      have he := (Lp.coeFn_add f g).filter_mono (ae_mono (Measure.restrict_le_self (s:=Ioc 0 T)))
      filter_upwards [he,restrictHorizon_ae T (f+g),restrictHorizon_ae T f,
        restrictHorizon_ae T g,Lp.coeFn_add (restrictHorizon T f) (restrictHorizon T g)] with t ht h₀ h₁ h₂ h₃
      rw [h₀,h₃,Pi.add_apply,h₁,h₂,ht,Pi.add_apply]
    map_smul' := by
      intro a f
      apply Lp.ext
      have he := (Lp.coeFn_smul a f).filter_mono (ae_mono (Measure.restrict_le_self (s:=Ioc 0 T)))
      filter_upwards [he,restrictHorizon_ae T (a • f),restrictHorizon_ae T f,
        Lp.coeFn_smul a (restrictHorizon T f)] with t ht h₀ h₁ h₂
      simp only [RingHom.id_apply]
      rw [h₀,h₂,Pi.smul_apply,h₁,ht,Pi.smul_apply]
  }
  exact A.mkContinuous 1 (fun f=>by change ‖restrictHorizon T f‖≤1*‖f‖; simpa using norm_restrictHorizon T f)


theorem extendHorizon_causal (T : ℝ) (f : HorizonL2 E T) : Causal (extendHorizon T f) := by
  filter_upwards [extendHorizon_ae T f] with t ht hneg
  rw [ht,indicator_of_notMem (show t∉Ioc (0:ℝ) T from fun hm=>(not_lt_of_ge hneg.le) hm.1)]

def extendHorizonCausal (T : ℝ) : HorizonL2 E T →L[ℂ] CausalSpace E :=
  (extendHorizonCLM T).codRestrict (CausalSpace E) (extendHorizon_causal T)

end MZFeedbackUnrestricted
