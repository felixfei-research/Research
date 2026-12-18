import MZSingleDatumClosure

open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction ENNReal
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "F2" => HorizonL2 I

theorem datumPrimitive_memLp (T : ℝ) (h : ℝ→E) (hh : LocallyIntegrable h volume) :
    MemLp (primitive h) 2 (HorizonMeasure T) := by
  haveI : IsFiniteMeasure (HorizonMeasure T) := ⟨by simp [HorizonMeasure,Real.volume_Ioc]⟩
  have hcont := locallyIntegrable_continuous_primitive h hh
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image (hcont.norm.continuousOn :
    ContinuousOn (fun s=>‖primitive h s‖) (Icc 0 T))
  apply MemLp.of_bound hcont.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc 0 T) measurableSet_Ioc] with t ht
  exact hC ⟨t,⟨ht.1.le,ht.2⟩,rfl⟩

def datumPrimitiveL2 (T : ℝ) (h : ℝ→E) (hh : LocallyIntegrable h volume) : F2 T :=
  (datumPrimitive_memLp T h hh).toLp (primitive h)

theorem datumPrimitiveL2_ae (T : ℝ) (h : ℝ→E) (hh : LocallyIntegrable h volume) :
    (datumPrimitiveL2 T h hh : ℝ→E)=ᵐ[HorizonMeasure T] primitive h :=
  MemLp.coeFn_toLp _

theorem datumPrimitiveL2_integrates (T : ℝ) (h : ℝ→E) (hh : LocallyIntegrable h volume)
    (t : ℝ) (ht : t∈Icc 0 T) :
    primitive (extendHorizon T (datumPrimitiveL2 T h hh)) t=primitive (primitive h) t :=
  feedback_primitive_eq_on_horizon ht
    ((extendHorizon_ae_local T _).trans (datumPrimitiveL2_ae T h hh))

set_option maxHeartbeats 1400000 in
theorem datumDyson_iff_range
    (L : H →ₗ.[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hL : L.IsClosed) (hPL : (datumObservedOperator L J).IsClosable)
    (U : ℝ→H→L[ℂ] H) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖) (hgen : MZRawDyson.GeneratedBy L U)
    (T : ℝ) (hT : 0<T) (g : H) (hg : J.toContinuousLinearMap.adjoint g=0)
    (h : ℝ→E) (hh : LocallyIntegrable h volume)
    (A : FiniteFeedbackFamily U J T g) (a : Friction) :
    Nonempty (DatumDysonMotion L J U T g h) ↔
      horizonPrimitive T (A.r a)=A.R a (datumPrimitiveL2 T h hh) := by
  constructor
  · rintro ⟨M⟩
    obtain ⟨W,hW,hW0,hWO,hWG⟩ := M.integrated_hidden hL hPL hU hc hgen hT hg hh
    refine finiteFeedbackFamily.range_of_integrated_hidden hT hU.1 hc hU.2.2 hU.2.1
      A a (datumPrimitiveL2 T h hh) W hW hW0 hWO (fun t ht=>?_ )
    rw [datumPrimitiveL2_integrates T h hh t ht]
    exact hWG t ht
  · intro he
    obtain ⟨W,hW,_,hWO,hWG⟩ := finiteFeedbackFamily.integrated_hidden_of_range
      hU.1 hc hU.2.2 hU.2.1 A a (datumPrimitiveL2 T h hh) he
    apply datum_turn_integrated_graph_into_dyson L J hL hPL U hU hc hgen T hT g hg h hh W hW hWO
    intro t ht
    simpa only [datumPrimitiveL2_integrates T h hh t ht] using hWG t ht

#print axioms datumDyson_iff_range
end MZResidue
