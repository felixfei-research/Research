import MembranePaths
import Mathlib.MeasureTheory.Function.FactorsThrough
open MeasureTheory ProbabilityTheory Filter Set
namespace MembraneLaw

theorem actual_membrane_no_completed_driver_sigma
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W X : Ω→CartesianPath) (hW : Measurable W) (hX : Measurable X)
    (F : PhysicalMembraneCouplings (μ.map (fun ω => (W ω,X ω))))
    {t : ℝ} (ht : 0<t) :
    ¬ AEMeasurable (fun ω => segment t (X ω)) (μ.trim hW.comap_le) := by
  let P := μ.map (fun ω => (W ω,X ω))
  haveI : IsProbabilityMeasure P := Measure.isProbabilityMeasure_map (hW.prodMk hX).aemeasurable
  intro hσ
  let Y ω := segment t (X ω)
  obtain ⟨f,hf,heq⟩ := hσ.measurable_mk.exists_eq_measurable_comp
  have hY : Y=ᵐ[μ] f ∘ W := by
    have h := ae_eq_of_ae_eq_trim hσ.ae_eq_mk
    exact h.trans (Filter.EventuallyEq.of_eq heq)
  have hfst : P.fst=μ.map W :=
    Measure.fst_map_prodMk hX
  have hn := actual_membrane_not_driver_function (segmentJoint t P)
    (actual_membrane_couplings_to_segments P F ht)
  apply hn
  refine ⟨f,hf,?_⟩
  have hs : Measurable (fun x : CartesianPath×CartesianPath => (x.1,segment t x.2)) :=
    measurable_fst.prodMk ((measurable_segment t).comp measurable_snd)
  have ha : Measurable (fun w : CartesianPath => (w,f w)) := measurable_id.prodMk hf
  rw [Measure.compProd_deterministic hf,segmentJoint_preserves_driver,hfst,segmentJoint,
    Measure.map_map ha hW]
  change Measure.map (fun x : CartesianPath×CartesianPath => (x.1,segment t x.2))
    (μ.map (fun ω => (W ω,X ω))) = _
  rw [Measure.map_map hs (hW.prodMk hX)]
  apply Measure.map_congr
  filter_upwards [hY] with ω hω
  exact Prod.ext rfl hω

end MembraneLaw
