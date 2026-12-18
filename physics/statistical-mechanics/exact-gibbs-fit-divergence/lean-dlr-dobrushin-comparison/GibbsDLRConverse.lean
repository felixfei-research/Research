import GibbsUpdatedRectangle
import GibbsMultisite
open scoped BigOperators ENNReal
open Set Function Filter MeasureTheory ProbabilityTheory
namespace GibbsFit.Binary

theorem joinBlock_outside (S : Finset ℤ) (w : Outside S) (c : Word S) :
    blockOutside S (joinBlock S (w,c))=w := by
  funext j
  simp [blockOutside,joinBlock,j.property]
theorem joinBlock_inside (S : Finset ℤ) (w : Outside S) (c : Word S) :
    blockInside S (joinBlock S (w,c))=c := by
  funext j
  simp [blockInside,joinBlock,j.property]

theorem ext_configuration_by_block_rectangles (S : Finset ℤ) (μ ν : Measure Configuration)
    (h : ∀ (E : Set (Outside S)), MeasurableSet E → ∀ c : Word S,
      μ ((blockOutside S ⁻¹' E) ∩ blockInside S ⁻¹' {c}) =
        ν ((blockOutside S ⁻¹' E) ∩ blockInside S ⁻¹' {c})) : μ=ν := by
  classical
  apply Measure.ext
  intro A hA
  let E (c : Word S) : Set (Outside S) := (fun w=>joinBlock S (w,c)) ⁻¹' A
  have hE (c : Word S) : MeasurableSet (E c) :=
    ((joinBlock_continuous S).measurable.comp (measurable_id.prodMk measurable_const)) hA
  let G (c : Word S) := (blockOutside S ⁻¹' E c) ∩ blockInside S ⁻¹' {c}
  have hG (c : Word S) : MeasurableSet (G c) :=
    ((blockOutside_measurable S) (hE c)).inter ((blockInside_measurable S) (measurableSet_singleton _))
  have hAG : (⋃ c,G c)=A := by
    ext x
    simp only [mem_iUnion,G,E,mem_inter_iff,mem_preimage,mem_singleton_iff]
    constructor
    · rintro ⟨c,hm,rfl⟩
      rwa [joinBlock_restore] at hm
    · intro hx
      exact ⟨blockInside S x, by simpa [joinBlock_restore] using hx, rfl⟩
  have hdis : Pairwise (Disjoint on G) := by
    intro c d hcd
    refine Set.disjoint_left.mpr (fun x hx hy=> hcd ?_)
    exact (hx.2 : blockInside S x=c).symm.trans (hy.2 : blockInside S x=d)
  rw [← hAG,measure_iUnion hdis hG,measure_iUnion hdis hG]
  exact tsum_congr (fun c=>h (E c) (hE c) c)

theorem multisite_DLR_implies_heatBath (a : ℕ→ℝ) (ha : Summable (fun r=>|a r|)) (ha0 : a 0=0)
    (ν : Measure Configuration) [IsProbabilityMeasure ν] (z : ℤ)
    (h : ∀ᵐ w ∂(ν.map (blockOutside ({z}:Finset ℤ))), ∀ c : Word ({z}:Finset ℤ),
      (blockConditional ({z}:Finset ℤ) ν w {c}).toReal =
        blockBoltzmann a ({z}:Finset ℤ) (joinBlock ({z}:Finset ℤ) (w,fun _=>false)) c) :
    pairHeatBathLaw a z ν=ν := by
  classical
  let S : Finset ℤ := {z}
  let i : S := ⟨z,Finset.mem_singleton_self z⟩
  apply ext_configuration_by_block_rectangles S
  intro E hE c
  change (pairHeatBathLaw a i.val ν) ((blockOutside S ⁻¹' E) ∩ blockInside S ⁻¹' {c}) = _
  rw [blockHeatBath_updated_rectangles a ha ν S i c E hE]
  have hk : Measurable (fun w : Outside S => blockConditional S ν w {c}) :=
    Kernel.measurable_coe _ (measurableSet_singleton c)
  have he := setLIntegral_preimage_condDistrib (μ:=ν)
    (blockOutside_measurable S) (blockInside_measurable S).aemeasurable (measurableSet_singleton c) hE
  change (∫⁻ x in blockOutside S ⁻¹' E,blockConditional S ν (blockOutside S x) {c} ∂ν) = _ at he
  rw [← lintegral_map hk (blockOutside_measurable S),← Measure.restrict_map (blockOutside_measurable S) hE] at he
  rw [← he]
  apply lintegral_congr_ae
  apply (ae_restrict_of_ae h).mono
  intro w hw
  letI : IsProbabilityMeasure (blockConditional S ν w) := by unfold blockConditional; infer_instance
  let q := blockBoltzmann a S (joinBlock S (w,fun _=>false))
  have hq (c : Word S) : (blockConditional S ν w {c}).toReal=q c := hw c
  have hh := actual_gibbsHeatBath_weight_invariant q (blockBoltzmann_pos _ _ _) i c
  apply (ENNReal.toReal_eq_toReal (ENNReal.sum_ne_top.mpr (fun d _ => ENNReal.mul_ne_top
      (finiteConditionalTransition_ne_top a S i w c d) (measure_ne_top _ _))) (measure_ne_top _ _)).mp
  rw [ENNReal.toReal_sum (fun d _ => ENNReal.mul_ne_top
    (finiteConditionalTransition_ne_top a S i w c d) (measure_ne_top _ _))]
  simp_rw [ENNReal.toReal_mul,finiteConditionalTransition_real_eq a ha ha0,hq,mul_comm
    (gibbsHeatBath _ _ _ _)]
  exact hh
#print axioms multisite_DLR_implies_heatBath
end GibbsFit.Binary

