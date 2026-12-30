import ASEP1DActualRankWeakEndpoints
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
abbrev LineArrowProduct (S:Finset ℤ):= (S×ℤ) × (ℤ→Bool)
def lineArrowProductMeasure (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ):Measure (LineArrowProduct S):=
  Measure.count.prod (palmMeasure ρ hρ hρ1)
def orderArrowProductShift (S:Finset ℤ) (j:ℤ) (q:LineArrowProduct S):LineArrowProduct S:=
  ((q.1.1,q.1.2-orderPosition q.2 j),orderReroot q.2 j)
theorem orderArrowProductShift_measurable (S:Finset ℤ) (j:ℤ):Measurable (orderArrowProductShift S j):=by
  have h1:Measurable (fun q:LineArrowProduct S=>q.1.1):=measurable_fst.comp measurable_fst
  have h2:Measurable (fun q:LineArrowProduct S=>q.1.2-orderPosition q.2 j):=(measurable_snd.comp measurable_fst).sub ((orderPosition_measurable j).comp measurable_snd)
  have h3:Measurable (fun q:LineArrowProduct S=>orderReroot q.2 j):=orderReroot_variable_measurable (fun q:LineArrowProduct S=>q.2) (fun _=>j) measurable_snd measurable_const
  exact (h1.prodMk h2).prodMk h3
theorem orderArrowProductShift_preserving (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (j:ℤ):
    MeasurePreserving (orderArrowProductShift S j) (lineArrowProductMeasure ρ hρ hρ1 S) (lineArrowProductMeasure ρ hρ hρ1 S):=by
  let μ:=palmMeasure ρ hρ hρ1
  let ν:=lineArrowProductMeasure ρ hρ hρ1 S
  have hM:=orderArrowProductShift_measurable S j
  refine ⟨hM,?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hM]
  change (∫⁻q,f (orderArrowProductShift S j q)∂Measure.count.prod μ)=∫⁻q,f q∂Measure.count.prod μ
  change (∫⁻q,(f ∘ orderArrowProductShift S j) q∂Measure.count.prod μ)=∫⁻q,f q∂Measure.count.prod μ
  rw [lintegral_prod_symm _ (hf.comp hM).aemeasurable,lintegral_prod_symm _ hf.aemeasurable]
  simp only [Function.comp_apply]
  simp_rw [lintegral_count]
  let g:=fun η=>∑'e:S×ℤ,f (e,η)
  have hg:Measurable g:=Measurable.ennreal_tsum fun e=>hf.comp (measurable_const.prodMk measurable_id)
  have E(η:ℤ→Bool):(∑'e:S×ℤ,f (orderArrowProductShift S j (e,η)))=g (orderReroot η j):=by
    let e:(S×ℤ)≃(S×ℤ):={toFun:=fun q=>(q.1,q.2-orderPosition η j),invFun:=fun q=>(q.1,q.2+orderPosition η j),left_inv:=by rintro ⟨x,u⟩;simp,right_inv:=by rintro ⟨x,u⟩;simp}
    exact e.tsum_eq (fun q=>f (q,orderReroot η j))
  simp_rw [E]
  exact (orderRerootMP ρ hρ hρ1 j).lintegral_comp hg
#print axioms orderArrowProductShift_measurable
#print axioms orderArrowProductShift_preserving
end
end ASEP1D
