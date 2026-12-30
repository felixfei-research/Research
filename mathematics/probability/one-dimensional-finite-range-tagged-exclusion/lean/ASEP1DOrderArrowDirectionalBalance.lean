import ASEP1DOrderArrowBranchReindex
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem orderArrowGain_sum_balance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (R z:ℤ) (hR:3*|z|≤R)
    (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    (∑u∈Finset.Icc (-R) R,∫η in orderArrowGateSet u z,F (orderArrowUpdate η u z) ∂palmMeasure ρ hρ hρ1)=
      ∑v∈Finset.Icc (-R+z) (R+z),∫η in orderArrowGateSet v (-z),F η ∂palmMeasure ρ hρ hρ1:=by
  let μ:=palmMeasure ρ hρ hρ1
  have hI:Integrable F μ:=Integrable.of_bound hF.stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall fun η=>by rw [Real.norm_eq_abs];exact hC _)
  simp_rw [orderArrowGate_gainIntegral ρ hρ hρ1 _ z F hF C hC,orderArrowGate_splitIntegral ρ hρ hρ1 _ (-z) F hI]
  let G:=fun y:ℤ×ℤ=>∫η in orderArrowBranch y.1 (-z) y.2,F η ∂μ
  have hG:∀u d,¬(orderArrowBranch u (-z) d).Nonempty→G (u,d)=0:=by
    intro u d hn
    have he:orderArrowBranch u (-z) d=∅:=Set.not_nonempty_iff_eq_empty.mp hn
    unfold G;rw [he,Measure.restrict_empty,integral_zero_measure]
  have hG':∀u d,¬(orderArrowBranch u z d).Nonempty→G (u+z-d,-d)=0:=by
    intro u d hn
    apply hG
    intro H
    have H':=orderArrowBranch_reverse_nonempty (u+z-d) (-z) (-d) H
    simp only [show u+z-d+ -z- -d=u by omega,neg_neg] at H'
    exact hn H'
  change (∑u∈Finset.Icc (-R) R,∑d∈orderShiftRange z,G (u+z-d,-d))=
    ∑v∈Finset.Icc (-R+z) (R+z),∑d∈orderShiftRange (-z),G (v,d)
  rw [orderArrowIndex_sum _ _ (fun x=>G (x.1+z-x.2,-x.2)) hG',orderArrowIndex_sum _ _ G hG]
  exact orderArrowIndex_reindex R z hR G
theorem orderArrowGate_integral_indicator (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (u z:ℤ) (F:(ℤ→Bool)→ℝ):
    (∫η in orderArrowGateSet u z,F η ∂palmMeasure ρ hρ hρ1)=
      ∫η,orderArrowGateReal u z η*F η ∂palmMeasure ρ hρ hρ1:=by
  rw [←integral_indicator (orderArrowGate_measurable u z)]
  congr 1;funext η;unfold orderArrowGateReal
  by_cases h:η∈orderArrowGateSet u z <;> simp [h]
theorem orderArrowGate_reverse_difference (u z:ℤ) (η:ℤ→Bool):
    orderArrowGateReal (u+z) (-z) η-orderArrowGateReal u z η=
      (occupationInt (palmOccupation η) (u+z):ℝ)-(occupationInt (palmOccupation η) u:ℝ):=by
  unfold orderArrowGateReal orderArrowGateSet occupationInt
  simp only [Set.mem_setOf_eq,add_neg_cancel_right]
  by_cases h1:palmOccupation η u=true <;> by_cases h2:palmOccupation η (u+z)=true <;> simp_all
theorem orderArrowDirectionalBoundary (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (R z:ℤ) (hR:3*|z|≤R)
    (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    (∑u∈Finset.Icc (-R) R,∫η in orderArrowGateSet u z,F (orderArrowUpdate η u z) ∂palmMeasure ρ hρ hρ1)-
      (∑u∈Finset.Icc (-R) R,∫η in orderArrowGateSet u z,F η ∂palmMeasure ρ hρ hρ1)=
      (∑v∈Finset.Icc (-R+z) (R+z),∫η,(occupationInt (palmOccupation η) v:ℝ)*F η ∂palmMeasure ρ hρ hρ1)-
      (∑u∈Finset.Icc (-R) R,∫η,(occupationInt (palmOccupation η) u:ℝ)*F η ∂palmMeasure ρ hρ hρ1):=by
  rw [orderArrowGain_sum_balance ρ hρ hρ1 R z hR F hF C hC]
  let μ:=palmMeasure ρ hρ hρ1
  let I:=Finset.Icc (-R) R
  let J:=Finset.Icc (-R+z) (R+z)
  let e:=intTranslate z
  have hJ:I.map e.toEmbedding=J:=by
    ext x
    constructor
    · intro hx;obtain ⟨u,hu,hux⟩:=Finset.mem_map.mp hx
      change z+u=x at hux
      unfold I J at *;rw [Finset.mem_Icc] at hu ⊢;omega
    · intro hx
      apply Finset.mem_map.mpr
      refine ⟨x-z,?_,?_⟩
      · unfold I J at *;rw [Finset.mem_Icc] at hx ⊢;omega
      · change z+(x-z)=x;omega
  change (∑v∈J,∫η in orderArrowGateSet v (-z),F η ∂μ)-
      (∑u∈I,∫η in orderArrowGateSet u z,F η ∂μ)=
      (∑v∈J,∫η,(occupationInt (palmOccupation η) v:ℝ)*F η ∂μ)-
      (∑u∈I,∫η,(occupationInt (palmOccupation η) u:ℝ)*F η ∂μ)
  rw [←hJ,Finset.sum_map,Finset.sum_map,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro u _
  have hf (v z:ℤ):Integrable (fun η=>orderArrowGateReal v z η*F η) μ:=by
    apply Integrable.of_bound ((Measurable.ite (orderArrowGate_measurable v z) measurable_const measurable_const).mul hF).stronglyMeasurable.aestronglyMeasurable C
    apply Eventually.of_forall;intro η
    rw [Real.norm_eq_abs]
    split_ifs
    · simpa using hC η
    · have hc:0≤C:=(abs_nonneg _).trans (hC η)
      simpa using hc
  have hg (v:ℤ):Integrable (fun η=>(occupationInt (palmOccupation η) v:ℝ)*F η) μ:=by
    have hm:Measurable (fun η=>(occupationInt (palmOccupation η) v:ℝ)):=by
      unfold occupationInt
      exact (Measurable.of_discrete : Measurable (fun n:ℤ=>(n:ℝ))).comp ((Measurable.of_discrete : Measurable (fun b:Bool=>if b then (1:ℤ) else 0)).comp (palmOccupation_eval_measurable v))
    apply Integrable.of_bound (hm.mul hF).stronglyMeasurable.aestronglyMeasurable C
    apply Eventually.of_forall;intro η;rw [Real.norm_eq_abs];unfold occupationInt
    split_ifs
    · simpa using hC η
    · have hc:0≤C:=(abs_nonneg _).trans (hC η)
      simpa using hc
  change (∫η in orderArrowGateSet (z+u) (-z),F η ∂μ)-(∫η in orderArrowGateSet u z,F η ∂μ)=_
  rw [show z+u=u+z by omega,orderArrowGate_integral_indicator ρ hρ hρ1,orderArrowGate_integral_indicator ρ hρ hρ1,←integral_sub (hf _ _) (hf _ _)]
  change (∫η,orderArrowGateReal (u+z) (-z) η*F η-orderArrowGateReal u z η*F η ∂μ)=
    (∫η,(occupationInt (palmOccupation η) (z+u):ℝ)*F η ∂μ)-(∫η,(occupationInt (palmOccupation η) u:ℝ)*F η ∂μ)
  rw [show z+u=u+z by omega,←integral_sub (hg _) (hg _)]
  apply integral_congr_ae;apply Eventually.of_forall;intro η
  dsimp only
  rw [←sub_mul,orderArrowGate_reverse_difference,sub_mul]
#print axioms orderArrowGain_sum_balance
#print axioms orderArrowGate_integral_indicator
#print axioms orderArrowGate_reverse_difference
#print axioms orderArrowDirectionalBoundary
end
end ASEP1D
