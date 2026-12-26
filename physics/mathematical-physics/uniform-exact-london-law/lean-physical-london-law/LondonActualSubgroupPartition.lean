import LondonActualSubgroupReadouts
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 40000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S T I K A B:Type*}[Fintype S][DecidableEq S][Fintype T][DecidableEq T][Fintype I][DecidableEq I]
  [Fintype K][DecidableEq K][Fintype A][DecidableEq A][Fintype B][DecidableEq B]

def londonDefectSelection (home:T→K)(k:K):S⊕T→Prop:=Sum.elim (fun _=>False) (fun t=>home t=k)
instance (home:T→K)(k:K):DecidablePred (londonDefectSelection (S:=S) home k):=fun a=>Classical.propDecidable _

def londonDefectSelectedEquiv (home:T→K)(k:K):{t:T//home t=k}≃Subtype (londonDefectSelection (S:=S) home k):=
  Equiv.ofBijective (fun t=>⟨Sum.inr t.1,t.2⟩) (by
    constructor
    · intro a b h
      exact Subtype.ext (Sum.inr.inj (congrArg Subtype.val h))
    · intro a
      obtain ⟨a,ha⟩:=a
      cases a with
      | inl i=>exact False.elim ha
      | inr t=>exact ⟨⟨t,ha⟩,rfl⟩)

lemma london_kinetic_sub_reindex {L:Type*}[Fintype L][DecidableEq L]
    (e:A≃B)(b:I→E)(Ψ:(L→E)→(L→Fin 2)→ℂ)(f:B→L):
    londonSpinKineticSub μ b Ψ (f ∘ e)=londonSpinKineticSub μ b Ψ f:=by
  unfold londonSpinKineticSub
  congr 1
  apply Finset.sum_congr rfl;intro σ _
  exact e.sum_comp (fun i=>∑j:I,∫q:L→E,‖londonComplexSiteSlope (fun x=>Ψ x σ) q (f i) (b j)‖^2 ∂londonManyMeasure μ L)

lemma london_sums_fiberwise (home:T→K)(F:T→ℝ):
    (∑k:K,∑t:{t:T//home t=k},F t.1)=∑t:T,F t:=by
  calc
    _=∑p:(Σ k:K,{t:T//home t=k}),F p.2.1:=(Fintype.sum_sigma (fun p:(Σ k:K,{t:T//home t=k})=>F p.2.1)).symm
    _=_:=(Equiv.sigmaFiberEquiv home).sum_comp F

/-- Every localized electronic assignment partitions the complete
kinetic integral into the actual singly occupied neutral sites and
all defect fibers, including the exterior. -/
theorem actual_london_defect_kinetic_partition (b:I→E)(home:T→K)(Ψ:((S⊕T)→E)→((S⊕T)→Fin 2)→ℂ):
    londonSpinKineticSub μ b Ψ (id:S⊕T→S⊕T)=
      londonSpinKineticSub μ b Ψ (Sum.inl:S→S⊕T)+∑k:K,londonSpinKineticSub μ b Ψ (Subtype.val:Subtype (londonDefectSelection (S:=S) home k)→S⊕T):=by
  have H(k:K):londonSpinKineticSub μ b Ψ (Subtype.val:Subtype (londonDefectSelection (S:=S) home k)→S⊕T)=
      londonSpinKineticSub μ b Ψ (fun t:{t:T//home t=k}=>Sum.inr t.1):=by
    exact (london_kinetic_sub_reindex μ (londonDefectSelectedEquiv (S:=S) home k) b Ψ Subtype.val).symm
  simp_rw [H]
  unfold londonSpinKineticSub
  simp_rw [Fintype.sum_sum_type,Finset.sum_add_distrib]
  rw [←Finset.mul_sum,Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun k σ=>∑t:{t:T//home t=k},∑j:I,∫q:(S⊕T)→E,‖londonComplexSiteSlope (fun x=>Ψ x σ) q (Sum.inr t.1) (b j)‖^2 ∂londonManyMeasure μ (S⊕T))]
  have H'(σ:(S⊕T)→Fin 2):
      (∑k:K,∑t:{t:T//home t=k},∑j:I,∫q:(S⊕T)→E,‖londonComplexSiteSlope (fun x=>Ψ x σ) q (Sum.inr t.1) (b j)‖^2 ∂londonManyMeasure μ (S⊕T))=
       ∑t:T,∑j:I,∫q:(S⊕T)→E,‖londonComplexSiteSlope (fun x=>Ψ x σ) q (Sum.inr t) (b j)‖^2 ∂londonManyMeasure μ (S⊕T):=london_sums_fiberwise home (fun t=>∑j:I,∫q:(S⊕T)→E,‖londonComplexSiteSlope (fun x=>Ψ x σ) q (Sum.inr t) (b j)‖^2 ∂londonManyMeasure μ (S⊕T))
  simp_rw [H']
  simp only [id_eq]
  ring

lemma london_defect_selected_card (home:T→K)(k:K):
    Fintype.card (Subtype (londonDefectSelection (S:=S) home k))=Fintype.card {t:T//home t=k}:=
  (Fintype.card_congr (londonDefectSelectedEquiv (S:=S) home k)).symm

/-- Exact charge-accounting cardinality, translated to selected
ionic and exterior fibers on the physical wave's full index set. -/
theorem actual_london_selected_defect_count (home:T→Option S):
    (∑i:S,Fintype.card (Subtype (londonDefectSelection (S:=I) home (some i))))+
      Fintype.card (Subtype (londonDefectSelection (S:=I) home none))=Fintype.card T:=by
  have H:(∑k:Option S,Fintype.card {t:T//home t=k})=Fintype.card T:=by
    rw [←Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv home)
  rw [Fintype.sum_option] at H
  simp_rw [london_defect_selected_card]
  exact (add_comm _ _).trans H

#print axioms actual_london_defect_kinetic_partition
#print axioms actual_london_selected_defect_count
end
end LondonLower
