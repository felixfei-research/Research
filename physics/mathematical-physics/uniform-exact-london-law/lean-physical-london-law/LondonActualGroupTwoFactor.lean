import LondonActualPartitionFermionUpper
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S] {G:Type*} [Fintype G] [DecidableEq G]

/-- Exact factorization of two unlike group configuration spaces
and all other independent group factors. Unlike the earlier
two-atom Fubini theorem, group spaces may have different
dimensions. -/
theorem actual_london_dependent_two_group_factor
    {A:G→Type*} [∀k,MeasurableSpace (A k)] (ν:∀k,Measure (A k)) [∀k,SigmaFinite (ν k)]
    (f:(k:G)→A k→ℝ)(hf:∀k,Integrable (f k) (ν k))
    (i j:G)(hij:i≠j)(H:A i×A j→ℝ)(hH:Integrable H ((ν i).prod (ν j))):
    Integrable (fun x:(k:G)→A k=>H (x i,x j)*(∏k∈(Finset.univ.erase i).erase j,f k (x k))) (Measure.pi ν) ∧
    (∫x:(k:G)→A k,H (x i,x j)*(∏k∈(Finset.univ.erase i).erase j,f k (x k)) ∂Measure.pi ν)=
      (∫p:A i×A j,H p ∂(ν i).prod (ν j))*∏k∈(Finset.univ.erase i).erase j,∫z:A k,f k z ∂ν k:=by
  classical
  let U:Type _ := {k:G//k=i∨k=j}
  let V:Type _ := {k:G//¬(k=i∨k=j)}
  let ui:U:=⟨i,Or.inl rfl⟩
  let uj:U:=⟨j,Or.inr rfl⟩
  let eq:=londonTwoAtomLabelEquiv i j hij
  let e:=MeasurableEquiv.piCongrLeft (fun k:U=>A k.1) eq
  let e2:=MeasurableEquiv.piFinTwo (fun k:Fin 2=>A (eq k).1)
  let ePair:=e.symm.trans e2
  let νU:=Measure.pi (fun k:U=>ν k.1)
  let νV:=Measure.pi (fun k:V=>ν k.1)
  let F:=fun x:(k:U)→A k.1=>H (x ui,x uj)
  let B:=fun x:(k:V)→A k.1=>∏k:V,f k.1 (x k)
  have hPres:MeasurePreserving e (Measure.pi (fun k:Fin 2=>ν (eq k).1)) νU:=
    measurePreserving_piCongrLeft (fun k:U=>ν k.1) eq
  have hPres2:MeasurePreserving e2 (Measure.pi (fun k:Fin 2=>ν (eq k).1)) ((ν i).prod (ν j)):=
    measurePreserving_piFinTwo (fun k:Fin 2=>ν (eq k).1)
  have hpPair:MeasurePreserving ePair νU ((ν i).prod (ν j)):=
    hPres2.comp (MeasurePreserving.symm e hPres)
  have hE:∀x:(k:U)→A k.1,ePair x=(x ui,x uj):=by
    intro x
    change e2 (e.symm x)= _
    rw [MeasurableEquiv.piFinTwo_apply]
    change ((e.symm x) 0,(e.symm x) 1)=_
    rfl
  have hFE:F=H ∘ ePair:=by funext x;simp [F,hE]
  have hFI:Integrable F νU:=by rw [hFE];exact hpPair.integrable_comp_of_integrable hH
  have hFN:(∫x,F x ∂νU)=∫p:A i×A j,H p ∂(ν i).prod (ν j):=by rw [hFE];exact hpPair.integral_comp' H
  have hBI:Integrable B νV:=Integrable.fintype_prod_dep (fun k:V=>hf k.1)
  have hBN:(∫x,B x ∂νV)=∏k:V,∫z:A k.1,f k.1 z ∂ν k.1:=integral_fintype_prod_eq_prod (fun k:V=>f k.1)
  let split:=MeasurableEquiv.piEquivPiSubtypeProd A (fun k=>k=i∨k=j)
  have hsplit:MeasurePreserving split (Measure.pi ν) (νU.prod νV):=
    measurePreserving_piEquivPiSubtypeProd ν (fun k=>k=i∨k=j)
  let P:=fun p:((k:U)→A k.1)×((k:V)→A k.1)=>F p.1*B p.2
  have hEq:(fun x:(k:G)→A k=>H (x i,x j)*(∏k∈(Finset.univ.erase i).erase j,f k (x k)))=P ∘ split:=by
    funext x
    unfold P F B
    change H (x i,x j)*(∏k∈(Finset.univ.erase i).erase j,f k (x k))=H (x i,x j)*(∏k:V,f k.1 (x k.1))
    congr 1
    exact Finset.prod_subtype _ (by intro k;simp [Finset.mem_erase];tauto) _
  have hPI:Integrable P (νU.prod νV):=hFI.mul_prod hBI
  refine ⟨hEq ▸ hsplit.integrable_comp_of_integrable hPI,?_⟩
  rw [hEq]
  change (∫x:(k:G)→A k,P (split x) ∂Measure.pi ν)=_
  rw [hsplit.integral_comp' P]
  unfold P
  rw [integral_prod_mul,hFN,hBN]
  congr 1
  symm
  exact Finset.prod_subtype _ (by intro k;simp [Finset.mem_erase];tauto) _

/-- Actual all-atom product with a two-group replacement reduces
strictly to the product measure of the selected physical groups. -/
theorem actual_london_partition_two_group_factor (g:S→G)
    (W:(k:G)→(LondonGroupSites g k→E)→ℝ)
    (hW:∀k,MemLp (W k) 2 (Measure.pi (fun _:LondonGroupSites g k=>μ)))
    (hN:∀k,(∫x:LondonGroupSites g k→E,(W k x)^2 ∂Measure.pi (fun _:LondonGroupSites g k=>μ))=1)
    (i j:G)(hij:i≠j)(H:(LondonGroupSites g i→E)×(LondonGroupSites g j→E)→ℝ)
    (hH:Integrable H ((Measure.pi (fun _:LondonGroupSites g i=>μ)).prod (Measure.pi (fun _:LondonGroupSites g j=>μ)))):
    Integrable (fun x:S→E=>H (londonGroupRestriction g x i,londonGroupRestriction g x j)*
        (∏k∈(Finset.univ.erase i).erase j,(W k (londonGroupRestriction g x k))^2)) (Measure.pi (fun _:S=>μ)) ∧
    (∫x:S→E,H (londonGroupRestriction g x i,londonGroupRestriction g x j)*
        (∏k∈(Finset.univ.erase i).erase j,(W k (londonGroupRestriction g x k))^2) ∂Measure.pi (fun _:S=>μ))=
        ∫p:(LondonGroupSites g i→E)×(LondonGroupSites g j→E),H p
          ∂(Measure.pi (fun _:LondonGroupSites g i=>μ)).prod (Measure.pi (fun _:LondonGroupSites g j=>μ)):=by
  let ν:=fun k:G=>Measure.pi (fun _:LondonGroupSites g k=>μ)
  let F:=fun k:G=>fun x:LondonGroupSites g k→E=>(W k x)^2
  let A:=fun x:(k:G)→LondonGroupSites g k→E=>H (x i,x j)*(∏k∈(Finset.univ.erase i).erase j,F k (x k))
  have H0:=actual_london_dependent_two_group_factor ν F (fun k=>(hW k).integrable_sq) i j hij H hH
  have hp:=actual_london_group_partition_measure μ g
  refine ⟨hp.integrable_comp_of_integrable H0.1,?_⟩
  change (∫x:S→E,A (londonPartitionEquiv g x) ∂Measure.pi (fun _:S=>μ))=_
  rw [hp.integral_comp' A]
  unfold A
  rw [H0.2]
  simp [F,hN,ν]

#print axioms actual_london_dependent_two_group_factor
#print axioms actual_london_partition_two_group_factor
end
end LondonLower
