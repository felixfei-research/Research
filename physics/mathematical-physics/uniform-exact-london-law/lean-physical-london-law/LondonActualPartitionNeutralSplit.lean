import LondonActualPartitionGroupForm
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S] {G:Type*} [Fintype G] [DecidableEq G] {I:Type*} [Fintype I]

def londonCrossNeutralPotential (g:S→G)(y x:S→E):ℝ:=
    (1/2:ℝ)*(∑i:S,∑j∈(Finset.univ.erase i).filter (fun j=>g i≠g j),
      londonNeutralPairPotential (y j-y i) (x i) (x j))

lemma london_fiber_inner_sum (g:S→G)(f:S→S→ℝ)(i:S):
    (∑j∈(Finset.univ.erase i).filter (fun j=>g i=g j),f i j)=
      ∑j∈(Finset.univ:Finset (LondonGroupSites g (g i))).erase ⟨i,rfl⟩,f i j.1:=by
  let k:=g i
  have hMap:(∑j∈(Finset.univ.erase i).filter (fun j=>g i=g j),f i j)=
      ∑j:LondonGroupSites g k,if j.1=i then 0 else f i j.1:=by
    calc
      _=∑j∈Finset.univ.filter (fun j=>g j=k),if j=i then (0:ℝ) else f i j:=by
        simp_rw [Finset.sum_filter]
        rw [←Finset.sum_erase_add Finset.univ (fun j=>if g j=k then (if j=i then (0:ℝ) else f i j) else 0) (Finset.mem_univ i)]
        simp only [if_pos rfl,if_true,ite_self,add_zero]
        apply Finset.sum_congr rfl
        intro j hj
        have H:j≠i:=(Finset.mem_erase.mp hj).1
        by_cases H1:g j=k
        · simp [k,H1,H,eq_comm]
        · have H2:g i≠g j:=Ne.symm H1
          simp [k,H1,H2,H]
      _=_:=Finset.sum_subtype _ (fun j=>by simp [k]) _
  rw [hMap]
  rw [←Finset.sum_erase_add Finset.univ (fun j:LondonGroupSites g k=>if j.1=i then (0:ℝ) else f i j.1) (Finset.mem_univ ⟨i,rfl⟩)]
  simp only [if_true,add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have H:j.1≠i:=fun H=>(Finset.mem_erase.mp hj).1 (Subtype.ext H)
  rw [if_neg H]

/-- Exact physical within/cross neutral split on arbitrary
partitions, counting each unordered pair once. The within-group
terms are exactly the Coulomb neutral potentials on the actual
group restriction, not an independent archive identity. -/
theorem actual_london_partition_neutral_split (g:S→G)(y x:S→E):
    londonFullNeutralPotential y x=
      (∑k:G,londonFullNeutralPotential (londonGroupRestriction g y k) (londonGroupRestriction g x k))+
      londonCrossNeutralPotential g y x:=by
  let f:=fun i j:S=>londonNeutralPairPotential (y j-y i) (x i) (x j)
  have H:∀i:S,(∑j∈Finset.univ.erase i,f i j)=
      (∑j∈(Finset.univ.erase i).filter (fun j=>g i=g j),f i j)+
      (∑j∈(Finset.univ.erase i).filter (fun j=>g i≠g j),f i j):=by
    intro i; exact (Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (fun j=>g i=g j) (f i)).symm
  have hW:(∑i:S,∑j∈(Finset.univ.erase i).filter (fun j=>g i=g j),f i j)=
      ∑k:G,∑i:LondonGroupSites g k,∑j∈(Finset.univ:Finset (LondonGroupSites g k)).erase i,f i.1 j.1:=by
    simp_rw [london_fiber_inner_sum]
    rw [←Fintype.sum_sigma (fun p:Σ k:G,LondonGroupSites g k=>∑j∈(Finset.univ:Finset (LondonGroupSites g p.1)).erase p.2,f p.2.1 j.1)]
    symm
    exact Fintype.sum_equiv (Equiv.sigmaFiberEquiv g) _ _ (by intro ⟨k,i,h⟩;subst k;rfl)
  unfold londonFullNeutralPotential londonCrossNeutralPotential
  change (1/2:ℝ)*(∑i:S,∑j∈Finset.univ.erase i,f i j)=
    (∑k:G,(1/2:ℝ)*(∑i:LondonGroupSites g k,∑j∈Finset.univ.erase i,f i.1 j.1))+
    (1/2:ℝ)*(∑i:S,∑j∈(Finset.univ.erase i).filter (fun j=>g i≠g j),f i j)
  simp_rw [H,Finset.sum_add_distrib]
  rw [hW,←Finset.mul_sum]
  ring

/-- Full physical within-group neutral expectations of the actual
group product equal exactly the sum of local expectations. The
remaining cross expectation is isolated as an integral of the
literal full product, with both terms integrable. -/
theorem actual_london_partition_neutral_energy_split
    (g:S→G)(b:I→E)(y:S→E)(s:S→ℝ)(hs:∀i,0<s i)
    (hDist:∀(i j:S),i≠j→(s i≤‖y j-y i‖))
    (W:(k:G)→(LondonGroupSites g k→E)→ℝ)
    (hF:∀k,londonGroupFormAdmissible μ b (W k))
    (hN:∀k,(∫x:LondonGroupSites g k→E,(W k x)^2 ∂Measure.pi (fun _:LondonGroupSites g k=>μ))=1)
    (hSupp:∀k x i,s i.1/10≤‖x i‖→W k x=0):
    let P:=londonPartitionProduct g W
    Integrable (fun x:S→E=>(P x)^2*londonCrossNeutralPotential g y x) (Measure.pi (fun _:S=>μ)) ∧
    (∫x:S→E,(P x)^2*londonFullNeutralPotential y x ∂Measure.pi (fun _:S=>μ))=
      (∑k:G,∫x:LondonGroupSites g k→E,(W k x)^2*londonFullNeutralPotential (londonGroupRestriction g y k) x
       ∂Measure.pi (fun _:LondonGroupSites g k=>μ))+
      (∫x:S→E,(P x)^2*londonCrossNeutralPotential g y x ∂Measure.pi (fun _:S=>μ)):=by
  intro P
  let ν:=Measure.pi (fun _:S=>μ)
  let D:=fun k:G=>LondonGroupSites g k
  let V:=fun k:G=>londonFullNeutralPotential (londonGroupRestriction g y k)
  have hPL:MemLp P 2 ν:=london_partition_product_memLp μ g W (fun k=>(hF k).1)
  have hPS:∀x i,s i/10≤‖x i‖→P x=0:=by
    intro x i hi
    unfold P londonPartitionProduct
    exact Finset.prod_eq_zero (Finset.mem_univ (g i)) (hSupp (g i) (londonGroupRestriction g x (g i)) ⟨i,rfl⟩ hi)
  have hCross:∀i j:S,i≠j→Integrable (fun x:S→E=>(P x)^2*londonNeutralPairPotential (y j-y i) (x i) (x j)) ν:=by
    intro i j hn
    have h1:=hDist i j hn
    have h2:s j≤‖y j-y i‖:=by simpa [norm_sub_rev] using hDist j i hn.symm
    simpa [pow_two] using (london_supported_neutral_cross_integrable μ P P hPL hPL s hPS (y j-y i) ((hs i).trans_le h1) i j h1 h2).1
  have hCI:Integrable (fun x:S→E=>(P x)^2*londonCrossNeutralPotential g y x) ν:=by
    have H:Integrable (fun x:S→E=>(1/2:ℝ)*(∑i:S,∑j∈(Finset.univ.erase i).filter (fun j=>g i≠g j),
      (P x)^2*londonNeutralPairPotential (y j-y i) (x i) (x j))) ν:=
      (integrable_finset_sum Finset.univ (fun i _=>integrable_finset_sum _ (fun j hj=>hCross i j (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1.symm))).const_mul _
    convert H using 1
    funext x;unfold londonCrossNeutralPotential;simp_rw [←Finset.mul_sum];ring
  have hWithinL:∀k:G,Integrable (fun x:D k→E=>(W k x)^2*V k x) (Measure.pi (fun _:D k=>μ)):=by
    intro k
    exact london_form_full_neutral_integrable μ b (W k) (hF k) (londonGroupRestriction g y k)
      (fun i:D k=>s i.1) (fun i=>hs i.1) (fun i j hn=>hDist i.1 j.1 (fun H=>hn (Subtype.ext H))) (hSupp k)
  have hWI:∀k:G,Integrable (fun x:S→E=>(P x)^2*V k (londonGroupRestriction g x k)) ν ∧
      (∫x:S→E,(P x)^2*V k (londonGroupRestriction g x k) ∂ν)=
      ∫x:D k→E,(W k x)^2*V k x ∂Measure.pi (fun _:D k=>μ):=by
    intro k
    have H:=actual_london_partition_one_group_factor μ g W (fun k=>(hF k).1) hN k _ (hWithinL k)
    have hEq:(fun x:S→E=>(P x)^2*V k (londonGroupRestriction g x k))=
      (fun x:S→E=>(W k (londonGroupRestriction g x k))^2*V k (londonGroupRestriction g x k)*
         (∏l∈Finset.univ.erase k,(W l (londonGroupRestriction g x l))^2)):=by
      funext x
      unfold P londonPartitionProduct
      rw [←Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),mul_pow,←Finset.prod_pow]
      ring
    rw [hEq];exact H
  refine ⟨hCI,?_⟩
  have hEq:(fun x:S→E=>(P x)^2*londonFullNeutralPotential y x)=
    (fun x:S→E=>(∑k:G,(P x)^2*V k (londonGroupRestriction g x k))+(P x)^2*londonCrossNeutralPotential g y x):=by
    funext x
    rw [actual_london_partition_neutral_split g y x,mul_add,Finset.mul_sum]
  rw [hEq,integral_add (integrable_finset_sum Finset.univ (fun k _=>(hWI k).1)) hCI,
      integral_finset_sum Finset.univ (fun k _=>(hWI k).1)]
  simp_rw [(fun k=>(hWI k).2)]
  rfl

#print axioms actual_london_partition_neutral_split
#print axioms actual_london_partition_neutral_energy_split
end
end LondonLower
