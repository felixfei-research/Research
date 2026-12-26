import LondonActualManyProductCore
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 20000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*}[Fintype S][DecidableEq S]

lemma london_lp_sum_smul_readout {X V C:Type*}[MeasurableSpace X][NormedAddCommGroup V][NormedSpace ℝ V][Fintype C]
    (ν:Measure X)(c:C→ℝ)(f:C→Lp V 2 ν):
    ∀ᵐx ∂ν,(∑i:C,c i•f i) x=∑i:C,c i•f i x:=by
  classical
  have H(T:Finset C):∀ᵐx ∂ν,(∑i∈T,c i•f i) x=∑i∈T,c i•f i x:=by
    induction T using Finset.induction_on with
    | empty=>filter_upwards [Lp.coeFn_zero (E:=V) (p:=2) (μ:=ν)] with x hx;simpa only [Finset.sum_empty,Pi.zero_apply] using hx
    | @insert i T hi ih=>
      simp only [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add (c i•f i) (∑j∈T,c j•f j),Lp.coeFn_smul (c i) (f i),ih] with x h1 h2 h3
      rw [h1,Pi.add_apply,h2,h3]
      rfl
  exact H Finset.univ

variable (I:S→Type*)[∀i,Fintype (I i)]

/-- Actual physical finite multilinearity of the tensor graph. The identity
accounts for the true scalar product wave and all coordinate covariant
derivatives, so changing to any local Galerkin basis is exact. -/
theorem actual_london_many_tensor_expansion
    (u:(i:S)→I i→LondonAtomicH1Graph μ)(c:(i:S)→I i→ℝ):
    londonManyTensorGraph μ (fun i=>∑j,c i j•u i j)=
      ∑t:((i:S)→I i), (∏i,c i (t i))•londonManyTensorGraph μ (fun i=>u i (t i)):=by
  classical
  let L:=fun i:S=>∑j:I i,c i j•u i j
  let T:=fun t:((i:S)→I i)=>londonManyTensorGraph μ (fun i=>u i (t i))
  let d:=fun t:((i:S)→I i)=>∏i,c i (t i)
  let R:=∑t,d t•T t
  have hMass:∀ᵐx ∂londonManyMeasure μ S,∀i:S,(L i).1 (x i)=∑j:I i,c i j*(u i j).1 (x i):=by
    rw [ae_all_iff]
    intro i
    have H:(L i).1=∑j:I i,c i j•(u i j).1:=by
      unfold L
      exact (_root_.map_sum (LinearMap.fst ℝ _ _) _ _).trans (Finset.sum_congr rfl (fun j _=>map_smul (LinearMap.fst ℝ _ _) _ _))
    rw [H]
    exact (Measure.quasiMeasurePreserving_eval (fun _:S=>μ) i).ae (london_lp_sum_smul_readout μ (c i) (fun j=>(u i j).1))
  have hCov:∀ᵐx ∂londonManyMeasure μ S,∀i:S,
      londonAtomicCovCLM μ (L i) (x i)=∑j:I i,c i j•londonAtomicCovCLM μ (u i j) (x i):=by
    rw [ae_all_iff]
    intro i
    have H:londonAtomicCovCLM μ (L i)=∑j:I i,c i j•londonAtomicCovCLM μ (u i j):=by
      unfold L;rw [_root_.map_sum];simp only [map_smul]
    rw [H]
    exact (Measure.quasiMeasurePreserving_eval (fun _:S=>μ) i).ae (london_lp_sum_smul_readout μ (c i) (fun j=>londonAtomicCovCLM μ (u i j)))
  have hT1:∀ᵐx ∂londonManyMeasure μ S,∀t:((i:S)→I i),(T t).1 x=∏i,(u i (t i)).1 (x i):=by
    rw [ae_all_iff]
    intro t
    exact london_many_scalar_product_ae μ (fun i=>(u i (t i)).1)
  change londonManyTensorGraph μ L=R
  apply Prod.ext
  · have hR:R.1=∑t,d t•(T t).1:=by
      unfold R
      exact (_root_.map_sum (LinearMap.fst ℝ _ _) _ _).trans (Finset.sum_congr rfl (fun t _=>map_smul (LinearMap.fst ℝ _ _) _ _))
    rw [hR]
    apply Lp.ext
    filter_upwards [london_many_scalar_product_ae μ (fun i=>(L i).1),hMass,hT1,
      london_lp_sum_smul_readout (londonManyMeasure μ S) d (fun t=>(T t).1)] with x h1 h2 h3 h4
    change (londonManyScalarProduct μ (fun i=>(L i).1)) x=_
    rw [h1,h4]
    simp_rw [h2,h3,smul_eq_mul]
    rw [Fintype.prod_sum (fun i j=>c i j*(u i j).1 (x i))]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.prod_mul_distrib]
  · funext i
    have hR:R.2 i=∑t,d t•(T t).2 i:=by
      let P:LondonManyCovariantGraph μ S→ₗ[ℝ]Lp E 2 (londonManyMeasure μ S):=
        (LinearMap.proj i).comp (LinearMap.snd ℝ _ _)
      change P R=_
      unfold R;rw [_root_.map_sum];simp [P]
    have hT2:∀ᵐx ∂londonManyMeasure μ S,∀t:((i:S)→I i),(T t).2 i x=
        (∏k∈Finset.univ.erase i,(u k (t k)).1 (x k))•londonAtomicCovCLM μ (u i (t i)) (x i):=by
      rw [ae_all_iff];intro t
      exact london_many_mixed_ae μ (fun k=>(u k (t k)).1) i (londonAtomicCovCLM μ (u i (t i)))
    rw [hR]
    apply Lp.ext
    filter_upwards [london_many_mixed_ae μ (fun k=>(L k).1) i (londonAtomicCovCLM μ (L i)),hMass,hCov,hT2,
      london_lp_sum_smul_readout (londonManyMeasure μ S) d (fun t=>(T t).2 i)] with x h1 h2 h3 h4 h5
    change londonManyMixedLp μ (fun k=>(L k).1) i (londonAtomicCovCLM μ (L i)) x=_
    rw [h1,h5]
    unfold londonManyMixedProduct
    simp_rw [h2,h3,h4]
    apply (InnerProductSpace.toDual ℝ E).injective
    ext z
    change ⟪_,z⟫_ℝ=⟪_,z⟫_ℝ
    simp_rw [real_inner_smul_left,sum_inner,real_inner_smul_left]
    let F:=fun (k:S)(j:I k)=>c k j*(if k=i then ⟪londonAtomicCovCLM μ (u k j) (x k),z⟫_ℝ else (u k j).1 (x k))
    have hLeft:(∏k∈Finset.univ.erase i,∑j:I k,c k j*(u k j).1 (x k))*(∑j:I i,c i j*⟪londonAtomicCovCLM μ (u i j) (x i),z⟫_ℝ)=
      ∏k:S,∑j:I k,F k j:=by
      rw [←Finset.prod_erase_mul Finset.univ (fun k=>∑j:I k,F k j) (Finset.mem_univ i)]
      congr 1
      · apply Finset.prod_congr rfl;intro k hk;simp [F,Finset.mem_erase.mp hk |>.1]
      · simp [F]
    rw [hLeft,Fintype.prod_sum F]
    apply Finset.sum_congr rfl
    intro t _
    unfold F d
    rw [Finset.prod_mul_distrib,←Finset.prod_erase_mul Finset.univ (fun k=>if k=i then ⟪londonAtomicCovCLM μ (u k (t k)) (x k),z⟫_ℝ else (u k (t k)).1 (x k)) (Finset.mem_univ i)]
    have H:(∏k∈Finset.univ.erase i,(if k=i then ⟪londonAtomicCovCLM μ (u k (t k)) (x k),z⟫_ℝ else (u k (t k)).1 (x k)))=
      ∏k∈Finset.univ.erase i,(u k (t k)).1 (x k):=by
      apply Finset.prod_congr rfl;intro k hk;simp [Finset.mem_erase.mp hk |>.1]
    rw [H,if_pos rfl]

#print axioms actual_london_many_tensor_expansion
end
end LondonLower
