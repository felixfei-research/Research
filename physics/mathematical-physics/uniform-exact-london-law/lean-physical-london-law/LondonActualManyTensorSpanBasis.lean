import LondonActualManyTensorExpansion
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 25000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*}[Fintype S][DecidableEq S]
variable (I:S→Type*)[∀i,Fintype (I i)][∀i,DecidableEq (I i)]

/-- Arbitrary finite physical tensor-span vectors can be expressed in a
single finite Galerkin tensor basis whenever that basis spans the
finitely many local factors. The coefficient formula is explicit and
the equality holds for the full physical graph. -/
theorem actual_london_many_tensor_span_basis {n:ℕ}(p:(i:S)→Fin n→LondonAtomicH1Graph μ)
    (u:(i:S)→Option (I i)→LondonAtomicH1Graph μ)(a:Fin n→ℝ)
    (hSpan:∀i j,∃d:Option (I i)→ℝ,p i j=∑k,d k•u i k):
    ∃v:LondonTensorH I,(∑j:Fin n,a j•londonManyTensorGraph μ (fun i=>p i j))=
      londonManyFiniteTensorGraph μ I u v:=by
  classical
  choose d hd using hSpan
  let C:=((i:S)→Option (I i))
  let U:=fun t:C=>londonManyTensorGraph μ (fun i=>u i (t i))
  let v:LondonTensorH I:=WithLp.toLp 2 (fun t:C=>∑j:Fin n,a j*(∏i:S,d i j (t i)))
  refine ⟨v,?_⟩
  have hExpand(j:Fin n):londonManyTensorGraph μ (fun i=>p i j)=∑t:C,(∏i:S,d i j (t i))•U t:=by
    have H:(fun i=>p i j)=(fun i=>∑k,d i j k•u i k):=funext (fun i=>hd i j)
    rw [H]
    exact actual_london_many_tensor_expansion μ (fun i=>Option (I i)) u (fun i=>d i j)
  calc
    _=∑j:Fin n,∑t:C,(a j*(∏i:S,d i j (t i)))•U t:=by
      apply Finset.sum_congr rfl;intro j _
      rw [hExpand,Finset.smul_sum]
      apply Finset.sum_congr rfl;intro t _
      exact (mul_smul (a j) _ _).symm
    _=∑t:C,∑j:Fin n,(a j*(∏i:S,d i j (t i)))•U t:=Finset.sum_comm
    _=londonManyFiniteTensorGraph μ I u v:=by
      unfold londonManyFiniteTensorGraph
      apply Finset.sum_congr rfl;intro t _
      rw [←Finset.sum_smul]
      rfl

/-- Every element of the physical finite tensor span has a finite list of
actual local Dirichlet factors and scalar coefficients. -/
theorem actual_london_many_tensor_span_finite_list (ℓ:S→ℝ)(G:LondonManyCovariantGraph μ S)
    (hG:G∈londonManyTensorDirichletSpan μ ℓ):
    ∃(n:ℕ)(p:(i:S)→Fin n→LondonAtomicH1Graph μ)(a:Fin n→ℝ),
      (∀i j,p i j∈londonAtomicDirichlet μ (ℓ i)) ∧
      G=∑j:Fin n,a j•londonManyTensorGraph μ (fun i=>p i j):=by
  obtain ⟨n,a,q,hq⟩:=
    (Submodule.mem_span_set' (R:=ℝ) (s:={g:LondonManyCovariantGraph μ S|
      ∃f:S→LondonAtomicH1Graph μ,(∀i,f i∈londonAtomicDirichlet μ (ℓ i)) ∧ g=londonManyTensorGraph μ f})).mp hG
  choose f hF hEq using fun j:Fin n=>(q j).2
  refine ⟨n,fun i j=>f j i,a,fun i j=>hF j i,?_⟩
  rw [←hq]
  apply Finset.sum_congr rfl;intro j _
  rw [hEq j]

#print axioms actual_london_many_tensor_span_basis
#print axioms actual_london_many_tensor_span_finite_list
end
end LondonLower
