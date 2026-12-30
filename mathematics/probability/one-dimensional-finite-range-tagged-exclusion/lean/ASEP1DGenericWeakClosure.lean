import ASEP1DLineGraphEndpointBoundedExactBoth
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
theorem hilbertWeakLimit_memClosed {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Q:Submodule ℝ H) (hQ:IsClosed (Q:Set H)) (f:ℕ→H) (x:H) (hf:∀n,f n∈Q)
    (hx:∀w,Tendsto (fun n=>inner ℝ w (f n)) atTop (𝓝 (inner ℝ w x))):x∈Q:=by
  haveI:CompleteSpace Q:=hQ.completeSpace_coe
  rw [←Q.orthogonal_orthogonal]
  apply (Submodule.mem_orthogonal Qᗮ x).mpr
  intro v hv
  have he:∀n:ℕ,inner ℝ v (f n)=0:=by
    intro n
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal Q v).mp hv _ (hf n)
  exact tendsto_nhds_unique (hx v) (tendsto_const_nhds.congr' (Eventually.of_forall (fun n=>(he n).symm)))
theorem hilbertWeakRangeApprox {V H:Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A:V→ₗ[ℝ] H) (v:ℕ→ℕ→V) (f:ℕ→H) (x:H)
    (hf:∀n,Tendsto (fun k=>A (v n k)) atTop (𝓝 (f n)))
    (hx:∀w,Tendsto (fun n=>inner ℝ w (f n)) atTop (𝓝 (inner ℝ w x))):
    ∀ε:ℝ,0<ε→∃g:V,‖x-A g‖<ε:=by
  let Q:=(LinearMap.range A).topologicalClosure
  have hQ:IsClosed (Q:Set H):=(LinearMap.range A).isClosed_topologicalClosure
  have hfQ(n:ℕ):f n∈Q:=hQ.mem_of_tendsto (hf n) (Eventually.of_forall (fun k=>(LinearMap.range A).le_topologicalClosure (LinearMap.mem_range.mpr ⟨v n k,rfl⟩)))
  have h:=hilbertWeakLimit_memClosed Q hQ f x hfQ hx
  intro ε hε
  obtain ⟨y,hy,hd⟩:=Metric.mem_closure_iff.mp h ε hε
  obtain ⟨g,rfl⟩:=LinearMap.mem_range.mp hy
  exact ⟨g,by rwa [dist_eq_norm] at hd⟩
#print axioms hilbertWeakLimit_memClosed
#print axioms hilbertWeakRangeApprox
end
end ASEP1D
