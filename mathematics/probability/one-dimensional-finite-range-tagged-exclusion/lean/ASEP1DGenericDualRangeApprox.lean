import ASEP1DSymmetricJumpPair
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem hilbertDualRange_approx {V H:Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A:V→ₗ[ℝ] H) (B:V→ₗ[ℝ] ℝ) (C:ℝ) (hC:0≤C)
    (hB:∀v,|B v|≤C*‖A v‖) (ε:ℝ) (hε:0<ε):
    ∃v:V,∀w:V,|B w-inner ℝ (A v) (A w)|≤ε*‖A w‖:=by
  obtain ⟨K,hK,hKB⟩:=hilbertRangeFactorization_bound A B C hC (fun v=>by simpa only [Real.norm_eq_abs] using hB v)
  let Q:=(LinearMap.range A).topologicalClosure
  letI:CompleteSpace Q:=by haveI:IsClosed (Q:Set H):=(LinearMap.range A).isClosed_topologicalClosure;infer_instance
  let U:=K.comp Q.subtypeL
  let x:Q:=(InnerProductSpace.toDual ℝ Q).symm U
  have hx:((x:Q):H)∈closure (LinearMap.range A:Set H):=x.property
  obtain ⟨y,hy,hd⟩:=Metric.mem_closure_iff.mp hx ε hε
  obtain ⟨v,rfl⟩:=LinearMap.mem_range.mp hy
  refine ⟨v,?_⟩
  intro w
  let z:Q:=⟨A w,(LinearMap.range A).le_topologicalClosure (LinearMap.mem_range.mpr ⟨w,rfl⟩)⟩
  have E:inner ℝ (x:H) (A w)=B w:=by
    have HH:=InnerProductSpace.toDual_symm_apply (𝕜:=ℝ) (E:=Q) (x:=z) (y:=U)
    change inner ℝ (x:H) (A w)=K (A w) at HH
    exact HH.trans (hK w)
  rw [←E,←inner_sub_left]
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [←dist_eq_norm];exact hd.le
#print axioms hilbertDualRange_approx
end
end ASEP1D
