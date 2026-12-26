import ScottSmoothGraphCore

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators FourierTransform LinearPMap
variable {d:ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "L" => Lp H 2 (volume:Measure (Space d))
set_option maxHeartbeats 1500000

theorem compact_negLap_continuous (G:Space d→H)(hC:ContDiff ℝ 2 G):Continuous (negLap G):=by
  unfold negLap
  apply Continuous.neg
  apply continuous_finset_sum
  intro i _
  exact ((smooth_dirDeriv_contDiff G hC _).continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem compact_negLap_support (G:Space d→H)(hS:HasCompactSupport G):HasCompactSupport (negLap G):=by
  let f:=fun i:Fin d=>dirDeriv (dirDeriv G (kineticBasis i)) (kineticBasis i)
  have h(I:Finset (Fin d)):HasCompactSupport (∑ i∈I,f i):=by
    classical
    induction I using Finset.induction_on with
    | empty => rw [Finset.sum_empty];exact HasCompactSupport.zero
    | @insert i I hi IH =>
      rw [Finset.sum_insert hi]
      exact (smooth_dirDeriv_support _ (smooth_dirDeriv_support G hS _) _).add IH
  convert (h Finset.univ).neg using 1
  funext x
  simp [negLap,f,kineticBasis,Finset.sum_apply,Pi.neg_apply]

theorem compact_lap_fourier (G:Space d→H)(hC:ContDiff ℝ 2 G)(hS:HasCompactSupport G):
    actualFourierUnitary (compactComponentLp Finset.univ G hC hS)=ᵐ[volume]
      (fun k=>kineticWeight k • actualFourierUnitary (compactSmoothL2 G (hC.of_le (by norm_num)) hS) k):=by
  have h1:=fourier_compact_smooth (negLap G) (contDiff_zero.mpr (compact_negLap_continuous G hC)) (compact_negLap_support G hS)
  change actualFourierUnitary (compactComponentLp Finset.univ G hC hS)=ᵐ[volume] 𝓕 (negLap G) at h1
  have h0:=fourier_compact_smooth G (hC.of_le (by norm_num)) hS
  filter_upwards [h1,h0] with k hk hl
  rw [hk,hl,smooth_fourier_negLap G hC hS k]
  have he:lapMultiplier k=kineticWeight k:=by unfold lapMultiplier kineticWeight;ring
  rw [he]

/-- Every smooth compact physical field belongs to the actual self-adjoint
 Fourier kinetic domain, with the exact classical negative Laplacian. -/
theorem compact_free_domain (G:Space d→H)(hC:ContDiff ℝ 2 G)(hS:HasCompactSupport G):
    compactSmoothL2 G (hC.of_le (by norm_num)) hS ∈ (actualFreeKinetic (H:=H) (d:=d)).domain:=by
  rw [actual_free_kinetic_domain]
  exact MemLp.ae_eq (compact_lap_fourier G hC hS) (Lp.memLp _)

def compactFreeDom (G:Space d→H)(hC:ContDiff ℝ 2 G)(hS:HasCompactSupport G):
    (actualFreeKinetic (H:=H) (d:=d)).domain:=
  ⟨compactSmoothL2 G (hC.of_le (by norm_num)) hS,compact_free_domain G hC hS⟩

theorem compact_free_map (G:Space d→H)(hC:ContDiff ℝ 2 G)(hS:HasCompactSupport G):
    actualFreeKinetic (compactFreeDom G hC hS)=compactComponentLp Finset.univ G hC hS:=by
  apply actualFourierUnitary.injective
  apply Lp.ext
  exact (actual_free_kinetic_fourier_graph (compactFreeDom G hC hS)).trans (compact_lap_fourier G hC hS).symm

/-- Converse distributional characterization: the genuine C∞ compact
 test class determines the weighted Fourier free kinetic domain and its
 actual operator graph, by graph density and self-adjointness. -/
theorem weak_laplacian_actual_domain (u g:L)
    (h:∀ φ:Space d→H,∀ hC:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ,∀ hS:HasCompactSupport φ,
      ⟪g,compactSmoothL2 φ ((contDiff_infty.mp hC) 0) hS⟫_ℂ =
      ⟪u,compactComponentLp Finset.univ φ ((contDiff_infty.mp hC) 2) hS⟫_ℂ):
    ∃ v:(actualFreeKinetic (H:=H) (d:=d)).domain,(v:L)=u ∧ actualFreeKinetic v=g:=by
  let A:=actualFreeKinetic (H:=H) (d:=d)
  have hA:IsSelfAdjoint A:=actual_free_kinetic_selfadjoint
  have he (v:A.domain):⟪g,(v:L)⟫_ℂ=⟪u,A v⟫_ℂ:=by
    let q:=smooth_compact_component_graph_sequence Finset.univ v
    have hu:=q.strongU
    have ht:=q.strongComponent
    rw [component_full_eq] at ht
    have hu':Tendsto (fun n=>⟪g,compactSmoothL2 (q.seq n) ((contDiff_infty.mp (q.smooth n)) 0) (q.compact n)⟫_ℂ)
        atTop (𝓝 ⟪g,(v:L)⟫_ℂ):=tendsto_const_nhds.inner hu
    have ht':Tendsto (fun n=>⟪u,compactComponentLp Finset.univ (q.seq n) ((contDiff_infty.mp (q.smooth n)) 2) (q.compact n)⟫_ℂ)
        atTop (𝓝 ⟪u,A v⟫_ℂ):=tendsto_const_nhds.inner ht
    exact tendsto_nhds_unique hu' (ht'.congr (fun n=>(h _ (q.smooth n) (q.compact n)).symm))
  let y:A.adjoint.domain:=⟨u,LinearPMap.mem_adjoint_domain_of_exists u ⟨g,he⟩⟩
  have hy:A.adjoint y=g:=LinearPMap.adjoint_apply_eq hA.dense_domain y he
  have hAdj:A.adjoint=A:=LinearPMap.isSelfAdjoint_def.mp hA
  have huA:u∈A.domain:=hAdj ▸ y.prop
  let z:A.domain:=⟨u,huA⟩
  refine ⟨z,rfl,?_⟩
  have hg:(u,g)∈A.adjoint.graph:=by rw [←hy];exact A.adjoint.mem_graph y
  rw [hAdj] at hg
  obtain ⟨v,hv⟩:=A.mem_graph_iff.mp hg
  have hvz:v=z:=Subtype.ext hv.1
  rw [←hvz]
  exact hv.2

end
end ScottKinetic
#print axioms ScottKinetic.compact_free_domain
#print axioms ScottKinetic.compact_free_map
#print axioms ScottKinetic.weak_laplacian_actual_domain
