import NativeFockR138

/-! Actual density of finite smooth symmetric Fock-sector graphs in
the nonsmooth weighted L² electronic kinetic graph domain.
Truncation controls the full phonon-number weight via the genuine
summable tail, and each retained sector is approximated in every
actual electronic derivative, not scalar energies alone. -/
noncomputable section
set_option maxHeartbeats 600000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]

theorem physical_sector_graph_normSq_neg {q n:ℕ}(g:PhysicalSectorGraph ι q n):
    physicalSectorGraphNormSq (-g)=physicalSectorGraphNormSq g := by
  unfold physicalSectorGraphNormSq
  simp

theorem physical_sector_graph_approximation {q n:ℕ}(g:PhysicalSectorGraph ι q n)
    (hg:g∈physicalSectorKineticDomain ι q n)(ε:ℝ)(hε:0<ε):
    ∃ F:PhysicalSectorTest ι q n,physicalSectorGraphNormSq (F.graph-g)<ε := by
  let C:ℝ:=(n+1:ℝ)+(Fintype.card (ι×Fin 3):ℝ)
  have hC:0<C:=by unfold C;positivity
  let δ:=√(ε/C)
  have hδ:0<δ:=Real.sqrt_pos.2 (div_pos hε hC)
  obtain ⟨g',⟨F,rfl⟩,hD⟩:=Metric.mem_closure_iff.mp hg δ hδ
  have hD':‖F.graph-g‖<δ:=by rw [dist_comm,dist_eq_norm] at hD;exact hD
  have hN:=physical_sector_graph_normSq_le (F.graph-g)
  have h2:‖F.graph-g‖^2<δ^2:=pow_lt_pow_left₀ hD' (norm_nonneg _) (by norm_num)
  refine ⟨F,hN.trans_lt ?_⟩
  change C*‖F.graph-g‖^2<ε
  calc
    _<C*δ^2:=mul_lt_mul_of_pos_left h2 hC
    _=ε:=by unfold δ;rw [Real.sq_sqrt (div_nonneg hε.le hC.le)];field_simp [hC.ne']

theorem physical_fock_tail_tendsto {q:ℕ}(g:∀ n:ℕ,PhysicalSectorGraph ι q n)
    (hg:Summable (fun n=>physicalSectorGraphNormSq (g n))):
    Tendsto (fun K:ℕ=>∑' n:ℕ,physicalSectorGraphNormSq (g (n+K))) atTop (𝓝 0) := by
  let f:=fun n=>physicalSectorGraphNormSq (g n)
  have he(K:ℕ):(∑' n:ℕ,f (n+K))=(∑' n,f n)-(∑ n∈Finset.range K,f n):=by
    linarith only [hg.sum_add_tsum_nat_add K]
  change Tendsto (fun K:ℕ=>∑' n:ℕ,f (n+K)) _ _
  simp_rw [he]
  have hconst:Tendsto (fun _:ℕ=>∑' n,f n) atTop (𝓝 (∑' n,f n)):=tendsto_const_nhds
  simpa only [sub_self] using hconst.sub (show Tendsto (fun K=>∑ n∈Finset.range K,f n) atTop (𝓝 (∑' n,f n)) from hg.hasSum.tendsto_sum_nat)

theorem physical_truncated_graph_in_domain {q:ℕ}(K:ℕ)(F:∀ n:ℕ,PhysicalSectorTest ι q n):
    physicalFockTruncatedGraph K F∈physicalFockFormDomain ι q := by
  refine ⟨?_,?_⟩
  · intro n
    by_cases hn:n<K
    · unfold physicalFockTruncatedGraph
      rw [if_pos hn]
      exact subset_closure ⟨F n,rfl⟩
    · unfold physicalFockTruncatedGraph
      rw [if_neg hn]
      exact physical_sector_domain_zero
  · rw [←summable_nat_add_iff K]
    have he(n:ℕ):physicalSectorGraphNormSq (physicalFockTruncatedGraph K F (n+K))=0:=by
      unfold physicalFockTruncatedGraph
      rw [if_neg (by omega)]
      exact physical_sector_graph_zero_normSq
    simp_rw [he]
    exact summable_zero

theorem physical_fock_form_approximation {q:ℕ}(g:∀ n:ℕ,PhysicalSectorGraph ι q n)
    (hg:g∈physicalFockFormDomain ι q)(ε:ℝ)(hε:0<ε):
    ∃ K:ℕ,∃ F:∀ n:ℕ,PhysicalSectorTest ι q n,
      Summable (fun n=>physicalSectorGraphNormSq (physicalFockTruncatedGraph K F n-g n))∧
      physicalFockFormNormSq (fun n=>physicalFockTruncatedGraph K F n-g n)<ε := by
  obtain ⟨hgD,hgS⟩:=hg
  have hTail:=physical_fock_tail_tendsto g hgS
  have hEv:∀ᶠ K in atTop,(∑' n:ℕ,physicalSectorGraphNormSq (g (n+K)))<ε/2:=hTail (gt_mem_nhds (show (0:ℝ)<ε/2 by positivity))
  obtain ⟨K,hK⟩:=hEv.exists
  let η:=ε/(2*(K+1:ℝ))
  have hη:0<η:=div_pos hε (by positivity)
  have hh(n:ℕ):∃ F:PhysicalSectorTest ι q n,physicalSectorGraphNormSq (F.graph-g n)<η:=
    physical_sector_graph_approximation (g n) (hgD n) η hη
  choose F hF using hh
  let d:=fun n=>physicalSectorGraphNormSq (physicalFockTruncatedGraph K F n-g n)
  have ht(n:ℕ):d (n+K)=physicalSectorGraphNormSq (g (n+K)):=by
    unfold d physicalFockTruncatedGraph
    rw [if_neg (by omega),zero_sub,physical_sector_graph_normSq_neg]
  have hdS:Summable d:=by
    rw [←summable_nat_add_iff K]
    simp_rw [ht]
    exact (summable_nat_add_iff K).mpr hgS
  refine ⟨K,F,hdS,?_⟩
  change (∑' n,d n)<ε
  rw [←hdS.sum_add_tsum_nat_add K]
  have hA:(∑ n∈Finset.range K,d n)≤(K:ℝ)*η:=by
    have H:=Finset.sum_le_sum (s:=Finset.range K) (fun n hn=>show d n≤η from by
      unfold d physicalFockTruncatedGraph
      rw [if_pos (Finset.mem_range.mp hn)]
      exact (hF n).le)
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using H
  have hK':(K:ℝ)*η≤ε/2:=by unfold η;field_simp; nlinarith only [hε.le]
  simp_rw [ht]
  change (∑' n:ℕ,physicalSectorGraphNormSq (g (n+K)))<ε/2 at hK
  linarith only [hA,hK',hK]

end NeutralFrohlichFock
