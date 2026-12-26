import NativeFockR191
noncomputable section
set_option maxHeartbeats 2300000
open Real Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nonempty ι]

theorem physical_sector_graph_Cinf_approximation {q n:ℕ}(g:PhysicalSectorGraph ι q n)
    (hg:g∈physicalSectorKineticDomain ι q n)(ε:ℝ)(hε:0<ε):
    ∃ F:PhysicalSectorTest ι q n,ContDiff ℝ SmoothOrder F.value ∧ physicalSectorGraphNormSq (F.graph-g)<ε := by
  let C:ℝ:=(n+1:ℝ)+(Fintype.card (ι×Fin 3):ℝ)
  have hC:0<C:=by unfold C;positivity
  let δ:=√(ε/C)
  have hδ:0<δ:=Real.sqrt_pos.2 (div_pos hε hC)
  have hw:=physical_joint_graph_domain_iff g |>.mp hg
  have hCinf:=physical_weak_joint_graph_Cinf_reverse g hw.1 hw.2.1 hw.2.2
  obtain ⟨g',⟨F,hInf,rfl⟩,hD⟩:=Metric.mem_closure_iff.mp hCinf δ hδ
  have hD':‖F.graph-g‖<δ:=by rw [dist_comm,dist_eq_norm] at hD;exact hD
  have hN:=physical_sector_graph_normSq_le (F.graph-g)
  have h2:‖F.graph-g‖^2<δ^2:=pow_lt_pow_left₀ hD' (norm_nonneg _) (by norm_num)
  refine ⟨F,hInf,hN.trans_lt ?_⟩
  change C*‖F.graph-g‖^2<ε
  calc
    _<C*δ^2:=mul_lt_mul_of_pos_left h2 hC
    _=ε:=by unfold δ;rw [Real.sq_sqrt (div_nonneg hε.le hC.le)];field_simp [hC.ne']

theorem physical_fock_form_Cinf_approximation {q:ℕ}(g:∀ n:ℕ,PhysicalSectorGraph ι q n)
    (hg:g∈physicalFockFormDomain ι q)(ε:ℝ)(hε:0<ε):
    ∃ K:ℕ,∃ F:∀ n:ℕ,PhysicalSectorTest ι q n,
      (∀n,ContDiff ℝ SmoothOrder (F n).value)∧
      Summable (fun n=>physicalSectorGraphNormSq (physicalFockTruncatedGraph K F n-g n))∧
      physicalFockFormNormSq (fun n=>physicalFockTruncatedGraph K F n-g n)<ε := by
  obtain ⟨hgD,hgS⟩:=hg
  have hTail:=physical_fock_tail_tendsto g hgS
  have hEv:∀ᶠ K in atTop,(∑' n:ℕ,physicalSectorGraphNormSq (g (n+K)))<ε/2:=hTail (gt_mem_nhds (show (0:ℝ)<ε/2 by positivity))
  obtain ⟨K,hK⟩:=hEv.exists
  let η:=ε/(2*(K+1:ℝ))
  have hη:0<η:=div_pos hε (by positivity)
  have hh(n:ℕ):∃ F:PhysicalSectorTest ι q n,ContDiff ℝ SmoothOrder F.value ∧ physicalSectorGraphNormSq (F.graph-g n)<η:=
    physical_sector_graph_Cinf_approximation (g n) (hgD n) η hη
  choose F hInf hF using hh
  let d:=fun n=>physicalSectorGraphNormSq (physicalFockTruncatedGraph K F n-g n)
  have ht(n:ℕ):d (n+K)=physicalSectorGraphNormSq (g (n+K)):=by
    unfold d physicalFockTruncatedGraph
    rw [if_neg (by omega),zero_sub,physical_sector_graph_normSq_neg]
  have hdS:Summable d:=by
    rw [←summable_nat_add_iff K]
    simp_rw [ht]
    exact (summable_nat_add_iff K).mpr hgS
  refine ⟨K,F,hInf,hdS,?_⟩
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


/-- Actual finite phonon-sector compact C∞ graph approximation of the
entire physical infinite Fock form domain. -/
theorem physical_graph_Cinf_approx_exists {q:ℕ}(g:∀ n,PhysicalSectorGraph ι q n)
    (hg:g∈physicalFockFormDomain ι q):
    ∃ A:PhysicalGraphApproximation g,∀m n,ContDiff ℝ SmoothOrder (A.tests m n).value :=by
  have h(m:ℕ):∃ K:ℕ,∃ F:∀ n,PhysicalSectorTest ι q n,
      (∀ n,ContDiff ℝ SmoothOrder (F n).value)∧
      physicalFockFormNormSq (fun n=>physicalFockTruncatedGraph K F n-g n)≤physicalApproxTolerance m:=by
    obtain ⟨K,F,hInf,_,hr⟩:=physical_fock_form_Cinf_approximation g hg _ (physical_approx_tolerance_pos m)
    exact ⟨K,F,hInf,hr.le⟩
  choose K F hInf hF using h
  exact ⟨⟨K,F,hF⟩,hInf⟩

theorem physical_truncate_Cinf {q:ℕ}(K:ℕ)(F:∀n,PhysicalSectorTest ι q n)
    (hF:∀n,ContDiff ℝ SmoothOrder (F n).value)(n:ℕ):
    ContDiff ℝ SmoothOrder (truncatePhysicalSectorTest K F n).value:=by
  unfold truncatePhysicalSectorTest
  split_ifs
  · exact hF n
  · exact contDiff_const

end NeutralFrohlichFock
