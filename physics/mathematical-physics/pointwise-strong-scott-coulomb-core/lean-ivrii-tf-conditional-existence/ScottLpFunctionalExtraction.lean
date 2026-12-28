import ScottLpPairing

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology BigOperators
local instance : Fact (1≤ENNReal.ofReal (5/2:ℝ)):=⟨by norm_num⟩

/-- Extract from a uniformly bounded functional sequence a subsequence
converging on every actual Lp test, by compactness of the countable product
of bounded scalar test values and density. -/
theorem sc_dual_functional_subseq (F:ℕ→ScottDualFunctional)(K:ℝ)
    (hK:0≤K)(hF:∀ n,‖F n‖≤K):
    ∃ (φ:ℕ→ℕ)(G:ScottDualFunctional),StrictMono φ ∧
      ∀ v:ScottDualLp,Tendsto (fun n=>F (φ n) v) atTop (𝓝 (G v)):=by
  obtain ⟨e,he⟩:=sc_dualLp_countable_dense_tests
  let H:ℕ→(ℕ→ℝ):=fun n j=>F n (e j)
  let S:Set (ℕ→ℝ):={a|∀ j,a j∈Icc (-K*‖e j‖) (K*‖e j‖)}
  have hC:IsCompact S:=isCompact_pi_infinite (fun j=>isCompact_Icc)
  have hBound:∀ n (v:ScottDualLp),‖F n v‖≤K*‖v‖:=fun n v=>
    ((F n).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hF n) (norm_nonneg _))
  have hH:∀ n,H n∈S:=by
    intro n j
    have hh:=hBound n (e j)
    have hc:=abs_le.mp (by simpa [Real.norm_eq_abs] using hh : |F n (e j)|≤K*‖e j‖)
    exact ⟨by linarith [hc.1],hc.2⟩
  obtain ⟨a,_,φ,hφ,ht⟩:=hC.tendsto_subseq hH
  have hdense:∀ j,Tendsto (fun n=>F (φ n) (e j)) atTop (𝓝 (a j)):=tendsto_pi_nhds.mp ht
  have hCauchy:∀ v:ScottDualLp,CauchySeq (fun n=>F (φ n) v):=by
    intro v
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let η:=ε/(4*(K+1))
    have hη:0<η:=by unfold η;positivity
    obtain ⟨j,hj⟩:=he.exists_dist_lt v hη
    have hJ:=Metric.cauchySeq_iff.mp ((hdense j).cauchySeq) (ε/2) (by positivity)
    obtain ⟨N,hN⟩:=hJ
    refine ⟨N,?_⟩
    intro m hm n hn
    have ha:=hN m hm n hn
    have hb1:=hBound (φ m) (v-e j)
    have hb2:=hBound (φ n) (v-e j)
    rw [map_sub] at hb1 hb2
    rw [dist_eq_norm] at hj ha ⊢
    have hc1:‖F (φ m) v-F (φ m) (e j)‖≤K*η:=
      hb1.trans (mul_le_mul_of_nonneg_left hj.le hK)
    have hc2:‖F (φ n) (e j)-F (φ n) v‖≤K*η:=by
      rw [norm_sub_rev]
      exact hb2.trans (mul_le_mul_of_nonneg_left hj.le hK)
    have hηsmall:2*K*η≤ε/2:=by
      unfold η
      have hden:0<4*(K+1):=by positivity
      have hh:2*K*(ε/(4*(K+1)))≤ε/2:=by
        rw [←mul_div_assoc]
        apply (div_le_iff₀ hden).mpr
        nlinarith
      exact hh
    have e0:F (φ m) v-F (φ n) v=(F (φ m) v-F (φ m) (e j))+
      (F (φ m) (e j)-F (φ n) (e j))+(F (φ n) (e j)-F (φ n) v):=by ring
    rw [e0]
    exact (norm_add_le _ _).trans_lt (by linarith [norm_add_le (F (φ m) v-F (φ m) (e j)) (F (φ m) (e j)-F (φ n) (e j))])
  have hx:∀ v:ScottDualLp,∃ x:ℝ,Tendsto (fun n=>F (φ n) v) atTop (𝓝 x):=
    fun v=>cauchySeq_tendsto_of_complete (hCauchy v)
  choose g hg using hx
  let G₀:ScottDualLp→ₗ[ℝ]ℝ:={
    toFun:=g
    map_add':=by
      intro u v
      have h: Tendsto (fun n=>F (φ n) (u+v)) atTop (𝓝 (g u+g v)):=by
        simp_rw [map_add]
        exact (hg u).add (hg v)
      exact tendsto_nhds_unique (hg (u+v)) h
    map_smul':=by
      intro c v
      have h:Tendsto (fun n=>F (φ n) (c • v)) atTop (𝓝 (c*g v)):=by
        simp_rw [map_smul,smul_eq_mul]
        exact (hg v).const_mul c
      simpa only [RingHom.id_apply,smul_eq_mul] using tendsto_nhds_unique (hg (c • v)) h}
  have hG:∀ v:ScottDualLp,‖G₀ v‖≤K*‖v‖:=by
    intro v
    exact le_of_tendsto (hg v).norm (Eventually.of_forall (fun n=>hBound (φ n) v))
  let G:=G₀.mkContinuous K hG
  exact ⟨φ,G,hφ,fun v=>hg v⟩

end
end ScottKinetic
#print axioms ScottKinetic.sc_dual_functional_subseq
