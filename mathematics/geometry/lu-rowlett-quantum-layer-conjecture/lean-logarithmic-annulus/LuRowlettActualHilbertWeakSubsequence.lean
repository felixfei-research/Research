import LuRowlettActualWeylConvolutionRepresentation
open MeasureTheory Filter Set Real Metric ENNReal TopologicalSpace InnerProductSpace
open scoped Topology InnerProductSpace ENNReal
namespace LuRowlettLogPotential
noncomputable section

/-- Extract from a uniformly bounded functional sequence a subsequence
converging on every actual Lp test, by compactness of the countable product
of bounded scalar test values and density. -/
theorem realSeparableFunctionalSubsequence {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SeparableSpace E] (F:ℕ→(E→L[ℝ]ℝ))(K:ℝ)
    (hK:0≤K)(hF:∀ n,‖F n‖≤K):
    ∃ (φ:ℕ→ℕ)(G:(E→L[ℝ]ℝ)),StrictMono φ ∧
      ∀ v:E,Tendsto (fun n=>F (φ n) v) atTop (𝓝 (G v)):=by
  obtain ⟨e,he⟩:=exists_dense_seq E
  let H:ℕ→(ℕ→ℝ):=fun n j=>F n (e j)
  let S:Set (ℕ→ℝ):={a|∀ j,a j∈Icc (-K*‖e j‖) (K*‖e j‖)}
  have hC:IsCompact S:=isCompact_pi_infinite (fun j=>isCompact_Icc)
  have hBound:∀ n (v:E),‖F n v‖≤K*‖v‖:=fun n v=>
    ((F n).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hF n) (norm_nonneg _))
  have hH:∀ n,H n∈S:=by
    intro n j
    have hh:=hBound n (e j)
    have hc:=abs_le.mp (by simpa [Real.norm_eq_abs] using hh : |F n (e j)|≤K*‖e j‖)
    exact ⟨by linarith [hc.1],hc.2⟩
  obtain ⟨a,_,φ,hφ,ht⟩:=hC.tendsto_subseq hH
  have hdense:∀ j,Tendsto (fun n=>F (φ n) (e j)) atTop (𝓝 (a j)):=tendsto_pi_nhds.mp ht
  have hCauchy:∀ v:E,CauchySeq (fun n=>F (φ n) v):=by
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
  have hx:∀ v:E,∃ x:ℝ,Tendsto (fun n=>F (φ n) v) atTop (𝓝 x):=
    fun v=>cauchySeq_tendsto_of_complete (hCauchy v)
  choose g hg using hx
  let G₀:E→ₗ[ℝ]ℝ:={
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
  have hG:∀ v:E,‖G₀ v‖≤K*‖v‖:=by
    intro v
    exact le_of_tendsto (hg v).norm (Eventually.of_forall (fun n=>hBound (φ n) v))
  let G:=G₀.mkContinuous K hG
  exact ⟨φ,G,hφ,fun v=>hg v⟩


/-- Every bounded sequence in a real Hilbert space has a weakly convergent
subsequence; separability of the ambient Hilbert space is not an input.
The closed span of the countable sequence is separable, and orthogonal
projection transfers its tested weak convergence to the original space. -/
theorem realHilbertWeakSubsequence {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (u:ℕ→E) (M:ℝ) (hM:∀ n,‖u n‖≤M):
    ∃ (φ:ℕ→ℕ) (v:E),StrictMono φ ∧
      ∀ w:E,Tendsto (fun n=>⟪u (φ n),w⟫_ℝ) atTop (𝓝 ⟪v,w⟫_ℝ) := by
  let K:Submodule ℝ E:=(Submodule.span ℝ (range u)).topologicalClosure
  have hs:IsSeparable (K:Set E):=by
    rw [show (K:Set E)=closure ((Submodule.span ℝ (range u)):Set E) from Submodule.topologicalClosure_coe _]
    exact ((countable_range u).isSeparable.span (R:=ℝ)).closure
  letI:SeparableSpace K:=hs.separableSpace
  have hK:IsClosed (K:Set E):=Submodule.isClosed_topologicalClosure _
  letI:CompleteSpace K:=hK.completeSpace_coe
  let U:ℕ→K:=fun n=>⟨u n,Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self n))⟩
  let F:ℕ→K→L[ℝ]ℝ:=fun n=>InnerProductSpace.toDual ℝ K (U n)
  have hM0:0≤M:=(norm_nonneg (u 0)).trans (hM 0)
  have hF:∀ n,‖F n‖≤M:=by
    intro n
    change ‖InnerProductSpace.toDual ℝ K (U n)‖≤M
    rw [LinearIsometryEquiv.norm_map]
    exact hM n
  obtain ⟨φ,G,hφ,hG⟩:=realSeparableFunctionalSubsequence F M hM0 hF
  let v:K:=(InnerProductSpace.toDual ℝ K).symm G
  refine ⟨φ,v.val,hφ,?_⟩
  intro w
  let wK:K:=K.orthogonalProjection w
  have h0: w-K.starProjection w∈Kᗮ:=Submodule.sub_starProjection_mem_orthogonal w
  have hinner:∀ z:K,⟪z.val,w⟫_ℝ=⟪z,wK⟫_ℝ:=by
    intro z
    have hz:⟪z.val,w-K.starProjection w⟫_ℝ=0:=(Submodule.mem_orthogonal K _).mp h0 z.val z.property
    rw [inner_sub_right,sub_eq_zero] at hz
    rw [Submodule.coe_inner,←Submodule.starProjection_apply]
    exact hz
  have hGv:∀ z:K,G z=⟪v,z⟫_ℝ:=fun z=>(InnerProductSpace.toDual_symm_apply (y:=G) (x:=z)).symm
  have hT:=hG wK
  have hFn:∀ n,F (φ n) wK=⟪u (φ n),w⟫_ℝ:=by
    intro n
    rw [show F (φ n) wK=⟪U (φ n),wK⟫_ℝ from InnerProductSpace.toDual_apply,←hinner]
  rw [hGv,←hinner] at hT
  simp_rw [hFn] at hT
  exact hT

#print axioms realSeparableFunctionalSubsequence
#print axioms realHilbertWeakSubsequence
end
end LuRowlettLogPotential
