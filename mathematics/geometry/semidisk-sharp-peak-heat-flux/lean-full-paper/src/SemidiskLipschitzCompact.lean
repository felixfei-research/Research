import SemidiskActualHalfPlaneSource
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal Topology
namespace SemidiskPhysical

theorem lipschitz_subseq_local_uniform (F:ℕ→Point→ℝ) {C:NNReal}
    (hF:∀ n,LipschitzWith C (F n)) (h0:∀ n,F n 0=0) :
    ∃ σ:ℕ→ℕ,StrictMono σ ∧ ∃ W:Point→ℝ,LipschitzWith C W ∧
      ∀ K:Set Point,IsCompact K→TendstoUniformlyOn (fun n=>F (σ n)) W atTop K := by
  obtain ⟨S,hSc,hSd⟩:=TopologicalSpace.exists_countable_dense Point
  letI : Countable S:=hSc.to_subtype
  let D (s:S):Set ℝ:=Icc (-(C:ℝ)*‖s.1‖) ((C:ℝ)*‖s.1‖)
  have hD (n:ℕ) (s:S):F n s ∈ D s := by
    have H:dist (F n s) (F n 0)≤(C:ℝ)*dist (s:Point) 0:=(hF n).dist_le_mul _ _
    rw [h0 n,Real.dist_eq,sub_zero,dist_zero_right,abs_le] at H
    exact ⟨by linarith [H.1],H.2⟩
  let f:ℕ→(∀ s:S, D s):=fun n s=>⟨F n s,hD n s⟩
  letI (s:S):CompactSpace (D s):=isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨w,_,σ,hσ,hlim⟩:=isCompact_univ.tendsto_subseq (x:=f) (fun n=>mem_univ _)
  have hlimS (s:S):Tendsto (fun n=>F (σ n) s) atTop (𝓝 (w s).1) :=
    (continuous_subtype_val.tendsto _).comp ((continuous_apply s).tendsto _ |>.comp hlim)
  have hCauchy (p:Point):CauchySeq (fun n=>F (σ n) p) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    let δ:=ε/(4*((C:ℝ)+1))
    have hδ:0<δ:=by dsimp [δ];positivity
    obtain ⟨s,hs,hsp⟩:=Metric.mem_closure_iff.mp (hSd p) δ hδ
    let t:S:=⟨s,hs⟩
    obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp (hlimS t).cauchySeq (ε/2) (by positivity)
    refine ⟨N,fun n hn m hm=>?_⟩
    have h1:dist (F (σ n) p) (F (σ n) s)≤(C:ℝ)*δ:=
      ((hF _).dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (by simpa [dist_comm] using hsp.le) C.coe_nonneg)
    have h2:dist (F (σ m) s) (F (σ m) p)≤(C:ℝ)*δ:=
      ((hF _).dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (by simpa [dist_comm] using hsp.le) C.coe_nonneg)
    have h3:=hN n hn m hm
    change dist (F (σ n) s) (F (σ m) s)<ε/2 at h3
    have h4:=dist_triangle (F (σ n) p) (F (σ n) s) (F (σ m) p)
    have h4':=dist_triangle (F (σ n) s) (F (σ m) s) (F (σ m) p)
    have h5:(C:ℝ)*δ<ε/4:=by
      dsimp [δ]
      rw [←mul_div_assoc]
      apply (div_lt_iff₀ (by positivity : 0<4*((C:ℝ)+1))).2
      nlinarith
    linarith
  choose W hW using fun p=>cauchySeq_tendsto_of_complete (hCauchy p)
  have hWL:LipschitzWith C W:=LipschitzWith.of_dist_le_mul (fun p q=>
    le_of_tendsto_of_tendsto' ((hW p).dist (hW q)) tendsto_const_nhds (fun n=>(hF _).dist_le_mul _ _))
  refine ⟨σ,hσ,W,hWL,fun K hK=>?_⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let δ:=ε/(4*((C:ℝ)+1))
  have hδ:0<δ:=by dsimp [δ];positivity
  obtain ⟨t,htK,htf,htCov⟩:=finite_cover_balls_of_compact hK hδ
  have H:∀ᶠ n in atTop,∀ p∈t,dist (F (σ n) p) (W p)<ε/2 := by
    rw [htf.eventually_all]
    intro p hp
    exact Metric.tendsto_nhds.mp (hW p) _ (by positivity)
  filter_upwards [H] with n hn p hp
  obtain ⟨q,hq,hpq⟩:=mem_iUnion₂.mp (htCov hp)
  rw [mem_ball] at hpq
  have h1:=((hF (σ n)).dist_le_mul p q).trans (mul_le_mul_of_nonneg_left hpq.le C.coe_nonneg)
  have h2:dist (W q) (W p)≤(C:ℝ)*δ:=by
    rw [dist_comm];exact (hWL.dist_le_mul p q).trans (mul_le_mul_of_nonneg_left hpq.le C.coe_nonneg)
  have h3:=hn q hq
  have h4:=dist_triangle (F (σ n) p) (F (σ n) q) (W p)
  have h4':=dist_triangle (F (σ n) q) (W q) (W p)
  have h5:(C:ℝ)*δ<ε/4:=by
    dsimp [δ]
    rw [←mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0<4*((C:ℝ)+1))).2
    nlinarith
  rw [dist_comm]
  linarith

#print axioms lipschitz_subseq_local_uniform
end SemidiskPhysical
