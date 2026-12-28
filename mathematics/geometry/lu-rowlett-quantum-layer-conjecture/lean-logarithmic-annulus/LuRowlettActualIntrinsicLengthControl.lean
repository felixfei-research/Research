import LuRowlettActualOriginalChartContradiction
import LuRowlettNormalControlProjection
open Set Filter Metric Real
open scoped Topology InnerProductSpace BigOperators
namespace LuRowlettLogPotential
noncomputable section

/-- Length-metric property expressed by finite ordered partitions of each
continuous path. This is the intrinsic-distance construction on the embedded
surface, not a Lipschitz assumption on a local inverse map. -/
def IntrinsicLengthControlled {P E:Type*} [MetricSpace P] [MetricSpace E] (emb:P→E):Prop:=
  ∀ (path:ℝ→P) (C:ℝ),ContinuousOn path (Icc 0 1) →
    (∀ (n:ℕ) (t:ℕ→ℝ),t 0=0→t n=1→Monotone t→
      (∑ j ∈ Finset.range n,dist (emb (path (t (j+1)))) (emb (path (t j))))≤C) →
      dist (path 1) (path 0)≤C

theorem lineMapDist {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (y z: E) (s t:ℝ) :
    dist ((AffineMap.lineMap y z) t) ((AffineMap.lineMap y z) s)=|t-s| *dist z y := by
  rw [dist_eq_norm,AffineMap.lineMap_apply,AffineMap.lineMap_apply]
  change ‖t • (z-y)+y-(s • (z-y)+y)‖=_
  rw [show t • (z-y)+y-(s • (z-y)+y)=(t-s) • (z-y) by rw [sub_smul]; abel,norm_smul,Real.norm_eq_abs,dist_eq_norm]

variable {P E Q:Type*} [MetricSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem intrinsicInverseLipschitzFromAmbientDerivative
    (emb:P→E) (hlen:IntrinsicLengthControlled emb) (inv:Q→P) (b:Q) (δ:ℝ)
    (hinv:ContinuousOn inv (ball b δ))
    (hD:∀ q∈ball b δ,DifferentiableAt ℝ (emb ∘ inv) q)
    (hB:∀ q∈ball b δ,‖fderiv ℝ (emb ∘ inv) q‖≤2):
    ∀ y∈ball b δ,∀ z∈ball b δ,dist (inv z) (inv y)≤2*dist z y := by
  intro y hy z hz
  let path:=inv ∘ AffineMap.lineMap (k:=ℝ) y z
  have hp:ContinuousOn path (Icc 0 1):=hinv.comp ((AffineMap.lineMap_continuous (R:=ℝ) (p:=y) (q:=z)).continuousOn)
    (fun t ht=>(convex_ball b δ).lineMap_mem hy hz ht)
  have hb:=hlen path (2*dist z y) hp
  have hpart:∀ (n:ℕ) (t:ℕ→ℝ),t 0=0→t n=1→Monotone t→
      (∑ j ∈ Finset.range n,dist (emb (path (t (j+1)))) (emb (path (t j))))≤2*dist z y:=by
    intro n t h0 h1 hmono
    have ht:∀ j≤n,t j∈Icc 0 1:=by
      intro j hj
      exact ⟨h0 ▸ hmono (Nat.zero_le j),h1 ▸ hmono hj⟩
    have he:∀ j∈Finset.range n,dist (emb (path (t (j+1)))) (emb (path (t j)))≤
      2*(t (j+1)-t j)*dist z y:=by
      intro j hj
      have hjn:=Finset.mem_range.1 hj
      have ha:AffineMap.lineMap y z (t j)∈ball b δ:=(convex_ball b δ).lineMap_mem hy hz (ht j hjn.le)
      have hb':AffineMap.lineMap y z (t (j+1))∈ball b δ:=(convex_ball b δ).lineMap_mem hy hz (ht (j+1) hjn)
      have hh:=Convex.norm_image_sub_le_of_norm_fderiv_le hD hB (convex_ball b δ) ha hb'
      change ‖emb (path (t (j+1)))-emb (path (t j))‖≤2*‖AffineMap.lineMap y z (t (j+1))-AffineMap.lineMap y z (t j)‖ at hh
      rw [←dist_eq_norm,←dist_eq_norm,lineMapDist,abs_of_nonneg (sub_nonneg.2 (hmono (Nat.le_succ j)))] at hh
      linarith only [hh]
    calc
      _≤∑ j ∈ Finset.range n,2*(t (j+1)-t j)*dist z y:=Finset.sum_le_sum he
      _=2*dist z y:=by
        simp_rw [mul_assoc,mul_comm (t (_+1)-t _) (dist z y),←mul_assoc]
        rw [←Finset.mul_sum,Finset.sum_range_sub,h0,h1,sub_zero,mul_one]
  have he:=hb hpart
  simpa [path,Function.comp_apply] using he

#print axioms lineMapDist
#print axioms intrinsicInverseLipschitzFromAmbientDerivative
end
end LuRowlettLogPotential
