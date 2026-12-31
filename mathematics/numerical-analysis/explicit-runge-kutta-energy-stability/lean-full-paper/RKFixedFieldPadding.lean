import RKCompleteUniformAutonomous
import RKFixedFieldTheorem
import Mathlib.Analysis.InnerProductSpace.ProdL2
open Filter Set Metric
open scoped Topology BigOperators InnerProductSpace
namespace RKFullPaper
open RKUniform
noncomputable section
variable {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]

abbrev Pad (E K : Type*) := WithLp 2 (E×K)

def embedLinear : E →ₗ[ℝ] Pad E K := (WithLp.linearEquiv 2 ℝ (E×K)).symm.toLinearMap.comp (LinearMap.inl ℝ E K)

def embed (x : E) : Pad E K := embedLinear x

def padField (f : ℝ×E→E) (b : K→ℝ) (x : ℝ×Pad E K) : Pad E K :=
  embed (b x.2.snd • f (x.1,x.2.fst))

theorem embed_norm (x : E) : ‖(embed x : Pad E K)‖=‖x‖ := by change ‖WithLp.toLp 2 (x,(0:K))‖=‖x‖; simp [WithLp.norm_toLp_fst]

theorem pad_stage {n} (A : Tableau n) (t h : ℝ) (u : E) (f : ℝ×E→E) (b : K→ℝ)
    (hb : b 0=1) (i : Fin n) :
    stage A t h (embed u : Pad E K) (fun s x => padField f b (s,x)) i =
      embed (stage A t h u (fun s x=>f (s,x)) i) := by
  rw [stage,stage]
  simp only [embed, map_add, map_smul, map_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with hj
  · have H := pad_stage A t h u f b hb j
    unfold embed at H
    rw [H]
    simp [padField,embed,embedLinear,hb]
  · simp
termination_by i.val

theorem pad_step {n} (A : Tableau n) (t h : ℝ) (u : E) (f : ℝ×E→E) (b : K→ℝ) (hb : b 0=1) :
    step A t h (embed u : Pad E K) (fun s x=>padField f b (s,x)) =
      embed (step A t h u (fun s x=>f (s,x))) := by
  unfold step RKUniform.slope
  simp_rw [pad_stage A t h u f b hb]
  simp [padField,embed,embedLinear,hb,map_add,map_sum,map_smul]

end
end RKFullPaper
#print axioms RKFullPaper.pad_step
