import NashQuenchedSpecification
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators ProbabilityTheory
noncomputable section
namespace NishimoriCoexistence

def edgeMargin (S : Finset LineEdge) : ℕ := 2*S.sup (fun e=>e.val.1.natAbs)+1

lemma sparseEdgeDisjoint (S : Finset LineEdge) {j k : ℕ} (h : j≠k) :
    Disjoint (S.map ((edgeMove ((edgeMargin S:ℤ)*j)).toEmbedding))
      (S.map ((edgeMove ((edgeMargin S:ℤ)*k)).toEmbedding)) := by
  rw [Finset.disjoint_left]
  intro x hj hk
  obtain ⟨a,ha,ea⟩ := Finset.mem_map.mp hj
  obtain ⟨b,hb,eb⟩ := Finset.mem_map.mp hk
  have E := congrArg (fun e : LineEdge=>e.val.1) (ea.trans eb.symm)
  change a.val.1+(edgeMargin S:ℤ)*j=b.val.1+(edgeMargin S:ℤ)*k at E
  have ha' := Finset.le_sup (f:=fun e : LineEdge=>e.val.1.natAbs) ha
  have hb' := Finset.le_sup (f:=fun e : LineEdge=>e.val.1.natAbs) hb
  let D : ℤ := edgeMargin S
  have hD : 0<D := by dsimp [D,edgeMargin]; positivity
  have B : |a.val.1-b.val.1| < D := by
    have E1 : |a.val.1| ≤ ((S.sup (fun e=>e.val.1.natAbs):ℕ):ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast ha'
    have E2 : |b.val.1| ≤ ((S.sup (fun e=>e.val.1.natAbs):ℕ):ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hb'
    have H := (abs_sub a.val.1 b.val.1).trans (add_le_add E1 E2)
    unfold D edgeMargin
    push_cast
    linarith
  have HQ : (j:ℤ)≠k := by exact_mod_cast h
  have Hq : 1≤|(k:ℤ)-j| := by
    have Hn : (k:ℤ)-j≠0 := sub_ne_zero.mpr HQ.symm
    exact Int.add_one_le_of_lt (abs_pos.mpr Hn)
  have HE : a.val.1-b.val.1=D*((k:ℤ)-j) := by dsimp [D]; linarith [mul_sub (edgeMargin S:ℤ) (k:ℤ) (j:ℤ)]
  rw [HE,abs_mul,abs_of_pos hD] at B
  linarith [mul_le_mul_of_nonneg_left Hq hD.le]

lemma disorderCoordinate_indep (α β : ℝ) :
    iIndepFun (fun (e : LineEdge) (J : Disorder)=>J e) (disorderLaw α β) :=
  iIndepFun_infinitePi (μ:=edgeGaussian α β) (fun _=>measurable_id)

lemma sparseCylinder_indep (α β : ℝ) (S : Finset LineEdge) {f : (S→ℝ)→ℝ}
    (hf : Measurable f) {j k : ℕ} (h : j≠k) :
    IndepFun (fun J : Disorder=>f (S.restrict (disorderMove ((edgeMargin S:ℤ)*j) J)))
      (fun J : Disorder=>f (S.restrict (disorderMove ((edgeMargin S:ℤ)*k) J))) (disorderLaw α β) := by
  let E (t : ℕ) := (edgeMove ((edgeMargin S:ℤ)*t)).toEmbedding
  let F (t : ℕ) (u : S.map (E t)→ℝ) : ℝ :=
    f (fun i : S=>u ⟨E t i.val,Finset.mem_map.mpr ⟨i.val,i.property,rfl⟩⟩)
  have mF t : Measurable (F t) :=
    hf.comp (measurable_pi_lambda _ fun _=>measurable_pi_apply _)
  exact ((disorderCoordinate_indep α β).indepFun_finset (S.map (E j)) (S.map (E k))
    (sparseEdgeDisjoint S h) (fun _=>measurable_pi_apply _)).comp (mF j) (mF k)

end NishimoriCoexistence
