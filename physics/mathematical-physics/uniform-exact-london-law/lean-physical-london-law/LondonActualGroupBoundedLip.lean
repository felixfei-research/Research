import LondonActualHydrogenWeakSobolev
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {X:Type*} [NormedAddCommGroup X]

def londonBoundedLip (F:X→ℝ):Prop:=
  (∃B:ℝ,0≤B ∧ ∀x,‖F x‖≤B) ∧ ∃K:ℝ,0≤K ∧ ∀x y,‖F x-F y‖≤K*‖x-y‖

lemma londonBoundedLip.const (c:ℝ):londonBoundedLip (fun _:X=>c):=by
  refine ⟨⟨‖c‖,norm_nonneg _,fun _=>le_rfl⟩,⟨0,le_rfl,?_⟩⟩
  intro x y; simp

lemma londonBoundedLip.add {F G:X→ℝ}(hF:londonBoundedLip F)(hG:londonBoundedLip G):
    londonBoundedLip (fun x=>F x+G x):=by
  obtain ⟨⟨B,hB,hF1⟩,⟨K,hK,hF2⟩⟩:=hF
  obtain ⟨⟨D,hD,hG1⟩,⟨L,hL,hG2⟩⟩:=hG
  refine ⟨⟨B+D,by positivity,fun x=>(norm_add_le _ _).trans (add_le_add (hF1 x) (hG1 x))⟩,⟨K+L,by positivity,?_⟩⟩
  intro x y
  rw [show F x+G x-(F y+G y)=(F x-F y)+(G x-G y) by ring,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hF2 x y) (hG2 x y))

lemma londonBoundedLip.mul {F G:X→ℝ}(hF:londonBoundedLip F)(hG:londonBoundedLip G):
    londonBoundedLip (fun x=>F x*G x):=by
  obtain ⟨⟨B,hB,hF1⟩,⟨K,hK,hF2⟩⟩:=hF
  obtain ⟨⟨D,hD,hG1⟩,⟨L,hL,hG2⟩⟩:=hG
  refine ⟨⟨B*D,by positivity,?_⟩,⟨K*D+B*L,by positivity,?_⟩⟩
  · intro x;rw [norm_mul];exact mul_le_mul (hF1 x) (hG1 x) (norm_nonneg _) hB
  · intro x y
    rw [show F x*G x-F y*G y=(F x-F y)*G x+F y*(G x-G y) by ring]
    calc
      _≤‖(F x-F y)*G x‖+‖F y*(G x-G y)‖:=norm_add_le _ _
      _≤(K*‖x-y‖)*D+B*(L*‖x-y‖):=by
        rw [norm_mul,norm_mul]
        exact add_le_add (mul_le_mul (hF2 x y) (hG1 x) (norm_nonneg _) (by positivity))
          (mul_le_mul (hF1 y) (hG2 x y) (norm_nonneg _) hB)
      _=_:=by ring

lemma londonBoundedLip.sub {F G:X→ℝ}(hF:londonBoundedLip F)(hG:londonBoundedLip G):
    londonBoundedLip (fun x=>F x-G x):=by
  have H:=(londonBoundedLip.const (-1:ℝ)).mul hG
  convert hF.add H using 1
  funext x;ring

lemma londonBoundedLip.finset_prod {S:Type*} [DecidableEq S](s:Finset S)(F:S→X→ℝ)
    (hF:∀i∈s,londonBoundedLip (F i)):londonBoundedLip (fun x=>∏i∈s,F i x):=by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using londonBoundedLip.const (X:=X) (1:ℝ)
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hF i (Finset.mem_insert_self _ _)).mul (ih (fun j hj=>hF j (Finset.mem_insert_of_mem hj)))

lemma londonBoundedLip.finset_sum {S:Type*} [DecidableEq S](s:Finset S)(F:S→X→ℝ)
    (hF:∀i∈s,londonBoundedLip (F i)):londonBoundedLip (fun x=>∑i∈s,F i x):=by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using londonBoundedLip.const (X:=X) (0:ℝ)
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self _ _)).add (ih (fun j hj=>hF j (Finset.mem_insert_of_mem hj)))

lemma londonBoundedLip.lipschitz {F:X→ℝ}(h:londonBoundedLip F):∃K:NNReal,LipschitzWith K F:=by
  obtain ⟨K,hK,hb⟩:=h.2
  refine ⟨⟨K,hK⟩,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y;simpa [dist_eq_norm] using hb x y

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S] {P:Type*} [Fintype P] [DecidableEq P]

lemma londonBoundedLip.of_compact {F:E→ℝ}(hC:HasCompactSupport F)
    (hL:∃K:NNReal,LipschitzWith K F):londonBoundedLip F:=by
  obtain ⟨K,hK⟩:=hL
  exact ⟨london_continuous_compact_bound F hK.continuous hC,⟨(K:ℝ),K.2,hK.norm_sub_le⟩⟩

lemma londonBoundedLip.eval {F:E→ℝ}(hF:londonBoundedLip F)(i:S):
    londonBoundedLip (fun x:S→E=>F (x i)):=by
  obtain ⟨⟨B,hB,hB0⟩,⟨K,hK,hK0⟩⟩:=hF
  refine ⟨⟨B,hB,fun x=>hB0 (x i)⟩,⟨K,hK,?_⟩⟩
  intro x y
  exact (hK0 (x i) (y i)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (x-y) i) hK)

lemma londonBoundedLip.eval_pair {F:E×E→ℝ}(hF:londonBoundedLip F)(i j:S):
    londonBoundedLip (fun x:S→E=>F (x i,x j)):=by
  obtain ⟨⟨B,hB,hB0⟩,⟨K,hK,hK0⟩⟩:=hF
  refine ⟨⟨B,hB,fun x=>hB0 _⟩,⟨K,hK,?_⟩⟩
  intro x y
  apply (hK0 (x i,x j) (y i,y j)).trans
  apply mul_le_mul_of_nonneg_left _ hK
  rw [Prod.norm_def]
  exact max_le (norm_le_pi_norm (x-y) i) (norm_le_pi_norm (x-y) j)

lemma london_pair_smooth_compact (ψ:E→E→ℝ)(L:ℝ)
    (h1:∀x z:E,L≤‖x‖→ψ x z=0)(h2:∀x z:E,L≤‖z‖→ψ x z=0):
    HasCompactSupport (fun p:E×E=>ψ p.1 p.2):=by
  refine HasCompactSupport.intro ((isCompact_closedBall (0:E) L).prod (isCompact_closedBall (0:E) L)) ?_
  intro p hp
  by_cases h:‖p.1‖≤L
  · apply h2
    exact le_of_not_ge (fun hz=>hp ⟨by simpa [mem_closedBall,dist_zero_right] using h,by simpa [mem_closedBall,dist_zero_right] using hz⟩)
  · exact h1 _ _ (le_of_not_ge h)

/-- All actual finite correlated trial components and the literal
normalized trial are globally Lipschitz and bounded. Together with
the previously proved support and a.e. derivative ledger this
gives a rigorous weak-form realization. -/
theorem actual_london_correlated_group_bounded_lip
    (φ:S→E→ℝ)(hφ:∀i,londonBoundedLip (φ i))
    (ψ:P→E→E→ℝ)(hψ:∀p,londonBoundedLip (fun z:E×E=>ψ p z.1 z.2))
    (a d:P→S)(r:S→S→ℝ):
    (∀p:Option P,londonBoundedLip (londonGroupComponent φ ψ a d p)) ∧
    londonBoundedLip (londonCorrelatedGroupTrial μ φ ψ a d r):=by
  have hGround:londonBoundedLip (londonGroundProduct φ):=
    londonBoundedLip.finset_prod Finset.univ (fun i (x:S→E)=>φ i (x i)) (fun i _=>(hφ i).eval i)
  have hPair:∀p:P,londonBoundedLip (londonPairOrbitalProduct φ (ψ p) (a p) (d p)):=by
    intro p
    unfold londonPairOrbitalProduct
    exact ((hψ p).eval_pair (a p) (d p)).mul (londonBoundedLip.finset_prod ((Finset.univ.erase (a p)).erase (d p)) _ (fun i _=>(hφ i).eval i))
  refine ⟨?_,?_⟩
  · intro p;cases p with
    | none=>exact hGround
    | some p=>exact hPair p
  · unfold londonCorrelatedGroupTrial londonPairExcitation
    have hSum:londonBoundedLip (fun x:S→E=>∑p:P,((r (a p) (d p))^3)⁻¹*londonPairOrbitalProduct φ (ψ p) (a p) (d p) x):=
      londonBoundedLip.finset_sum Finset.univ _ (fun p _=>(londonBoundedLip.const _).mul (hPair p))
    have HH:=(hGround.sub hSum).mul (londonBoundedLip.const (Real.sqrt (1+londonGroupPairBudget μ ψ a d r))⁻¹)
    simpa only [div_eq_mul_inv] using HH

#print axioms actual_london_correlated_group_bounded_lip
end
end LondonLower
