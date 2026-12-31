import FA1FFlatPivotVariance
import FA1FRingMixingAnalytic
noncomputable section
open scoped BigOperators
namespace FA1FLine
attribute [local instance] Classical.propDecidable

def flatNormalizer (q : ℝ) (k : ℕ) : ℝ :=
  ∑ x : Fin k→Bool,if flatNonempty x then bernWeight q x else 0

theorem flatNormalizer_pos {q : ℝ} (hq : 0<q) (hQ : q<1) {k : ℕ} (hk : 0<k) :
    0<flatNormalizer q k := by
  let x : Fin k→Bool := fun _=>true
  have H : flatNonempty x := ⟨⟨0,hk⟩,rfl⟩
  have P : 0<(if flatNonempty x then bernWeight q x else 0) := by rw [if_pos H];exact bernWeight_pos hq hQ x
  exact P.trans_le (Finset.single_le_sum
    (f:=fun y:Fin k→Bool=>if flatNonempty y then bernWeight q y else 0)
    (fun y _=>by change 0≤(if flatNonempty y then bernWeight q y else 0);split <;> simp [(bernWeight_pos hq hQ y).le]) (Finset.mem_univ x))

theorem flatWeight_raw {q : ℝ} (hq : 0<q) (hQ : q<1) {k : ℕ} (hk : 0<k) (x : Fin k→Bool) :
    flatNormalizer q k*flatWeight q k x =
      if flatNonempty x then productWeight (spinWeight q) k x else 0 := by
  have Z := flatNormalizer_pos hq hQ hk
  unfold flatWeight conditionedBernWeight
  change flatNormalizer q k*(if flatNonempty x then bernWeight q x/flatNormalizer q k else 0)=_
  split
  · change flatNormalizer q k*(bernWeight q x/flatNormalizer q k)=bernWeight q x
    field_simp
  · ring

theorem weightedVariance_le_center {X : Type*} [Fintype X] (π f : X→ℝ)
    (Hπ : ∑ x,π x=1) (m : ℝ) :
    weightedVariance π f≤weightedMean π (fun x=>(f x-m)^2) := by
  have E : weightedMean π (fun x=>(f x-m)^2) =
      weightedMean π (fun x=>f x^2)-2*m*weightedMean π f+m^2 := by
    unfold weightedMean
    calc
      _ = ∑ x,(π x*f x^2-2*m*(π x*f x)+π x*m^2) := by apply Finset.sum_congr rfl;intro x _;ring
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul,Hπ];ring
  rw [E,weightedVariance_expand π f Hπ]
  nlinarith [sq_nonneg (m-weightedMean π f)]

theorem flat_conditioned_variance_raw {q : ℝ} (hq : 0<q) (hQ : q<1) {k : ℕ} (hk : 0<k)
    (f : (Fin k→Bool)→ℝ) (m : ℝ) :
    flatNormalizer q k*finVar (flatWeight q k) f≤flatCenteredRaw q f m := by
  have H : ∑ x,flatWeight q k x=1 :=
    conditionedBernWeight_normalized hq hQ flatNonempty ⟨fun _=>true,⟨⟨0,hk⟩,rfl⟩⟩
  have P := weightedVariance_le_center (flatWeight q k) f H m
  have E : flatNormalizer q k*weightedMean (flatWeight q k) (fun x=>(f x-m)^2)=
      flatCenteredRaw q f m := by
    unfold weightedMean flatCenteredRaw
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro x _
    rw [←mul_assoc,flatWeight_raw hq hQ hk]
    split <;> simp_all
  change flatNormalizer q k*weightedVariance (flatWeight q k) f≤_
  exact (mul_le_mul_of_nonneg_left P (flatNormalizer_pos hq hQ hk).le).trans_eq E

theorem flatEnabled_toggle_nonempty {k : ℕ} (i : Fin k) (x : Fin k→Bool)
    (H : flatEnabled i x) : flatNonempty (toggle i x) := by
  obtain ⟨j,hj,hx⟩ := H
  have hne : j≠i := fun E=>by subst j;omega
  exact ⟨j,by simp [toggle,hne,hx]⟩

theorem flatEnabled_nonempty {k : ℕ} (i : Fin k) (x : Fin k→Bool)
    (H : flatEnabled i x) : flatNonempty x := by
  obtain ⟨j,_,h⟩ := H;exact ⟨j,h⟩

theorem flat_raw_edge_dirichlet {q : ℝ} (hq : 0<q) (hQ : q<1) {k : ℕ} (hk : 0<k)
    (f : (Fin k→Bool)→ℝ) :
    pinMinWeight q*flatTotalRaw q f≤2*flatNormalizer q k*gatedDirichlet q flatNonempty flatEnabled f := by
  let Z := flatNormalizer q k
  let π := flatWeight q k
  have E : 2*Z*gatedDirichlet q flatNonempty flatEnabled f=
      ∑ x,∑ i,(Z*π x)*allowedFlipRate q flatNonempty flatEnabled i x*(f (toggle i x)-f x)^2 := by
    unfold gatedDirichlet
    rw [←mul_assoc,show 2*Z*(1/2)=Z by ring]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro x _
    apply Finset.sum_congr rfl;intro i _;dsimp [π,flatWeight];ring
  rw [E]
  unfold flatTotalRaw weightedMean
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum;intro x _
  rw [show pinMinWeight q*(productWeight (spinWeight q) k x*(if flatNonempty x then ∑ i,flatEdge f i x else 0))=
    (if flatNonempty x then productWeight (spinWeight q) k x else 0)*(pinMinWeight q*∑ i,flatEdge f i x) by by_cases H : flatNonempty x <;> simp [H] <;> ring]
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum;intro i _
  have P : Z*π x=if flatNonempty x then productWeight (spinWeight q) k x else 0 :=
    flatWeight_raw hq hQ hk x
  rw [←P]
  have P0 : 0≤Z*π x := mul_nonneg (flatNormalizer_pos hq hQ hk).le (conditioned_nonnegative hq.le hQ.le flatNonempty x)
  rw [mul_assoc (Z*π x)]
  apply mul_le_mul_of_nonneg_left _ P0
  unfold flatEdge allowedFlipRate
  by_cases H : flatEnabled i x
  · rw [if_pos H,if_pos ⟨flatEnabled_nonempty i x H,flatEnabled_toggle_nonempty i x H,H⟩]
    exact mul_le_mul_of_nonneg_right (pinMinWeight_le_spinWeight q _) (sq_nonneg _)
  · rw [if_neg H,if_neg (fun T=>H T.2.2)]
    simp

#print axioms flat_conditioned_variance_raw
#print axioms flat_raw_edge_dirichlet
end FA1FLine
