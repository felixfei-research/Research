import NashRound

noncomputable section
namespace NishimoriOrder
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

def edgeDistance {n : ℕ} (e : LocalEdge n) : ℝ := (e.val.2.val : ℝ) - e.val.1.val

def blockMean {n : ℕ} (α β : ℝ) (x : Spin (Fin n)) (e : LocalEdge n) : ℝ :=
  2*β*(edgeDistance e)^(-α/2)*sign (x e.val.1)*sign (x e.val.2)

def overlap {n : ℕ} (a x : Spin (Fin n)) := ∑ i, sign (a i)*sign (x i)

def sigma (k : ℕ) : ℝ := 1-2*errorFraction k

theorem sigma_bounds (k : ℕ) : 15/16 ≤ sigma k ∧ sigma k≤1 := by
  have hn : 0≤errorFraction k := by
    induction k with
    | zero => simp [errorFraction]
    | succ k IH => exact add_nonneg IH (by unfold eta; positivity)
  have h := errorFraction_lt k
  unfold sigma
  constructor <;> linarith

theorem sigma_next (k : ℕ) : sigma (k+1) = sigma k - 2*eta k := by
  simp only [sigma,errorFraction]
  ring

def badCap (k : ℕ) := 64*(k+1)^2

theorem badCap_eq (k : ℕ) : (badCap k:ℝ) = eta k*(branching k:ℝ) := by
  rw [eta_eq]
  unfold badCap branching
  push_cast
  rw [pow_add, one_div_pow]
  norm_num
  have h : (2:ℝ)^k ≠ 0 := by positivity
  field_simp
  ring

theorem eta_bounds (k : ℕ) : 0≤eta k ∧ eta k≤1/64 := by
  rw [eta_eq]
  constructor
  · positivity
  · have H : (1/2:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith

set_option maxHeartbeats 1200000 in
theorem flattenSample_actual {b l : ℕ} (m : LocalEdge (b*l) → ℝ) :
    MeasurePreserving (fun y => splitSample (fun e => y ((splitActualEdges b l).symm e)))
      (gaussianVector m)
      ((pastLaw (m ∘ (splitActualEdges b l).symm)).prod
        (freshLaw (m ∘ (splitActualEdges b l).symm))) := by
  have E := MeasureTheory.measurePreserving_piCongrLeft
    (α:=fun _ : SplitEdge b l => ℝ)
    (fun e : SplitEdge b l => gaussianReal (m ((splitActualEdges b l).symm e)) 1)
    (splitActualEdges b l)
  have M : MeasurePreserving (fun y : LocalEdge (b*l) → ℝ => fun e => y ((splitActualEdges b l).symm e))
      (gaussianVector m) (gaussianVector (m ∘ (splitActualEdges b l).symm)) := by
    have H : (gaussianVector m : Measure (LocalEdge (b*l) → ℝ)) = Measure.pi
        (fun i => gaussianReal (m ((splitActualEdges b l).symm ((splitActualEdges b l) i))) 1) := by
      simp only [Equiv.symm_apply_apply,gaussianVector]
    have He : (MeasurableEquiv.piCongrLeft (fun _ : SplitEdge b l => ℝ) (splitActualEdges b l) :
        (LocalEdge (b*l) → ℝ) → (SplitEdge b l → ℝ)) = (fun y e => y ((splitActualEdges b l).symm e)) := by
      funext y e
      simp [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft]
    rw [← He,H]
    exact E
  exact (splitSample_actual _).comp M

theorem block_mean_in {b l : ℕ} (α β : ℝ) (x : Spin (Fin (b*l))) (i : Fin b) (e : LocalEdge l) :
    blockMean α β x ((splitActualEdges b l).symm (.inl (i,e))) =
      blockMean α β (fun u => x (finProdFinEquiv (i,u))) e := by
  have h : (((splitActualEdges b l).symm (.inl (i,e))).val) =
      (finProdFinEquiv (i,e.val.1),finProdFinEquiv (i,e.val.2)) := rfl
  simp only [blockMean,edgeDistance,h]
  have D : ((finProdFinEquiv (i,e.val.2)).val : ℝ) - ((finProdFinEquiv (i,e.val.1)).val : ℝ) = (e.val.2.val:ℝ)-e.val.1.val := by
    change ((e.val.2.val + l*i.val : ℕ):ℝ) - ((e.val.1.val + l*i.val : ℕ):ℝ) = _
    push_cast
    ring
  rw [D]

theorem block_mean_cross {b l : ℕ} (α β : ℝ) (x : Spin (Fin (b*l)))
    (j : LocalEdge b) (p : Fin l × Fin l) :
    blockMean α β x ((splitActualEdges b l).symm (.inr (j,p))) =
      crossMean α β (crossDistance j) (fun u => x (finProdFinEquiv (j.val.1,u)))
        (fun u => x (finProdFinEquiv (j.val.2,u))) p := rfl

theorem overlap_flatten {b l : ℕ} (a : Spin (Fin b × Fin l)) (x : Spin (Fin (b*l))) :
    overlap (a ∘ finProdFinEquiv.symm) x =
      ∑ i : Fin b × Fin l, sign (a i)*sign (x (finProdFinEquiv i)) := by
  unfold overlap
  exact (finProdFinEquiv.sum_comp (fun j => sign (a (finProdFinEquiv.symm j))*sign (x j))).symm.trans
    (by simp)

#print axioms flattenSample_actual
#print axioms block_mean_in
end NishimoriOrder

namespace NishimoriOrder
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

def blockFail {n : ℕ} (s : ℝ) (est : (LocalEdge n → ℝ) → Spin (Fin n)) (x : Spin (Fin n)) :=
  {y | |overlap (est y) x| < (n:ℝ)*s}

theorem blockFail_measurable {n : ℕ} (s : ℝ) {est : (LocalEdge n → ℝ) → Spin (Fin n)}
    (H : Measurable est) (x : Spin (Fin n)) : MeasurableSet (blockFail s est x) := by
  exact measurableSet_lt ((measurable_of_finite (fun a => |overlap a x|)).comp H) measurable_const

private theorem budget_overlap_arith {b l s d B : ℝ}
    (hB : B ≤ d*b) (hb : 0≤b) (hl : 0≤l) (hd : 0≤d) (hs : -1≤s) (hs' : s≤1) :
    b*l*(s-2*d) ≤ b*l*s - B*l*(s+1) := by
  have U := mul_le_mul_of_nonneg_right hB (mul_nonneg hl (show 0≤s+1 by linarith))
  have V := mul_le_mul_of_nonneg_right (show s+1≤2 by linarith) (mul_nonneg (mul_nonneg hd hb) hl)
  have P : B*l*(s+1) ≤ d*b*l*(s+1) := by convert U using 1 <;> ring
  have Q : d*b*l*(s+1) ≤ 2*d*b*l := by convert V using 1 <;> ring
  linarith only [P.trans Q, show b*l*(s-2*d) = b*l*s-2*d*b*l by ring]

set_option maxHeartbeats 400000 in
theorem blockFail_succ_bound (k : ℕ) {α β : ℝ} (hα : 0≤α) (hβ : 0≤β)
    (ht : neededTailLog k ≤ β^2 * edgeScale α k)
    (IH : ∀ x : Spin (Fin (length k)),
      gaussianVector (blockMean α β x) (blockFail (sigma k) (blockEstimator α k) x) ≤
        ENNReal.ofReal (badProb k))
    (x : Spin (Fin (length (k+1)))) :
    gaussianVector (blockMean α β x) (blockFail (sigma (k+1)) (blockEstimator α (k+1)) x) ≤
      ENNReal.ofReal (badProb (k+1)) := by
  let b := branching k
  let l := length k
  let s := sigma k
  let est := blockEstimator α k
  let u : Fin b → Spin (Fin l) := fun i j => x (finProdFinEquiv (i,j))
  let m : SplitEdge b l → ℝ := blockMean α β x ∘ (splitActualEdges b l).symm
  let F := fun y : LocalEdge (b*l) → ℝ => splitSample (fun e => y ((splitActualEdges b l).symm e))
  let A := (Prod.fst ⁻¹' badBlock s est u (badCap k)) ∪ anyBadCross α s crossDistance est u
  have hm : MeasurePreserving F (gaussianVector (blockMean α β x)) ((pastLaw m).prod (freshLaw m)) :=
    flattenSample_actual _
  have he : Measurable est := blockEstimator_measurable α k
  have hA : MeasurableSet A := (badBlock_measurable s est he u _).preimage measurable_fst |>.union
    (MeasurableSet.iUnion fun j => (badCrossSet_measurable α s crossDistance est he u j).preimage
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)))
  have Hsub : blockFail (sigma (k+1)) (blockEstimator α (k+1)) x ⊆ F ⁻¹' A := by
    intro y hy
    by_contra hn
    let p := F y
    have N₁ : p.1 ∉ badBlock s est u (badCap k) := fun h => hn (Or.inl h)
    have N₂ (j : LocalEdge b) : (p.1,p.2 j) ∉ badCrossSet α s crossDistance est u j :=
      fun h => hn (Or.inr (Set.mem_iUnion.mpr ⟨j,h⟩))
    let B := NishimoriMerge.size (fun i => !goodChild s est u p.1 i)
    have hBN : B < (badCap k:ℕ) := by
      dsimp only [B]
      rw [badCount_eq]
      exact_mod_cast lt_of_not_ge N₁
    have hB : (B:ℝ) ≤ eta k*(b:ℝ) := by rw [← badCap_eq]; exact_mod_cast hBN.le
    have hbig : 3*B < (b:ℤ) := by
      have hi : (0:ℝ)<b := by exact_mod_cast branching_pos k
      have H := mul_le_mul_of_nonneg_right (eta_bounds k).2 hi.le
      exact_mod_cast (show (3:ℝ)*(B:ℝ) < (b:ℝ) by linarith)
    have H := noBadCross_merge α s crossDistance est u p hbig N₂
    have HY : sampleJoin p = (fun e => y ((splitActualEdges b l).symm e)) := by
      funext e
      rcases e with ⟨i,e⟩|⟨i,e⟩ <;> rfl
    rw [HY] at H
    have J : (b:ℝ)*l*(sigma (k+1)) ≤ (b:ℝ)*l*s - (B:ℝ)*l*(s+1) := by
      rw [sigma_next]
      change (b:ℝ)*l*(s-2*eta k) ≤ _
      exact budget_overlap_arith hB (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (eta_bounds k).1 (by linarith [(sigma_bounds k).1]) (sigma_bounds k).2
    have JH := J.trans H
    apply (not_lt_of_ge JH)
    change |overlap (blockEstimator α (k+1) y) x| < _ at hy
    change |overlap ((estimateChildren α crossDistance est (fun e => y ((splitActualEdges b l).symm e))) ∘ finProdFinEquiv.symm) x| < _ at hy
    rw [overlap_flatten] at hy
    change _ < ((b*l:ℕ):ℝ)*sigma (k+1) at hy
    push_cast at hy
    exact hy
  have bound := actual_round_bound (b:=b) (l:=l) (branching_pos k) (length_pos k) hα hβ
    (sigma_bounds k).1 crossDistance crossDistance_bounds est he u m (block_mean_cross α β x)
    (ENNReal.ofReal (badProb k)) (fun i => blockFail s est (u i))
    (fun i => by ext y; simp [s,blockFail,overlap,corrOverlap,sign])
    (fun i => by
      have Q := IH (u i)
      have E : (fun e => m (.inl (i,e))) = blockMean α β (u i) := funext (block_mean_in α β x i)
      rw [E]
      exact Q) (badCap k)
  refine (measure_mono Hsub).trans ?_
  have EQ := Measure.map_apply (μ:=gaussianVector (blockMean α β x)) hm.measurable hA
  rw [hm.map_eq] at EQ
  rw [← EQ]
  refine bound.trans ?_
  have K : ((b:ℝ≥0∞) * ENNReal.ofReal (badProb k))^(badCap k) ≤ ENNReal.ofReal (badProb (k+1)/2) := by
    have X := ENNReal.ofReal_le_ofReal (bad_child_budget k)
    have hP : (0:ℝ)≤(branching k : ℝ)*badProb k := by unfold badProb; positivity
    rw [ENNReal.ofReal_pow hP, ENNReal.ofReal_mul (Nat.cast_nonneg _)] at X
    simpa [b,badCap] using X
  have L : (b:ℝ≥0∞)^2 * ENNReal.ofReal (Real.exp (-(β^2*((l:ℝ)^(2-α)/(b:ℝ)^α)))) ≤
      ENNReal.ofReal (badProb (k+1)/2) := by
    have X := ENNReal.ofReal_le_ofReal (cross_union_budget k _ ht)
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (Nat.cast_nonneg _)] at X
    simpa [b,l,edgeScale] using X
  refine (add_le_add K L).trans ?_
  rw [← ENNReal.ofReal_add (by unfold badProb; positivity) (by unfold badProb; positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

theorem actual_block_failure {α β : ℝ} (ha : 0≤α) (hb : 0≤β)
    (h : ∀ k, neededTailLog k ≤ β^2*edgeScale α k) (k : ℕ) :
    ∀ x : Spin (Fin (length k)),
      gaussianVector (blockMean α β x) (blockFail (sigma k) (blockEstimator α k) x) ≤ ENNReal.ofReal (badProb k) := by
  induction k with
  | zero =>
    intro x
    have H : blockFail (sigma 0) (blockEstimator α 0) x = ∅ := by
      ext y
      simp [blockFail,length,sigma,errorFraction,overlap,blockEstimator]
    simp [H]
  | succ k IH => exact blockFail_succ_bound k ha hb (h k) IH

#print axioms actual_block_failure
end NishimoriOrder
