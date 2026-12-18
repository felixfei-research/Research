import NashInduct

noncomputable section
namespace NishimoriOrder
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

def partialEstimator (α : ℝ) (k b : ℕ) (y : LocalEdge (b*length k) → ℝ) :
    Spin (Fin (b*length k)) := fun i =>
  estimateChildren α crossDistance (blockEstimator α k)
    (fun e => y ((splitActualEdges b (length k)).symm e)) (finProdFinEquiv.symm i)

theorem partialEstimator_measurable (α : ℝ) (k b : ℕ) : Measurable (partialEstimator α k b) := by
  apply measurable_pi_lambda
  intro i
  exact (measurable_pi_apply (finProdFinEquiv.symm i)).comp
    ((estimateChildren_measurable α crossDistance _ (blockEstimator_measurable α k)).comp
      (measurable_pi_lambda _ (fun e => measurable_pi_apply ((splitActualEdges b (length k)).symm e))))

private theorem budget_overlap_arith {b l s d B : ℝ}
    (hB : B ≤ d*b) (hb : 0≤b) (hl : 0≤l) (hd : 0≤d) (hs : -1≤s) (hs' : s≤1) :
    b*l*(s-2*d) ≤ b*l*s - B*l*(s+1) := by
  have U := mul_le_mul_of_nonneg_right hB (mul_nonneg hl (show 0≤s+1 by linarith))
  have V := mul_le_mul_of_nonneg_right (show s+1≤2 by linarith) (mul_nonneg (mul_nonneg hd hb) hl)
  have P : B*l*(s+1) ≤ d*b*l*(s+1) := by convert U using 1 <;> ring
  have Q : d*b*l*(s+1) ≤ 2*d*b*l := by convert V using 1 <;> ring
  linarith only [P.trans Q, show b*l*(s-2*d) = b*l*s-2*d*b*l by ring]

set_option maxHeartbeats 400000 in
theorem partialRound_failure (k b t : ℕ) {α β : ℝ} (hα : 0≤α) (hβ : 0≤β)
    (hb : 0<b)
    (hcount : ∀ z : ℕ, z < t → (z:ℝ) ≤ eta k*b)
    (IH : ∀ x : Spin (Fin (length k)),
      gaussianVector (blockMean α β x) (blockFail (sigma k) (blockEstimator α k) x) ≤
        ENNReal.ofReal (badProb k))
    (x : Spin (Fin (b*length k))) :
    gaussianVector (blockMean α β x) (blockFail (sigma (k+1))
      (partialEstimator α k b) x) ≤
      ((b:ℝ≥0∞)*ENNReal.ofReal (badProb k))^t + (b:ℝ≥0∞)^2 *
        ENNReal.ofReal (Real.exp (-(β^2*((length k:ℝ)^(2-α)/(b:ℝ)^α)))) := by
  let l := length k
  let s := sigma k
  let est := blockEstimator α k
  let u : Fin b → Spin (Fin l) := fun i j => x (finProdFinEquiv (i,j))
  let m : SplitEdge b l → ℝ := blockMean α β x ∘ (splitActualEdges b l).symm
  let F := fun y : LocalEdge (b*l) → ℝ => splitSample (fun e => y ((splitActualEdges b l).symm e))
  let A := (Prod.fst ⁻¹' badBlock s est u t) ∪ anyBadCross α s crossDistance est u
  have hm : MeasurePreserving F (gaussianVector (blockMean α β x)) ((pastLaw m).prod (freshLaw m)) :=
    flattenSample_actual _
  have he : Measurable est := blockEstimator_measurable α k
  have hA : MeasurableSet A := (badBlock_measurable s est he u _).preimage measurable_fst |>.union
    (MeasurableSet.iUnion fun j => (badCrossSet_measurable α s crossDistance est he u j).preimage
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)))
  have Hsub : blockFail (sigma (k+1)) (partialEstimator α k b) x ⊆ F ⁻¹' A := by
    intro y hy
    by_contra hn
    let p := F y
    have N₁ : p.1 ∉ badBlock s est u t := fun h => hn (Or.inl h)
    have N₂ (j : LocalEdge b) : (p.1,p.2 j) ∉ badCrossSet α s crossDistance est u j :=
      fun h => hn (Or.inr (Set.mem_iUnion.mpr ⟨j,h⟩))
    let B := NishimoriMerge.size (fun i => !goodChild s est u p.1 i)
    have hBN : B < t := by
      dsimp only [B]
      rw [badCount_eq]
      exact_mod_cast lt_of_not_ge N₁
    have hB0 : (0:ℤ)≤B := NishimoriMerge.size_nonneg _
    have hBt : B.toNat < t := by
      have hE := Int.toNat_of_nonneg hB0
      exact_mod_cast (show (B.toNat:ℤ)<t by rw [hE]; exact hBN)
    have hB : (B:ℝ) ≤ eta k*(b:ℝ) := by
      have HH := hcount B.toNat hBt
      rw [← Int.toNat_of_nonneg hB0]
      exact_mod_cast HH
    have hbig : 3*B < (b:ℤ) := by
      have hi : (0:ℝ)<b := by exact_mod_cast hb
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
    change |overlap (partialEstimator α k b y) x| < _ at hy
    change |overlap ((estimateChildren α crossDistance est (fun e => y ((splitActualEdges b l).symm e))) ∘ finProdFinEquiv.symm) x| < _ at hy
    rw [overlap_flatten] at hy
    change _ < ((b*l:ℕ):ℝ)*sigma (k+1) at hy
    push_cast at hy
    exact hy
  have bound := actual_round_bound (b:=b) (l:=l) hb (length_pos k) hα hβ
    (sigma_bounds k).1 crossDistance crossDistance_bounds est he u m (block_mean_cross α β x)
    (ENNReal.ofReal (badProb k)) (fun i => blockFail s est (u i))
    (fun i => by ext y; simp [s,blockFail,overlap,corrOverlap,sign])
    (fun i => by
      have Q := IH (u i)
      have E : (fun e => m (.inl (i,e))) = blockMean α β (u i) := funext (block_mean_in α β x i)
      rw [E]
      exact Q) t
  refine (measure_mono Hsub).trans ?_
  have EQ := Measure.map_apply (μ:=gaussianVector (blockMean α β x)) hm.measurable hA
  rw [hm.map_eq] at EQ
  rw [← EQ]
  exact bound

#print axioms partialRound_failure
end NishimoriOrder
