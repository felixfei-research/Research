import ASEP1DMarkedSignedSimulate
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
def signedWordCost (S:Finset ℤ) (p:ℤ→ℝ) (B:ℤ) (F:(ℤ→Bool)→ℝ) : ℕ→(ℤ→Bool)→ℝ
  | 0,_=>0
  | n+1,η=>∑e∈signedArrowAlphabet S p B,(markedArrowCost e.1 e.2 F η+signedWordCost S p B F n (η ∘ markedArrowPermutation e.1 e.2))
theorem signedWordCost_nonneg (S:Finset ℤ) (p:ℤ→ℝ) (B:ℤ) (F:(ℤ→Bool)→ℝ) (n:ℕ) (η:ℤ→Bool):0≤signedWordCost S p B F n η:=by
  induction n generalizing η with
  | zero=>norm_num [signedWordCost]
  | succ n ih=>exact Finset.sum_nonneg fun e he=>add_nonneg (sq_nonneg _) (ih _)
theorem signedWordCost_monotone (S:Finset ℤ) (p:ℤ→ℝ) (B:ℤ) (F:(ℤ→Bool)→ℝ) (η:ℤ→Bool):Monotone (fun n=>signedWordCost S p B F n η):=by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing η with
  | zero=>exact signedWordCost_nonneg _ _ _ _ _ _
  | succ n ih=>
    simp only [signedWordCost]
    exact Finset.sum_le_sum fun e he=>add_le_add_left (ih _) _
theorem signedMarkedPath_cost (S:Finset ℤ) (p:ℤ→ℝ) (B:ℤ) (F:(ℤ→Bool)→ℝ) {g h:ℤ→Bool} {n:ℕ} (H:SignedMarkedPath S p B n g h):
    (F h-F g)^2≤(2:ℝ)^n*signedWordCost S p B F n g:=by
  induction H with
  | nil=>simp [signedWordCost]
  | @cons n g h k H1 H2 ih=>
    obtain ⟨u,z,hm,hz0,hg1,hg2,he⟩:=H1
    have he':h=g ∘ markedArrowPermutation u z:=he.trans (markedArrowUpdate_gatedPerm _ _ _ hz0 hg1 hg2)
    have Hterm:markedArrowCost u z F g+signedWordCost S p B F n h≤signedWordCost S p B F (n+1) g:=by
      rw [he',signedWordCost]
      exact Finset.single_le_sum (f:=fun e=>markedArrowCost e.1 e.2 F g+signedWordCost S p B F n (g ∘ markedArrowPermutation e.1 e.2)) (fun e he=>add_nonneg (sq_nonneg _) (signedWordCost_nonneg _ _ _ _ _ _)) hm
    have Hcost:(F h-F g)^2=markedArrowCost u z F g:=by rw [he];rfl
    have Hsq:(F k-F g)^2≤2*((F k-F h)^2+(F h-F g)^2):=by
      nlinarith [sq_nonneg ((F k-F h)-(F h-F g))]
    have Hpow:1≤(2:ℝ)^n:=one_le_pow₀ (by norm_num)
    calc
      _≤2*((2:ℝ)^n*signedWordCost S p B F n h+markedArrowCost u z F g):=by rw [Hcost] at Hsq;linarith
      _≤2*((2:ℝ)^n*signedWordCost S p B F n h+(2:ℝ)^n*markedArrowCost u z F g):=by
        gcongr
        exact le_mul_of_one_le_left (sq_nonneg _) Hpow
      _=(2:ℝ)^(n+1)*(markedArrowCost u z F g+signedWordCost S p B F n h):=by rw [pow_succ];ring
      _≤_:=mul_le_mul_of_nonneg_left Hterm (by positivity)
#print axioms signedWordCost_nonneg
#print axioms signedWordCost_monotone
#print axioms signedMarkedPath_cost
end
end ASEP1D
