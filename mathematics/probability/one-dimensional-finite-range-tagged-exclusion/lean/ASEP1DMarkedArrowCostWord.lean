import ASEP1DLocalMarkedGapPath
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def markedArrowPermutation (u z:ℤ):ℤ≃ℤ:=
  if u=0 then if hz:z≠0 then taggedArrowPermutation z hz else Equiv.refl _ else Equiv.swap (squeeze u) (squeeze (u+z))
theorem markedArrowUpdate_gatedPerm (η:ℤ→Bool) (u z:ℤ) (hz:z≠0)
    (hu:palmOccupation η u=true) (hv:palmOccupation η (u+z)=false):
    markedArrowUpdate u z η=η ∘ markedArrowPermutation u z:=by
  unfold markedArrowUpdate markedArrowPermutation
  by_cases hU:u=0
  · subst u
    simp only [if_pos rfl,dif_pos hz]
    exact tagUpdate_gatedPerm z hz η (by simpa [palmOccupation,hz] using hv)
  · rw [if_neg hU,if_neg hU]
    have hV:u+z≠0:=by intro H;rw [H] at hv;simp [palmOccupation] at hv
    have h1:η (squeeze u)=true:=by simpa [palmOccupation,hU] using hu
    have h2:η (squeeze (u+z))=false:=by simpa [palmOccupation,hV] using hv
    have hGate:bulkGate z u η=true:=by simp [bulkGate,hU,show u≠ -z by omega,h1,h2]
    exact bulkUpdate_gatedPerm z u η hGate
def localArrowAlphabet (B:ℤ):Finset (ℤ×ℤ):=Finset.Icc (-B) B ×ˢ ({-2,-1,1,2}:Finset ℤ)
theorem localArrowAlphabet_mem (B u z:ℤ): (u,z)∈localArrowAlphabet B↔|u|≤B∧0 < |z|∧|z|≤2:=by
  unfold localArrowAlphabet
  rw [Finset.mem_product,Finset.mem_Icc,←abs_le]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨hu,hz⟩
    rcases hz with rfl|rfl|rfl|rfl<;>exact ⟨hu,by norm_num,by norm_num⟩
  · rintro ⟨hu,h0,hz⟩
    refine ⟨hu,?_⟩
    by_cases H:0≤z
    · rw [abs_of_nonneg H] at h0 hz;omega
    · rw [abs_of_neg (lt_of_not_ge H)] at h0 hz;omega
def localWordCost (B:ℤ) (F:(ℤ→Bool)→ℝ) : ℕ→(ℤ→Bool)→ℝ
  | 0,_=>0
  | n+1,η=>∑e∈localArrowAlphabet B,(markedArrowCost e.1 e.2 F η+localWordCost B F n (η ∘ markedArrowPermutation e.1 e.2))
theorem localWordCost_nonneg (B:ℤ) (F:(ℤ→Bool)→ℝ) (n:ℕ) (η:ℤ→Bool):0≤localWordCost B F n η:=by
  induction n generalizing η with
  | zero=>norm_num [localWordCost]
  | succ n ih=>exact Finset.sum_nonneg fun e he=>add_nonneg (sq_nonneg _) (ih _)
theorem localWordCost_monotone (B:ℤ) (F:(ℤ→Bool)→ℝ) (η:ℤ→Bool):Monotone (fun n=>localWordCost B F n η):=by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing η with
  | zero=>exact localWordCost_nonneg _ _ _ _
  | succ n ih=>
    simp only [localWordCost]
    exact Finset.sum_le_sum fun e he=>add_le_add_left (ih _) _
theorem localMarkedGapPath_cost (B:ℤ) (F:(ℤ→Bool)→ℝ) {g h:ℤ→ℕ} {n:ℕ} (H:LocalMarkedGapPath B g h n):
    (F (gapDecode h)-F (gapDecode g))^2≤(2:ℝ)^n*localWordCost B F n (gapDecode g):=by
  induction H with
  | nil=>simp [localWordCost]
  | @cons g h k n H1 H2 ih=>
    obtain ⟨u,z,hu,hz,hz2,hg1,hg2,he⟩:=H1
    have hz0:z≠0:=by intro E;rw [E,abs_zero] at hz;omega
    have he':gapDecode h=gapDecode g ∘ markedArrowPermutation u z:=he.trans (markedArrowUpdate_gatedPerm _ _ _ hz0 hg1 hg2)
    have hm:(u,z)∈localArrowAlphabet B:=(localArrowAlphabet_mem B u z).mpr ⟨hu,hz,hz2⟩
    have Hterm:markedArrowCost u z F (gapDecode g)+localWordCost B F n (gapDecode h)≤localWordCost B F (n+1) (gapDecode g):=by
      rw [he',localWordCost]
      exact Finset.single_le_sum (f:=fun e=>markedArrowCost e.1 e.2 F (gapDecode g)+localWordCost B F n (gapDecode g ∘ markedArrowPermutation e.1 e.2)) (fun e he=>add_nonneg (sq_nonneg _) (localWordCost_nonneg _ _ _ _)) hm
    have Hcost:(F (gapDecode h)-F (gapDecode g))^2=markedArrowCost u z F (gapDecode g):=by rw [he];rfl
    have Hsq:(F (gapDecode k)-F (gapDecode g))^2≤2*((F (gapDecode k)-F (gapDecode h))^2+(F (gapDecode h)-F (gapDecode g))^2):=by
      nlinarith [sq_nonneg ((F (gapDecode k)-F (gapDecode h))-(F (gapDecode h)-F (gapDecode g)))]
    have Hpow:1≤(2:ℝ)^n:=one_le_pow₀ (by norm_num)
    calc
      _≤2*((2:ℝ)^n*localWordCost B F n (gapDecode h)+markedArrowCost u z F (gapDecode g)):=by rw [Hcost] at Hsq;linarith
      _≤2*((2:ℝ)^n*localWordCost B F n (gapDecode h)+(2:ℝ)^n*markedArrowCost u z F (gapDecode g)):=by
        gcongr
        exact le_mul_of_one_le_left (sq_nonneg _) Hpow
      _=(2:ℝ)^(n+1)*(markedArrowCost u z F (gapDecode g)+localWordCost B F n (gapDecode h)):=by rw [pow_succ];ring
      _≤_:=mul_le_mul_of_nonneg_left Hterm (by positivity)
#print axioms markedArrowUpdate_gatedPerm
#print axioms localArrowAlphabet_mem
#print axioms localWordCost_nonneg
#print axioms localWordCost_monotone
#print axioms localMarkedGapPath_cost
end
end ASEP1D
