import ASEP1DGapCoordinateDecode
import ASEP1DDeterministicRootedLabel
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem gapPosition_strictMono (g:ℤ→ℕ):StrictMono (gapPosition g):=by
  apply strictMono_int_of_lt_succ
  intro j
  have H:=gapPosition_step g j
  have h:0≤(g j:ℤ):=Int.ofNat_nonneg _
  omega
theorem gapPosition_ofNat_ge (g:ℤ→ℕ) (n:ℕ):(n:ℤ)≤gapPosition g n:=by
  induction n with
  | zero=>simp [gapPosition_zero]
  | succ n ih=>
    have H:=gapPosition_step g n
    have h:0≤(g (n:ℤ):ℤ):=Int.ofNat_nonneg _
    push_cast;omega
theorem gapPosition_negSucc_le (g:ℤ→ℕ) (n:ℕ):gapPosition g (Int.negSucc n)≤Int.negSucc n:=by
  induction n with
  | zero=>
    have H:=gapPosition_step g (Int.negSucc 0)
    rw [show Int.negSucc 0+1=0 by decide,gapPosition_zero] at H
    have h:0≤(g (Int.negSucc 0):ℤ):=Int.ofNat_nonneg _
    omega
  | succ n ih=>
    have H:=gapPosition_step g (Int.negSucc (n+1))
    rw [show Int.negSucc (n+1)+1=Int.negSucc n by omega] at H
    have h:0≤(g (Int.negSucc (n+1)):ℤ):=Int.ofNat_nonneg _
    omega
theorem gapDecode_palm_iff (g:ℤ→ℕ) (x:ℤ):palmOccupation (gapDecode g) x=true↔∃j:ℤ,gapPosition g j=x:=by
  by_cases h:x=0
  · subst x
    simp [palmOccupation]
    exact ⟨0,gapPosition_zero g⟩
  · unfold palmOccupation gapDecode
    rw [if_neg h,unsqueeze_squeeze _ h]
    split_ifs <;> simp_all
theorem gapDecode_twoSided (g:ℤ→ℕ):labTwoSided (gapDecode g):=by
  constructor
  · intro k
    let n:ℕ:=(max k 0).toNat+2
    let x:=gapPosition g n
    have H:=gapPosition_ofNat_ge g n
    have E:((max k 0).toNat:ℤ)=max k 0:=Int.toNat_of_nonneg (by omega)
    have Hx:(n:ℤ)≤x:=H
    have hn:(n:ℤ)=max k 0+2:=by unfold n;push_cast;rw [E]
    have hx:0<x:=by omega
    refine ⟨x-1,by omega,?_⟩
    unfold gapDecode
    have he:unsqueeze (x-1)=x:=by unfold unsqueeze;rw [if_pos (by omega)];omega
    rw [he,if_pos ⟨(n:ℤ),rfl⟩]
  · intro k
    let n:ℕ:=(max (-k) 0).toNat+1
    let x:=gapPosition g (Int.negSucc n)
    have H:=gapPosition_negSucc_le g n
    have E:((max (-k) 0).toNat:ℤ)=max (-k) 0:=Int.toNat_of_nonneg (by omega)
    have hx:x<0:=by unfold x;omega
    refine ⟨x,by unfold x n;dsimp [n] at H;omega,?_⟩
    unfold gapDecode unsqueeze
    rw [if_neg (not_le.mpr hx),if_pos ⟨Int.negSucc n,rfl⟩]
theorem gapPosition_between_decode_vacant (g:ℤ→ℕ) (j x:ℤ) (h1:gapPosition g j<x) (h2:x<gapPosition g (j+1)):
    palmOccupation (gapDecode g) x=false:=by
  by_contra! h
  have H:palmOccupation (gapDecode g) x=true:=by cases E:palmOccupation (gapDecode g) x<;>simp_all
  obtain ⟨i,hi⟩:=(gapDecode_palm_iff g x).mp H
  have hi1:j < i :=(gapPosition_strictMono g).lt_iff_lt.mp (by rw [hi];exact h1)
  have hi2:i < j+1 :=(gapPosition_strictMono g).lt_iff_lt.mp (by rw [hi];exact h2)
  omega
#print axioms gapPosition_strictMono
#print axioms gapPosition_ofNat_ge
#print axioms gapPosition_negSucc_le
#print axioms gapDecode_palm_iff
#print axioms gapDecode_twoSided
#print axioms gapPosition_between_decode_vacant
end
end ASEP1D
