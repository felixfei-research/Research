import ASEP1DLabQuadraticVariance
import ASEP1DLineArbitrarySwapEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
def labAdjacentDistance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace) (x:ℤ):ℝ:=
  linePermDistance ρ hρ hρ1 F (Equiv.swap x (x+1))
theorem labAdjacentDistance_nonneg (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace) (x:ℤ):0≤labAdjacentDistance ρ hρ hρ1 F x:=norm_nonneg _
theorem labSwapDistance_localSum (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace) (i:ℤ) (n:ℕ):
    linePermDistance ρ hρ hρ1 F (Equiv.swap i (i+n))≤2*∑k∈Finset.range n,labAdjacentDistance ρ hρ hρ1 F (i+k):=by
  induction n with
  | zero=>
    simp only [Nat.cast_zero,add_zero,Equiv.swap_self,Finset.range_zero,Finset.sum_empty,mul_zero]
    unfold linePermDistance
    have H:lineCylinderPerm F (Equiv.refl ℤ)=F:=by apply Subtype.ext;rfl
    rw [H,sub_self,map_zero,norm_zero]
  | succ n ih=>
    by_cases hn:n=0
    · subst n
      simpa [labAdjacentDistance] using (show labAdjacentDistance ρ hρ hρ1 F i≤2*labAdjacentDistance ρ hρ hρ1 F i by linarith [labAdjacentDistance_nonneg ρ hρ hρ1 F i])
    · let j:ℤ:=i+n
      have hij:i≠j:=by unfold j;omega
      have hik:i≠j+1:=by unfold j;omega
      have H:=Equiv.swap_mul_swap_mul_swap (x:=i) (y:=j) (z:=j+1) hij hik
      rw [Equiv.swap_comm (j+1) i] at H
      have hE:i+(n+1:ℕ)=j+1:=by unfold j;push_cast;ring
      rw [hE,←H,Finset.sum_range_succ]
      calc
        _≤linePermDistance ρ hρ hρ1 F (Equiv.swap j (j+1)*Equiv.swap i j)+linePermDistance ρ hρ hρ1 F (Equiv.swap j (j+1)):=linePermDistance_mul ..
        _≤(labAdjacentDistance ρ hρ hρ1 F j+2*∑k∈Finset.range n,labAdjacentDistance ρ hρ hρ1 F (i+k))+labAdjacentDistance ρ hρ hρ1 F j:=add_le_add ((linePermDistance_mul ..).trans (add_le_add le_rfl ih)) le_rfl
        _=_:=by unfold j;ring
theorem labSwapDistance_interval (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace) (a b i j:ℤ) (hi:i∈Finset.Icc a b) (hj:j∈Finset.Icc a b):
    linePermDistance ρ hρ hρ1 F (Equiv.swap i j)≤2*∑x∈Finset.Ico a b,labAdjacentDistance ρ hρ hρ1 F x:=by
  have hii:=Finset.mem_Icc.mp hi
  have hjj:=Finset.mem_Icc.mp hj
  have H(x y:ℤ)(hx:x∈Finset.Icc a b)(hy:y∈Finset.Icc a b)(hxy:x≤y):
      linePermDistance ρ hρ hρ1 F (Equiv.swap x y)≤2*∑z∈Finset.Ico a b,labAdjacentDistance ρ hρ hρ1 F z:=by
    let n:ℕ:=(y-x).toNat
    have he:(n:ℤ)=y-x:=Int.toNat_of_nonneg (by omega)
    have hEq:x+(n:ℤ)=y:=by omega
    have h:=labSwapDistance_localSum ρ hρ hρ1 F x n
    rw [hEq] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    let e:ℕ↪ℤ:=⟨fun k=>x+(k:ℤ),by intro u v E;change x+(u:ℤ)=x+(v:ℤ) at E;omega⟩
    have hm:((Finset.range n).map e)⊆Finset.Ico a b:=by
      intro z hz
      obtain ⟨k,hk,rfl⟩:=Finset.mem_map.mp hz
      have hk':k<n:=Finset.mem_range.mp hk
      obtain ⟨ha,hb⟩:=Finset.mem_Icc.mp hx
      obtain ⟨hc,hd⟩:=Finset.mem_Icc.mp hy
      apply Finset.mem_Ico.mpr
      change a≤x+(k:ℤ)∧x+(k:ℤ)<b
      omega
    have hsum:=Finset.sum_le_sum_of_subset_of_nonneg hm (fun x hx hxm=>labAdjacentDistance_nonneg ρ hρ hρ1 F x)
    rw [Finset.sum_map] at hsum
    exact hsum
  by_cases hij:i≤j
  · exact H i j hi hj hij
  · rw [Equiv.swap_comm]
    exact H j i hj hi (by omega)
#print axioms labAdjacentDistance_nonneg
#print axioms labSwapDistance_localSum
#print axioms labSwapDistance_interval
end
end ASEP1D
