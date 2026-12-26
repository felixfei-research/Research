import LondonActualPhysicalFarPairs
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

/-- A bin of integer width m, with the same offset q at every label. -/
def londonBin (m q a:ℤ):ℤ:=(a+q)/m

/-- Exact discrete substitute for continuous uniform translated grid:
for nearby integer labels at most their distance many offsets separate them.
Works also for negative coordinates and equality at cell boundaries. -/
theorem actual_london_offset_bad_count {m:ℤ}(hm:0<m)(a b:ℤ):
    ((Finset.Ico 0 m).filter (fun q=>londonBin m q a≠londonBin m q b)).card ≤ (b-a).natAbs:=by
  classical
  wlog hab:a≤b generalizing a b
  · have H:=this b a (by omega)
    have hF:(Finset.Ico 0 m).filter (fun q=>londonBin m q a≠londonBin m q b)=
      (Finset.Ico 0 m).filter (fun q=>londonBin m q b≠londonBin m q a):=by ext q; simp [ne_comm]
    rw [hF]
    have he:(b-a).natAbs=(a-b).natAbs:=by omega
    rwa [he]
  have hc:((Finset.Ico (m-(b-a)) m).card)=(b-a).natAbs:=by
    rw [Int.card_Ico]
    omega
  rw [←hc]
  apply Finset.card_le_card_of_injOn (fun q:ℤ=>(a+q)%m)
  · intro q hq
    have hq':q∈(Finset.Ico 0 m).filter (fun q=>londonBin m q a≠londonBin m q b):=hq
    have hneq: (a+q)/m≠(b+q)/m:=(Finset.mem_filter.mp hq').2
    have hle:(a+q)/m≤(b+q)/m:=Int.ediv_le_ediv hm (by omega)
    have hlt: (a+q)/m+1≤(b+q)/m:=by omega
    have H: ((a+q)/m+1)*m≤b+q:=(Int.le_ediv_iff_mul_le hm).1 hlt
    rw [add_mul,one_mul,mul_comm ((a+q)/m) m] at H
    have H2:=Int.mul_ediv_add_emod (a+q) m
    show (a+q)%m∈Finset.Ico (m-(b-a)) m
    apply Finset.mem_Ico.mpr
    exact ⟨by omega,Int.emod_lt_of_pos _ hm⟩
  · intro q hq r hr H
    have hq':q∈(Finset.Ico 0 m).filter (fun q=>londonBin m q a≠londonBin m q b):=hq
    have hr':r∈(Finset.Ico 0 m).filter (fun q=>londonBin m q a≠londonBin m q b):=hr
    obtain ⟨hq0,hqm⟩:=Finset.mem_Ico.mp (Finset.mem_filter.mp hq').1
    obtain ⟨hr0,hrm⟩:=Finset.mem_Ico.mp (Finset.mem_filter.mp hr').1
    have H':=(Int.add_emod_eq_add_emod_right (-a)) H
    have Hq:(a+q)+(-a)=q:=by ring
    have Hr:(a+r)+(-a)=r:=by ring
    rw [Hq,Hr,Int.emod_eq_of_lt hq0 hqm,Int.emod_eq_of_lt hr0 hrm] at H'
    exact H'

/-- Rounding real labels down to integer grid coordinates increases
absolute separation by at most one. -/
theorem actual_london_floor_diff (u v:ℝ):
    (((⌊v⌋-⌊u⌋).natAbs:ℕ):ℝ) ≤ |v-u|+1:=by
  have H:(|(⌊v⌋:ℤ)-(⌊u⌋:ℤ)|:ℤ)=(⌊v⌋-⌊u⌋).natAbs:=by
    by_cases h:0≤(⌊v⌋:ℤ)-(⌊u⌋:ℤ)
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos (le_of_not_ge h)]; omega
  rw [←Int.cast_natCast (R:=ℝ),←H,Int.cast_abs,Int.cast_sub]
  apply abs_le.mpr
  constructor
  · have Hu:=Int.floor_le u
    have Hv:=Int.lt_floor_add_one v
    have H': -|v-u|≤v-u:=neg_abs_le _
    linarith
  · have Hu:=Int.lt_floor_add_one u
    have Hv:=Int.floor_le v
    have H':v-u≤|v-u|:=le_abs_self _
    linarith

variable {S:Type*} [Fintype S] [DecidableEq S]

/-- Weighted averaging gives one common offset retaining almost all of
any finite set of short weighted edges. Weights may include arbitrary
zero masks so only genuinely retained physical edges matter. -/
theorem actual_london_common_weighted_offset (a:S→ℤ)(w:S→S→ℝ)
    (hw:∀i j,0≤w i j){D:ℝ}
    (hD:∀i j,0<w i j→((a j-a i).natAbs:ℝ)≤D)
    {m:ℤ}(hm:0<m):
    ∃q:ℤ,q∈Finset.Ico 0 m ∧
       (∑i,∑j,if londonBin m q (a i)≠londonBin m q (a j) then w i j else 0)
           ≤ D/(m:ℝ)*(∑i,∑j,w i j):=by
  classical
  let T:=Finset.Ico 0 m
  let g:=fun q:ℤ=>∑i,∑j,if londonBin m q (a i)≠londonBin m q (a j) then w i j else 0
  have hT:T.Nonempty:=⟨0,Finset.mem_Ico.mpr ⟨le_rfl,hm⟩⟩
  have hTcard:(T.card:ℝ)=(m:ℝ):=by
    have H:T.card=m.toNat:=by simp [T,Int.card_Ico]
    rw [H,←Int.cast_natCast (R:=ℝ),Int.toNat_of_nonneg hm.le]
  have hsum: (∑q∈T,g q) ≤ D*(∑i,∑j,w i j):=by
    unfold g
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s:=T)]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    by_cases H:w i j=0
    · simp [H]
    · have Hpos:0<w i j:=lt_of_le_of_ne (hw i j) (fun he=>H he.symm)
      apply mul_le_mul_of_nonneg_right _ (hw i j)
      have Hc:=actual_london_offset_bad_count hm (a i) (a j)
      exact (by exact_mod_cast Hc : (↑(Finset.filter (fun q=>londonBin m q (a i)≠londonBin m q (a j)) T).card:ℝ)≤↑(a j-a i).natAbs).trans (hD i j Hpos)
  let C:=D/(m:ℝ)*(∑i,∑j,w i j)
  have hCm:∑q∈T, C = D*(∑i,∑j,w i j):=by
    rw [Finset.sum_const,nsmul_eq_mul,hTcard]
    have hn:(m:ℝ)≠0:=by exact_mod_cast (ne_of_gt hm)
    unfold C
    field_simp
  obtain ⟨q,hq,H⟩:=Finset.exists_le_of_sum_le hT (hsum.trans_eq hCm.symm)
  exact ⟨q,hq,H⟩

#print axioms actual_london_offset_bad_count
#print axioms actual_london_floor_diff
#print axioms actual_london_common_weighted_offset
end
end LondonLower
