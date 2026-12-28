import ASEPActualOriginFillEnergy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def scalarSquareMass (r:Site→ℝ):ℝ≥0∞:=∑' x:Site,ENNReal.ofReal (r x)^2

theorem actualOriginFilledMass (r:Site→ℝ) (hr:∀ x,0≤r x)
    (hM:scalarSquareMass r≠⊤):
    scalarSquareMass (actualOriginFilled r)≤2*scalarSquareMass r:=by
  let M:=scalarSquareMass r
  have hb:∀ x:Site,(r x)^2≤M.toReal:=by
    intro x
    have h:=ENNReal.le_tsum (f:=fun x:Site=>ENNReal.ofReal (r x)^2) x
    have hh:=ENNReal.toReal_mono hM h
    rw [ENNReal.toReal_pow,ENNReal.toReal_ofReal (hr x)] at hh
    exact hh
  have hm:(actualOriginFilled r (0,0))^2≤M.toReal:=by
    have h1:=hb (1,0);have h2:=hb (-1,0);have h3:=hb (0,1);have h4:=hb (0,-1)
    change ((r (1,0)+r (-1,0)+r (0,1)+r (0,-1))/4)^2≤M.toReal
    nlinarith [sq_nonneg (r (1,0)-r (-1,0)),sq_nonneg (r (1,0)-r (0,1)),sq_nonneg (r (1,0)-r (0,-1)),sq_nonneg (r (-1,0)-r (0,1)),sq_nonneg (r (-1,0)-r (0,-1)),sq_nonneg (r (0,1)-r (0,-1))]
  have hnon:∀ x:Site,0≤actualOriginFilled r x:=by
    intro x;unfold actualOriginFilled
    split_ifs
    · exact div_nonneg (add_nonneg (add_nonneg (add_nonneg (hr _) (hr _)) (hr _)) (hr _)) (by norm_num)
    · exact hr _
  have hh:ENNReal.ofReal (actualOriginFilled r (0,0))^2≤M:=by
    rw [←ENNReal.ofReal_pow (hnon _) 2]
    exact (ENNReal.ofReal_le_ofReal hm).trans (by rw [ENNReal.ofReal_toReal hM])
  unfold scalarSquareMass
  have he:∀ x:Site,ENNReal.ofReal (actualOriginFilled r x)^2≤ENNReal.ofReal (r x)^2+(if x=(0,0) then M else 0):=by
    intro x
    by_cases hz:x=(0,0)
    · subst x;rw [if_pos rfl]
      exact hh.trans (le_add_of_nonneg_left (zero_le _))
    · rw [if_neg hz];simp [actualOriginFilled,hz]
  apply (ENNReal.tsum_le_tsum he).trans
  rw [ENNReal.tsum_add]
  have hj:(∑' x:Site,if x=(0,0) then M else 0)=M:=by
    rw [tsum_eq_single (0,0) (fun x hx=>if_neg hx),if_pos rfl]
  rw [hj]
  change M+M≤2*M
  rw [two_mul]

#print axioms actualOriginFilledMass
end
end ASEPTwoPin
