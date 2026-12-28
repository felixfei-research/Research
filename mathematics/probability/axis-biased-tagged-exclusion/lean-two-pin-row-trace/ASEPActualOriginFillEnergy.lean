import ASEPActualFiberOriginFill
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualOriginRing_mean (r:Site→ℝ) (hE:actualFiberPuncturedEnergy r≠⊤):
    ∀ x:Site,neighbor (0,0) x→(actualOriginFilled r (0,0)-r x)^2≤64*(actualFiberPuncturedEnergy r).toReal:=by
  let E:ℝ:=(actualFiberPuncturedEnergy r).toReal
  have hE0:0≤E:=ENNReal.toReal_nonneg
  have h1:=actualOriginRing_near r hE (1,0) (by norm_num [neighbor])
  have h2:=actualOriginRing_near r hE (-1,0) (by norm_num [neighbor])
  have h3:=actualOriginRing_near r hE (0,1) (by norm_num [neighbor])
  have h4:=actualOriginRing_near r hE (0,-1) (by norm_num [neighbor])
  intro x hx
  have h5:=actualOriginRing_near r hE x hx
  let a:=r (1,0)
  let b:=r (-1,0)
  let c:=r (0,1)
  let d:=r (0,-1)
  let m:ℝ:=(a+b+c+d)/4
  have hm:(m-a)^2≤16*E:=by
    change (m-a)^2≤16*E
    have hJ:(m-a)^2≤((a-a)^2+(b-a)^2+(c-a)^2+(d-a)^2)/4:=by
      dsimp [m]
      nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]
    exact hJ.trans (by
      change ((a-a)^2+(b-a)^2+(c-a)^2+(d-a)^2)/4≤16*E
      dsimp [a,b,c,d,E] ;nlinarith)
  have he:(m-r x)^2≤2*((m-a)^2+(r x-a)^2):=by nlinarith [sq_nonneg (m-a+(r x-a))]
  have hf:=he.trans (by change 2*((m-a)^2+(r x-a)^2)≤64*E;exact (by dsimp [a,E] at *;nlinarith))
  simpa only [actualOriginFilled,if_pos rfl,m,a,b,c,d,E] using hf

set_option maxHeartbeats 1000000 in
theorem actualOriginFilledEnergy (r:Site→ℝ) (hE:actualFiberPuncturedEnergy r≠⊤):
    scalarDirectedEnergy (actualOriginFilled r)≤513*actualFiberPuncturedEnergy r:=by
  classical
  let E:=actualFiberPuncturedEnergy r
  let I:=incidentEdges (0,0)
  let P:=fun p:Site×Site=>if neighbor p.1 p.2∧p.1≠(0,0)∧p.2≠(0,0) then ENNReal.ofReal ((r p.1-r p.2)^2) else 0
  let J:=fun p:Site×Site=>if p∈I then 64*E else 0
  have h:∀ p,scalarDirectedEnergyTerm (actualOriginFilled r) p≤P p+J p:=by
    intro p
    unfold scalarDirectedEnergyTerm
    by_cases hn:neighbor p.1 p.2
    · rw [if_pos hn]
      by_cases hz:p.1=(0,0)∨p.2=(0,0)
      · have hi:p∈I:=incidentEdges_mem _ _ hn hz
        have hg:‖actualOriginFilled r p.1-actualOriginFilled r p.2‖^2≤64*E.toReal:=by
          rcases hz with h0|h0
          · have hne:p.2≠(0,0):=by intro h2;have HH:=hn;rw [h0,h2] at HH;norm_num [neighbor] at HH
            rw [h0,show actualOriginFilled r p.2=r p.2 by simp [actualOriginFilled,hne],Real.norm_eq_abs,sq_abs]
            exact actualOriginRing_mean r hE p.2 (h0 ▸ hn)
          · have hne:p.1≠(0,0):=by intro h1;have HH:=hn;rw [h1,h0] at HH;norm_num [neighbor] at HH
            rw [h0,show actualOriginFilled r p.1=r p.1 by simp [actualOriginFilled,hne],norm_sub_rev,Real.norm_eq_abs,sq_abs]
            exact actualOriginRing_mean r hE p.1 (h0 ▸ (neighbor_symm _ _).mp hn)
        have hg':(actualOriginFilled r p.1-actualOriginFilled r p.2)^2≤64*E.toReal:=by simpa [Real.norm_eq_abs,sq_abs] using hg
        have hh:=ENNReal.ofReal_le_ofReal hg'
        rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_toReal hE] at hh
        dsimp [J];rw [if_pos hi]
        rw [show ENNReal.ofReal (64:ℝ)=64 by norm_num] at hh
        exact hh.trans (by change 64*E≤P p+64*E; exact le_add_of_nonneg_left (zero_le _))
      · have h1:p.1≠(0,0):=fun h=>hz (Or.inl h)
        have h2:p.2≠(0,0):=fun h=>hz (Or.inr h)
        dsimp [P];rw [if_pos ⟨hn,h1,h2⟩]
        simp [actualOriginFilled,h1,h2]
    · rw [if_neg hn];exact zero_le _
  unfold scalarDirectedEnergy
  apply (ENNReal.tsum_le_tsum h).trans
  rw [ENNReal.tsum_add]
  have he:(∑' p,P p)=E:=rfl
  rw [he]
  have hJ:(∑' p,J p)≤8*(64*E):=by
    rw [tsum_eq_sum (s:=I) (fun p hp=>by simp [J,hp])]
    have hs:(∑ p∈I,J p)=∑ _p∈I,64*E:=by
      apply Finset.sum_congr rfl;intro p hp;dsimp [J];rw [if_pos hp]
    rw [hs,Finset.sum_const,nsmul_eq_mul]
    have hI:I.card≤8:=incidentEdges_card _
    have hI':(I.card:ℝ≥0∞)≤8:=by exact_mod_cast hI
    exact mul_le_mul_right' hI' _
  calc
    E + (∑' p,J p) ≤ E + 8*(64*E) := add_le_add_left hJ E
    _ = 513*actualFiberPuncturedEnergy r := by unfold E;ring

#print axioms actualOriginFilledEnergy
end
end ASEPTwoPin
