import ASEPActualComplexRadialCut
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def predecessorCloud (B:Finset Site):Finset Site:=B.map successorEquiv.symm.toEmbedding

theorem predecessor_successor_cloud (B:Finset Site):predecessorCloud (successorCloud B)=B:=by
  unfold predecessorCloud successorCloud;rw [Finset.map_map]
  simp
theorem successor_predecessor_cloud (B:Finset Site):successorCloud (predecessorCloud B)=B:=by
  unfold predecessorCloud successorCloud;rw [Finset.map_map]
  simp
theorem predecessorCloud_card (B:Finset Site):(predecessorCloud B).card=B.card:=by simp [predecessorCloud]

def finiteSkewDomain (S:Finset (Finset Site)):Finset (Finset Site):=S∪S.image predecessorCloud

theorem formPSkew_supported_leg_restrict (f g:Finset Site→ℂ) (S U:Finset (Finset Site))
    (hg:∀ B∉S,g B=0) (h:finiteSkewDomain S⊆U):
    formPSkew f g U=formPSkew f g (finiteSkewDomain S):=by
  unfold formPSkew formP
  have hz:∀ B∉finiteSkewDomain S,g B=0 ∧ g (successorCloud B)=0:=by
    intro B hb
    have hbS:B∉S:=fun hB=>hb (Finset.mem_union_left _ hB)
    have hp:successorCloud B∉S:=fun hB=>hb (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨successorCloud B,hB,predecessor_successor_cloud B⟩))
    exact ⟨hg B hbS,hg _ hp⟩
  rw [←Finset.sum_subset h (f:=fun B=>star (g B)*(f (successorCloud B)-f B)),
      ←Finset.sum_subset h (f:=fun B=>star (f B)*(g (successorCloud B)-g B))]
  · intro B _ hb;simp [(hz B hb).1,(hz B hb).2]
  · intro B _ hb;simp [(hz B hb).1]

theorem radialCut_rowEnergy (n:ℕ) (f:Finset Site→ℂ) (t:ℝ) (ht:0≤t):
    conveyorRowsEnergy n (fun B=>radialSoft t (f B))≤conveyorRowsEnergy n f:=by
  classical
  unfold conveyorRowsEnergy
  apply ENNReal.tsum_le_tsum;intro e;split_ifs
  · exact ENNReal.ofReal_le_ofReal (radialSoft_lipschitz t ht _ _)
  · exact le_rfl

theorem actualRowSkewOneL2Leg (n:ℕ) (f g:Finset Site→ℂ) (S:Finset (Finset Site))
    (hc:∀ B∈S,B.card=n) (hg:∀ B∉S,g B=0)
    (hfcard:∀ B,B.card≠n→f B=0) (hfl2:Summable fun B=>‖f B‖^2):
    ENNReal.ofReal (‖formPSkew f g (finiteSkewDomain S)‖^2)≤
      3*(2*(n:ℝ≥0∞)^2+(4608:ℝ≥0∞)^2)*conveyorRowsEnergy n g*conveyorRowsEnergy n f :=by
  classical
  have hS:∀ B∈finiteSkewDomain S,B.card=n:=by
    intro B hB
    rcases Finset.mem_union.mp hB with hB|hB
    · exact hc B hB
    · obtain ⟨A,hA,rfl⟩:=Finset.mem_image.mp hB
      rw [predecessorCloud_card];exact hc A hA
  let t:ℕ→ℝ:=fun k=>1/((k:ℝ)+1)
  have ht:Tendsto t atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos:∀ k,0<t k:=fun k=>by unfold t;positivity
  let fcut:ℕ→Finset Site→ℂ:=fun k B=>radialSoft (t k) (f B)
  have hpt:∀ B,Tendsto (fun k=>fcut k B) atTop (𝓝 (f B)):=fun B=> (radialSoft_tendsto (f B)).comp ht
  have hlim : Tendsto (fun k=>formPSkew (fcut k) g (finiteSkewDomain S)) atTop (𝓝 (formPSkew f g (finiteSkewDomain S))):=by
    unfold formPSkew formP
    have h1:=tendsto_finset_sum (finiteSkewDomain S) (fun B _=>
       (tendsto_const_nhds (x:=star (g B))).mul ((hpt (successorCloud B)).sub (hpt B)))
    have h2:=tendsto_finset_sum (finiteSkewDomain S) (fun B _=>
      (hpt B).star.mul (tendsto_const_nhds (x:=g (successorCloud B)-g B)))
    exact h1.sub h2.star
  apply le_of_tendsto (ENNReal.tendsto_ofReal (hlim.norm.pow 2))
  filter_upwards with k
  let F:=level_set_finite f hfl2 (t k) (hpos k)
  let U:=finiteSkewDomain S∪F.toFinset
  have hcap : ∀ B∈U,B.card=n:=by
    intro B hB;rcases Finset.mem_union.mp hB with hB|hB
    · exact hS B hB
    · by_contra he
      have hgt:=F.mem_toFinset.mp hB
      change t k < ‖f B‖ at hgt
      rw [hfcard B he,norm_zero] at hgt
      linarith [hpos k]
  have hfU:∀ B∉U,fcut k B=0:=by
    intro B hB
    have hle:‖f B‖≤t k:=le_of_not_gt (fun hc=>hB (Finset.mem_union_right _ (F.mem_toFinset.mpr hc)))
    have hz:‖fcut k B‖=0:=by change ‖radialSoft (t k) (f B)‖=0;rw [radialSoft_norm,max_eq_right (sub_nonpos.mpr hle)]
    exact norm_eq_zero.mp hz
  have hgU:∀ B∉U,g B=0:=fun B hB=>hg B (fun hB'=>hB (Finset.mem_union_left _ (Finset.mem_union_left _ hB')))
  have hb:=actualConveyorRowSkewSector n (fcut k) g U hcap hfU hgU
  rw [formPSkew_supported_leg_restrict (fcut k) g S U hg Finset.subset_union_left] at hb
  exact hb.trans (mul_le_mul_left' (radialCut_rowEnergy n f (t k) (hpos k).le) _)

#print axioms actualRowSkewOneL2Leg
end
end ASEPTwoPin
