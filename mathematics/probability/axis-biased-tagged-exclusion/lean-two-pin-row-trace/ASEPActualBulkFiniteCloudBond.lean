import ASEPActualSpectatorCloudIdentification
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 2200000

theorem actualSwapInsertAway (a b:Site) (D:Finset Site) (hab:a≠b) (ha:a∉D) (hb:b∉D):
    swapSet a b (insert a D)=insert b D:=by
  ext z
  rw [swapSet_mem]
  by_cases za:z=a
  · subst z;simp [hab,hab.symm,ha,hb]
  · by_cases zb:z=b
    · subst z;simp
    · rw [Equiv.swap_apply_of_ne_of_ne za zb]
      simp [za,zb]

theorem actualFiniteCloudBondSum (S:Finset Site) (a b:Site) (hab:a≠b) (ha:a∉S) (hb:b∉S) (g:Finset Site→ℂ):
    (∑ B∈(insert a (insert b S)).powerset,‖g B-g (swapSet a b B)‖^2)=
      ∑ D∈S.powerset,2*‖g (insert a D)-g (insert b D)‖^2:=by
  let V:=insert a (insert b S)
  let F:=fun B:Finset Site=>‖g B-g (swapSet a b B)‖^2
  let P:=fun B:Finset Site=>a∈B∧b∉B
  let Q:=fun B:Finset Site=>b∈B∧a∉B
  have hsplit: (∑ B∈V.powerset,F B)=
      (∑ B∈V.powerset.filter P,F B)+(∑ B∈V.powerset.filter Q,F B):=by
    rw [Finset.sum_filter,Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro B _
    by_cases haB:a∈B <;> by_cases hbB:b∈B
    · have he:=swapSet_fixed_of_both a b B (by simp [haB,hbB])
      simp [P,Q,F,haB,hbB,he]
    · simp [P,Q,haB,hbB]
    · simp [P,Q,haB,hbB]
    · have he:=swapSet_fixed_of_both a b B (by simp [haB,hbB])
      simp [P,Q,F,haB,hbB,he]
  have hleft:(∑ B∈V.powerset.filter P,F B)=∑D∈S.powerset,‖g (insert a D)-g (insert b D)‖^2:=by
    symm
    apply Finset.sum_bij (fun D _=>insert a D)
    · intro D hD
      have hd:=Finset.mem_powerset.mp hD
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl|hh
        · simp [V]
        · simp [V,hd hh]
      · have hh:b∉D:=fun h=>hb (hd h)
        simp [P,hab.symm,hh]
    · intro D hD D' hD' h
      have hd:=Finset.mem_powerset.mp hD
      have hd':=Finset.mem_powerset.mp hD'
      have hh:=congrArg (fun B:Finset Site=>B.erase a) h
      have hda:a∉D:=fun h=>ha (hd h)
      have hda':a∉D':=fun h=>ha (hd' h)
      simpa [Finset.erase_insert,hda,hda'] using hh
    · intro B hB
      obtain ⟨hBV,hP⟩:=Finset.mem_filter.mp hB
      have hsub:=Finset.mem_powerset.mp hBV
      refine ⟨B.erase a,Finset.mem_powerset.mpr ?_,Finset.insert_erase hP.1⟩
      intro z hz
      have hzB:=Finset.mem_of_mem_erase hz
      have hne:=Finset.ne_of_mem_erase hz
      have hzV:=hsub hzB
      rcases Finset.mem_insert.mp hzV with he|hh
      · exact (hne he).elim
      rcases Finset.mem_insert.mp hh with he|hh
      · subst z;exact (hP.2 hzB).elim
      · exact hh
    · intro D hD
      have hd:=Finset.mem_powerset.mp hD
      unfold F
      rw [actualSwapInsertAway a b D hab (fun h=>ha (hd h)) (fun h=>hb (hd h))]
  have hright:(∑ B∈V.powerset.filter Q,F B)=∑D∈S.powerset,‖g (insert a D)-g (insert b D)‖^2:=by
    symm
    apply Finset.sum_bij (fun D _=>insert b D)
    · intro D hD
      have hd:=Finset.mem_powerset.mp hD
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl|hh
        · simp [V]
        · simp [V,hd hh]
      · have hh:a∉D:=fun h=>ha (hd h)
        simp [Q,hab,hh]
    · intro D hD D' hD' h
      have hd:=Finset.mem_powerset.mp hD
      have hd':=Finset.mem_powerset.mp hD'
      have hh:=congrArg (fun B:Finset Site=>B.erase b) h
      have hdb:b∉D:=fun h=>hb (hd h)
      have hdb':b∉D':=fun h=>hb (hd' h)
      simpa [Finset.erase_insert,hdb,hdb'] using hh
    · intro B hB
      obtain ⟨hBV,hQ⟩:=Finset.mem_filter.mp hB
      have hsub:=Finset.mem_powerset.mp hBV
      refine ⟨B.erase b,Finset.mem_powerset.mpr ?_,Finset.insert_erase hQ.1⟩
      intro z hz
      have hzB:=Finset.mem_of_mem_erase hz
      have hne:=Finset.ne_of_mem_erase hz
      have hzV:=hsub hzB
      rcases Finset.mem_insert.mp hzV with he|hh
      · subst z;exact (hQ.2 hzB).elim
      rcases Finset.mem_insert.mp hh with he|hh
      · exact (hne he).elim
      · exact hh
    · intro D hD
      have hd:=Finset.mem_powerset.mp hD
      unfold F
      rw [swapSet_symm a b,actualSwapInsertAway b a D hab.symm (fun h=>hb (hd h)) (fun h=>ha (hd h)),norm_sub_rev]
  change (∑ B∈V.powerset,F B)=_
  rw [hsplit,hleft,hright,←Finset.mul_sum]
  ring

#print axioms actualFiniteCloudBondSum
end
end ASEPTwoPin
