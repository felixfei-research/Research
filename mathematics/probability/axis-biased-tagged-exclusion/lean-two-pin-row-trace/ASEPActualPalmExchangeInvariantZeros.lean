import ASEPActualPalmConstructedHilbertCoreAdjoint
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmSwapInsertFresh (a b:Site) (B:Finset Site) (ha:a∉B) (hb:b∉B) (hab:a≠b):
    swapSet a b (insert a B)=insert b B:=by
  ext x
  rw [swapSet_mem,Finset.mem_insert,Finset.mem_insert]
  by_cases h1:x=a
  · subst x;simp [hab,Ne.symm hab,ha,hb]
  · by_cases h2:x=b
    · subst x;simp
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      simp [h1,h2]

theorem actualPalmExchangeInvariantZeros (f:GlobalCloudL2)
    (hf:∀a b:Site,neighbor a b→∀B:Finset Site,f B=f (swapSet a b B))
    (B:Finset Site) (hB:B.Nonempty):
    f B=0:=by
  obtain ⟨a,ha,hmax⟩:=Finset.exists_max_image B Prod.fst hB
  let W:=B.erase a
  let z:=fun n:ℕ=>((a.1+(n:ℤ),a.2):Site)
  let A:=fun n:ℕ=>insert (z n) W
  have hfar:∀n:ℕ,z n∉W:=by
    intro n hz
    have hn:=Finset.mem_erase.mp hz
    have h:=hmax _ hn.2
    have h0:n=0:=by change a.1+(n:ℤ)≤a.1 at h;omega
    subst n
    exact hn.1 (by simp [z])
  have hinjz:Function.Injective z:=by
    intro n m he
    have hh:=congrArg Prod.fst he
    change a.1+(n:ℤ)=a.1+(m:ℤ) at hh
    omega
  have hinj:Function.Injective A:=by
    intro n m he
    have hz:z n∈A m:=by rw [←he];exact Finset.mem_insert_self _ _
    exact hinjz ((Finset.mem_insert.mp hz).resolve_right (hfar n))
  have hA0:A 0=B:=by unfold A z W;simp [ha]
  have hstep:∀n:ℕ,f (A (n+1))=f (A n):=by
    intro n
    have hne:z n≠z (n+1):=fun h=>by have :=hinjz h;omega
    have hn:neighbor (z n) (z (n+1)):=by
      right
      constructor
      · rfl
      · change |a.1+(n:ℤ)-(a.1+((n+1:ℕ):ℤ))|=1
        rw [Nat.cast_succ,show a.1+(n:ℤ)-(a.1+((n:ℤ)+1))=(-1:ℤ) by ring]
        norm_num
    have hs:=hf (z n) (z (n+1)) hn (A n)
    change f (A n)=f (swapSet (z n) (z (n+1)) (insert (z n) W)) at hs
    rw [actualPalmSwapInsertFresh _ _ W (hfar n) (hfar (n+1)) hne] at hs
    exact hs.symm
  have he:∀n:ℕ,f (A n)=f B:=by
    intro n
    induction n with
    | zero=>rw [hA0]
    | succ n ih=>exact (hstep n).trans ih
  have hsumF:Summable (fun B:Finset Site=>‖f B‖^2):=by simpa using (lp.memℓp f).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
  have hsum:Summable (fun n:ℕ=>‖f (A n)‖^2):=hsumF.comp_injective hinj
  have hlim:=hsum.tendsto_atTop_zero
  simp_rw [he] at hlim
  have hzero:‖f B‖^2=0:=tendsto_nhds_unique tendsto_const_nhds hlim
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (f B)])

#print axioms actualPalmExchangeInvariantZeros
end
end ASEPTwoPin
