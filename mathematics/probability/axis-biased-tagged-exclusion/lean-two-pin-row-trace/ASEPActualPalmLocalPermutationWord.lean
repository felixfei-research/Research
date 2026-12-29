import ASEPActualPalmLocalCycleNorm
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualLocalPermutationWordBound (m:ℕ):ℕ:=
  Finset.univ.sup (fun e:Equiv.Perm (Fin m)=>e.swapFactors.val.length)

theorem actualPermCongrSwap {α β:Type*} (e:α≃β) (a b:α):
    e.permCongrHom (Equiv.swap a b)=Equiv.swap (e a) (e b):=by
  apply Equiv.ext
  intro x
  change e (Equiv.swap a b (e.symm x))=_
  simp only [Equiv.swap_apply_def,Equiv.symm_apply_eq]
  split_ifs <;> simp

theorem actualLocalLiftedWord (S:Finset Site) (e:Equiv.Perm {a // a∈S}):
    ∃L:List (Equiv.Perm Site),L.prod=Equiv.Perm.ofSubtype e ∧ L.length≤actualLocalPermutationWordBound S.card ∧
      ∀d∈L,∃a∈S,∃b∈S,d=Equiv.swap a b:=by
  let h:{a // a∈S}≃Fin S.card:=(Fintype.equivFin _).trans (finCongr (Fintype.card_coe S))
  let f:=h.permCongrHom e
  let w:=f.swapFactors
  let M:Equiv.Perm (Fin S.card)→*Equiv.Perm Site:=
    (Equiv.Perm.ofSubtype).comp h.symm.permCongrHom.toMonoidHom
  refine ⟨w.val.map M,?_,?_,?_⟩
  · rw [List.prod_hom,w.property.1]
    change Equiv.Perm.ofSubtype (h.symm.permCongrHom (h.permCongrHom e))=_
    congr 1
    apply Equiv.ext;intro a
    change h.symm (h (e (h.symm (h a))))=_
    simp
  · rw [List.length_map]
    exact Finset.le_sup (f:=fun e:Equiv.Perm (Fin S.card)=>e.swapFactors.val.length) (Finset.mem_univ f)
  · intro d hd
    obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hd
    obtain ⟨a,b,hab,rfl⟩:=w.property.2 k hk
    refine ⟨(h.symm a).val,(h.symm a).property,(h.symm b).val,(h.symm b).property,?_⟩
    change Equiv.Perm.ofSubtype (h.symm.permCongrHom (Equiv.swap a b))=_
    have hh:h.symm.permCongrHom (Equiv.swap a b)=Equiv.swap (h.symm a) (h.symm b):=by
      apply Equiv.ext;intro x
      change h.symm (Equiv.swap a b (h x))=Equiv.swap (h.symm a) (h.symm b) x
      simp only [Equiv.swap_apply_def,Equiv.apply_eq_iff_eq_symm_apply]
      split_ifs <;> simp_all
    rw [hh]
    exact actualLocalPermutationLiftSwap S _ _ _ _

theorem actualCloudPermutationWordNorm (L:List (Equiv.Perm Site)) (g:GlobalCloudL2) (r:ℝ) (hr:0≤r)
    (hL:∀d∈L,‖actualCloudPermutationLp d g-g‖≤r):
    ‖actualCloudPermutationLp L.prod g-g‖≤L.length*r:=by
  induction L with
  | nil =>
    have h:actualCloudPermutationLp (1:Equiv.Perm Site) g=g:=by
      apply lp.ext;funext B;change g (B.map ((1:Equiv.Perm Site).symm.toEmbedding))=g B
      change g (B.map (Equiv.refl Site).toEmbedding)=g B
      simp
    simp [h]
  | cons d L ih =>
    rw [List.prod_cons,←actualCloudPermutationLpComp]
    calc
      _≤‖actualCloudPermutationLp d (actualCloudPermutationLp L.prod g)-actualCloudPermutationLp d g‖+
          ‖actualCloudPermutationLp d g-g‖:=norm_sub_le_norm_sub_add_norm_sub _ _ _
      _=‖actualCloudPermutationLp L.prod g-g‖+‖actualCloudPermutationLp d g-g‖:=by
        rw [←actualCloudPermutationLpSub,actualCloudPermutationLpNorm]
      _≤(L.length:ℝ)*r+r:=add_le_add (ih (fun k hk=>hL k (List.mem_cons_of_mem _ hk))) (hL d (List.mem_cons_self ..))
      _=↑(d::L).length*r:=by simp;ring

theorem actualLocalPermutationNormBound (S:Finset Site) (g:GlobalCloudL2) (r:ℝ) (hr:0≤r)
    (hS:∀a∈S,∀b∈S,‖actualCloudPermutationLp (Equiv.swap a b) g-g‖≤r)
    (e:Equiv.Perm {a // a∈S}):
    ‖actualLocalPermutationLp S e g-g‖≤actualLocalPermutationWordBound S.card*r:=by
  obtain ⟨L,hL,hlen,hword⟩:=actualLocalLiftedWord S e
  unfold actualLocalPermutationLp
  rw [←hL]
  apply (actualCloudPermutationWordNorm L g r hr (fun d hd=>by
    obtain ⟨a,ha,b,hb,rfl⟩:=hword d hd;exact hS a ha b hb)).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hr

#print axioms actualLocalLiftedWord
#print axioms actualLocalPermutationNormBound
end
end ASEPTwoPin
