import ASEPActualPalmHomogeneousBulkPurePairAdjoint
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualAboveTrans (a b c:Site) (h1:above a b) (h2:above b c):above a c:=by
  unfold above at *;omega

theorem actualAboveTrichotomy (a b:Site):a=b∨above a b∨above b a:=by
  rcases a with ⟨x,y⟩;rcases b with ⟨z,w⟩
  unfold above
  simp only [Prod.mk.injEq]
  omega

theorem actualAboveTyInv (a b:Site):above a (tyInv b)↔a=b∨above a b:=by
  rcases a with ⟨x,y⟩;rcases b with ⟨z,w⟩
  unfold above tyInv
  simp only [Prod.mk.injEq]
  omega

theorem actualFinsetAboveMin (T:Finset Site) (hT:T.Nonempty):
    ∃p∈T,∀r∈T,¬above p r:=by
  obtain ⟨q,hq,hmin⟩:=Finset.exists_min_image T Prod.fst hT
  let U:=T.filter (fun a=>a.1=q.1)
  have hU:U.Nonempty:=⟨q,Finset.mem_filter.mpr ⟨hq,rfl⟩⟩
  obtain ⟨p,hp,hmin2⟩:=Finset.exists_min_image U Prod.snd hU
  obtain ⟨hpT,hp1⟩:=Finset.mem_filter.mp hp
  refine ⟨p,hpT,fun r hr h=>?_⟩
  have hle:=hmin r hr
  unfold above at h
  rcases h with h|h
  · omega
  · have hrU:r∈U:=Finset.mem_filter.mpr ⟨hr,by omega⟩
    have hle2:=hmin2 r hrU
    omega

theorem actualVCloudPrefixTelescope (f:Finset Site→ℂ) (B:Finset Site) (q:Site):
    (∑p∈B.filter (fun p=>above p q),vDiff f B p)=f (vCloudCut q B)-f B:=by
  let P:=fun q:Site=>(∑p∈B.filter (fun p=>above p q),vDiff f B p)=f (vCloudCut q B)-f B
  have H:∀N:ℕ,∀q:Site,(B.filter (fun p=>above p q)).card=N→P q:=by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro q hN
      let T:=B.filter (fun p=>above p q)
      by_cases hT:T.Nonempty
      · obtain ⟨p,hp,hmin⟩:=actualFinsetAboveMin T hT
        have hpB: p∈B ∧ above p q:=Finset.mem_filter.mp hp
        have he:∀r∈B,above r q↔r=p∨above r p:=by
          intro r hr
          constructor
          · intro hrq
            have hrT:r∈T:=Finset.mem_filter.mpr ⟨hr,hrq⟩
            rcases actualAboveTrichotomy r p with h|h|h
            · exact Or.inl h
            · exact Or.inr h
            · exact False.elim (hmin r hrT h)
          · rintro (rfl|h)
            · exact hpB.2
            · exact actualAboveTrans _ _ _ h hpB.2
        have hcut:vCloudCut q B=vCloudCut (tyInv p) B:=by
          apply vCloudCut_congr
          intro r hr
          exact (he r hr).trans (actualAboveTyInv r p).symm
        have ht:B.filter (fun r=>above r p)=T.erase p:=by
          ext r
          simp only [Finset.mem_filter,Finset.mem_erase,T]
          by_cases hr:r∈B
          · simp only [hr,true_and,he r hr]
            have hir:¬above p p:=by unfold above;omega
            by_cases hh:r=p
            · subst r;simp [hir]
            · simp [hh]
          · simp [hr]
        have hlt:(B.filter (fun r=>above r p)).card<N:=by
          rw [ht,←hN]
          exact Finset.card_erase_lt_of_mem hp
        have hpref:=ih _ hlt p rfl
        change (∑r∈B.filter (fun r=>above r p),vDiff f B r)=f (vCloudCut p B)-f B at hpref
        change (∑r∈T,vDiff f B r)=f (vCloudCut q B)-f B
        rw [←Finset.sum_erase_add T (vDiff f B) hp,←ht,hpref,hcut,vDiff]
        ring
      · have he:T=∅:=Finset.not_nonempty_iff_eq_empty.mp hT
        have hcut:vCloudCut q B=B:=vCloudCut_high q B (fun r hr h=>hT ⟨r,Finset.mem_filter.mpr ⟨hr,h⟩⟩)
        change (∑r∈T,vDiff f B r)=_
        rw [he,Finset.sum_empty,hcut,sub_self]
  exact H _ q rfl

theorem actualVCloudPrefixSquared (n:ℕ) (f:Finset Site→ℂ) (B:Finset Site) (hc:B.card=n) (q:Site):
    ‖f (vCloudCut q B)-f B‖^2≤(n:ℝ)*(∑p∈B,‖vDiff f B p‖^2):=by
  rw [←actualVCloudPrefixTelescope]
  let T:=B.filter (fun p=>above p q)
  have h1:=norm_sum_le T (vDiff f B)
  have h2:=Finset.sum_mul_sq_le_sq_mul_sq T (fun _=>(1:ℝ)) (fun p=>‖vDiff f B p‖)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at h2
  apply ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _=>norm_nonneg _)).mpr h1).trans
  apply h2.trans
  exact mul_le_mul (by exact_mod_cast (Finset.card_filter_le B (fun p=>above p q)).trans_eq hc)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>sq_nonneg _))
    (Finset.sum_nonneg fun _ _=>sq_nonneg _) (Nat.cast_nonneg _)

#print axioms actualVCloudPrefixTelescope
#print axioms actualVCloudPrefixSquared
end
end ASEPTwoPin
