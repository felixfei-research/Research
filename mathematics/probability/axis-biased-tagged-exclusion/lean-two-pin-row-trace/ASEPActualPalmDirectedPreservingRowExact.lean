import ASEPActualPalmDirectedPreservingMultiplier
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualDirectionalActiveCloud (v:Site) (B:Finset Site):Finset Site:=B.filter (fun a=>a+v∉B)

theorem actualDirectionalNeighbor (v:Site) (hv:neighbor (0,0) v) (a:Site):neighbor a (a+v):=by
  rcases a with ⟨x,y⟩;rcases v with ⟨s,t⟩
  unfold neighbor at *
  simp only [Prod.fst_add,Prod.snd_add] at *
  have h1:x-(x+s)= -s:=by ring
  have h2:y-(y+t)= -t:=by ring
  rw [h1,h2]
  simpa [eq_comm] using hv

theorem actualDirectionalNeighborNeg (v:Site) (hv:neighbor (0,0) v):neighbor (0,0) (-v):=by
  rcases v with ⟨s,t⟩;unfold neighbor at *;simp at *;omega

theorem actualDirectionalEdgeFilter (v:Site) (hv:neighbor (0,0) v) (B:Finset Site):
    (actualReferenceActiveEdges B).filter (fun e=>e.1∈B ∧ e.2=e.1+v)=
      (actualDirectionalActiveCloud v B).image (fun a=>(a,a+v)):=by
  ext e
  rw [Finset.mem_filter,actualReferenceActiveEdges_mem,Finset.mem_image]
  constructor
  · rintro ⟨⟨hn,hneq⟩,h1,h2⟩
    refine ⟨e.1,Finset.mem_filter.mpr ⟨h1,?_⟩,?_⟩
    · rw [←h2];exact fun h=>hneq (iff_of_true h1 h)
    · exact Prod.ext rfl h2.symm
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨ha,hn⟩:=Finset.mem_filter.mp ha
    exact ⟨⟨actualDirectionalNeighbor v hv a,fun h=>hn (h.mp ha)⟩,ha,rfl⟩

theorem actualDirectionalActiveCard (v:Site) (B:Finset Site):
    (actualDirectionalActiveCloud v B).card=(actualDirectionalActiveCloud (-v) B).card:=by
  let P:=B.filter (fun a=>a+v∈B)
  let Q:=B.filter (fun a=>a-v∈B)
  have he:P.image (·+v)=Q:=by
    ext a
    rw [Finset.mem_image]
    change (∃x∈P,x+v=a)↔a∈Q
    unfold P Q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨x,⟨hx,hy⟩,rfl⟩
      exact ⟨hy,by simpa⟩
    · rintro ⟨ha,hb⟩
      exact ⟨a-v,⟨hb,by simpa⟩,sub_add_cancel _ _⟩
  have hc:P.card=Q.card:=by rw [←he,Finset.card_image_of_injective _ (fun x y h=>add_right_cancel h)]
  have hP:=Finset.filter_card_add_filter_neg_card_eq_card (s:=B) (fun a=>a+v∈B)
  have hQ:=Finset.filter_card_add_filter_neg_card_eq_card (s:=B) (fun a=>a-v∈B)
  change P.card+(actualDirectionalActiveCloud v B).card=B.card at hP
  simp only [sub_eq_add_neg] at hQ
  change Q.card+(actualDirectionalActiveCloud (-v) B).card=B.card at hQ
  omega

theorem actualDirectedPreserveKernelRow (v:Site) (hv:neighbor (0,0) v) (hv0:v≠0) (n:ℕ)
    (f:Finset Site→ℂ) (B:Finset Site) (hB:B.card=n):
    actualDirectedPreserveKernel v n f B=
      (∑a∈actualDirectionalActiveCloud v B,f (swapSet a (a+v) B))-
      (∑a∈actualDirectionalActiveCloud (-v) B,f (swapSet a (a-v) B)):=by
  let S:=actualReferenceActiveEdges B
  have hn:=actualDirectionalNeighborNeg v hv
  have hterm (e:Site×Site):
      actualDirectedPreserveWeight v B e*(f (swapSet e.1 e.2 B)-f B)=
        (if e.1∈B ∧ e.2=e.1+v then f (swapSet e.1 e.2 B)-f B else 0)-
        (if e.1∈B ∧ e.2=e.1+(-v) then f (swapSet e.1 e.2 B)-f B else 0):=by
    unfold actualDirectedPreserveWeight
    by_cases h:e.1∈B
    · by_cases h1:e.2=e.1+v
      · have h2:e.2≠e.1+(-v):=by
          intro hh;apply hv0
          have hneg:v=-v:=add_left_cancel (h1.symm.trans hh)
          rcases v with ⟨x,y⟩;apply Prod.ext <;> simp at hneg ⊢ <;> omega
        rw [if_pos h,if_pos h1,if_pos ⟨h,h1⟩,if_neg (fun hh=>h2 hh.2),one_mul,sub_zero]
      · simp only [h,h1,if_true,if_false,true_and,←sub_eq_add_neg]
        split_ifs <;> ring
    · simp [h]
  unfold actualDirectedPreserveKernel
  rw [if_pos hB]
  change ∑e∈S,_=_
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib,←Finset.sum_filter,←Finset.sum_filter,
    actualDirectionalEdgeFilter v hv B,actualDirectionalEdgeFilter (-v) hn B]
  rw [Finset.sum_image (fun a _ b _ h=>congrArg Prod.fst h),Finset.sum_image (fun a _ b _ h=>congrArg Prod.fst h)]
  simp only [sub_eq_add_neg]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,actualDirectionalActiveCard v B]
  ring

#print axioms actualDirectedPreserveKernelRow
end
end ASEPTwoPin
