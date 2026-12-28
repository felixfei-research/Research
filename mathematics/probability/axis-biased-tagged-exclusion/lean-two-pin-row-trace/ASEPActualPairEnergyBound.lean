import ASEPActualCollisionFreePairCapacity
open Finset BigOperators
namespace ASEPTwoPin
noncomputable section
abbrev Triple := (Site × Site) × Site
abbrev RoleTriple := Triple × Bool

def movingData (p q:PairSite) : RoleTriple :=
  if p.1=q.1 then (((p.2,q.2),p.1),true) else (((p.1,q.1),p.2),false)

def srcNode (t:RoleTriple) : PairSite :=
  if t.2 then (t.1.2,t.1.1.1) else (t.1.1.1,t.1.2)

def dstNode (t:RoleTriple) : PairSite :=
  if t.2 then (t.1.2,t.1.1.2) else (t.1.1.2,t.1.2)

theorem neighbor_ne (x y:Site) (h:neighbor x y) : x≠y := by
  rintro rfl
  simp [neighbor] at h

theorem movingData_src (p q:PairSite) : srcNode (movingData p q)=p := by
  unfold movingData; split <;> simp [srcNode]

theorem movingData_dst (p q:PairSite) (h:pairEdge p q) : dstNode (movingData p q)=q := by
  unfold movingData
  split
  · rename_i h1
    simp [dstNode,h1]
  · rename_i h1
    rcases h.2.2 with hf|hf
    · exact (h1 hf.1).elim
    · simp [dstNode,hf.1]

def triples (V:Finset Site) : Finset Triple := by
  classical
  exact ((V.product V).product V).filter (fun t=>neighbor t.1.1 t.1.2 ∧ t.1.1≠t.2 ∧ t.1.2≠t.2)

theorem movingData_mem (V:Finset Site) (p q:PairSite) (h:pairEdge p q)
    (hV:p.1∈V ∧ p.2∈V ∧ q.1∈V ∧ q.2∈V) :
    (movingData p q).1∈triples V := by
  unfold movingData
  split
  · rename_i he
    simp only [triples,Finset.mem_filter,Finset.mem_product]
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hV.2.1,hV.2.2.2⟩,hV.1⟩,?_,h.1.symm,?_⟩
    · rcases h.2.2 with hh|hh
      · exact hh.2
      · exact (neighbor_ne _ _ hh.2 he).elim
    · exact fun hc=>h.2.1 (he.symm.trans hc.symm)
  · rename_i he
    rcases h.2.2 with hh|hh
    · exact (he hh.1).elim
    · simp only [triples,Finset.mem_filter,Finset.mem_product]
      exact ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hV.1,hV.2.2.1⟩,hV.2.1⟩,hh.2,h.1,fun hc=>h.2.1 (hc.trans hh.1)⟩

def edgeData (a b:Site) (e:Σ k:ℕ, Σ _ : X4, Fin 4) : RoleTriple :=
  movingData (pos a b e.2.1) (pos a b (inc e.2.1 e.2.2))

theorem inc_inj (x:X4) : Function.Injective (inc x) := by
  intro i j h
  by_contra hn
  have he:=congrFun h i
  simp [inc,Pi.add_apply,Pi.single_apply,hn] at he

theorem edgeData_inj (a b:Site) (hab:a≠b) (N:ℕ) : Set.InjOn (edgeData a b) ↑(edges N) := by
  intro u hu v hv he
  have h₁:=congrArg srcNode he
  have h₂:=congrArg dstNode he
  simp only [edgeData,movingData_src] at h₁
  simp only [edgeData,movingData_dst _ _ (pos_edge a b hab _ _)] at h₂
  have hx:=pos_inj a b h₁
  have hi:=pos_inj a b h₂
  rw [hx] at hi
  have hi':=inc_inj _ hi
  have hk : lev u.2.1=u.1 := (mem_shell _ _).mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hu).2).1
  have hl : lev v.2.1=v.1 := (mem_shell _ _).mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hv).2).1
  have hkl : u.1=v.1:=hk.symm.trans (hx ▸ hl)
  rcases u with ⟨k,x,i⟩;rcases v with ⟨l,y,j⟩
  simp only at hx hi' hkl
  subst_vars
  rfl

def diffEnergy (r:PairSite→ℝ) (d:RoleTriple) : ℝ := (r (srcNode d)-r (dstNode d))^2

theorem pairCapacity (V:Finset Site) (a b:Site) (hab:a≠b) (N:ℕ)
    (r:PairSite→ℝ) (hs:∀ x y, r (x,y)=r (y,x))
    (hz:∀ z∈shell N,r (pos a b z)=0)
    (hV:∀ e∈edges N, let p:=pos a b e.2.1; let q:=pos a b (inc e.2.1 e.2.2);
      p.1∈V ∧ p.2∈V ∧ q.1∈V ∧ q.2∈V) :
    r (a,b)^2≤12*(∑ t∈triples V,(r (t.1.1,t.2)-r (t.1.2,t.2))^2) := by
  have hp:=pointCapacity4 (fun z=>r (pos a b z)) N hz
  change r (pos a b 0)^2≤6*(∑ k∈Finset.range N, ∑ z∈shell k, ∑ i, (r (pos a b z)-r (pos a b (inc z i)))^2) at hp
  rw [pos0] at hp
  have hsum : ∑ k∈Finset.range N, ∑ z∈shell k, ∑ i, (r (pos a b z)-r (pos a b (inc z i)))^2=
      ∑ d∈(edges N).image (edgeData a b), diffEnergy r d := by
    rw [Finset.sum_image (edgeData_inj a b hab N)]
    simp only [edges,Finset.sum_sigma,edgeData,diffEnergy,movingData_src,movingData_dst _ _ (pos_edge a b hab _ _)]
  rw [hsum] at hp
  have hsub : (edges N).image (edgeData a b) ⊆ (triples V).product (Finset.univ : Finset Bool) := by
    intro d hd
    obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hd
    exact Finset.mem_product.mpr ⟨movingData_mem _ _ _ (pos_edge a b hab _ _) (hV e he),Finset.mem_univ _⟩
  have hb := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _=>sq_nonneg (r (srcNode d)-r (dstNode d)))
  apply hp.trans
  calc
    _ ≤ 6*(∑ d∈(triples V).product (Finset.univ:Finset Bool), diffEnergy r d) := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by
      change 6*(∑ d∈(triples V) ×ˢ (Finset.univ:Finset Bool),diffEnergy r d)=_
      rw [Finset.sum_product]
      have he : ∀ t:Triple, ∀ flag:Bool, diffEnergy r (t,flag)=(r (t.1.1,t.2)-r (t.1.2,t.2))^2 := by
        intro t flag
        cases flag
        · simp [diffEnergy,srcNode,dstNode]
        · simp [diffEnergy,srcNode,dstNode]; rw [hs t.2 t.1.1,hs t.2 t.1.2]
      simp_rw [he]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
      rw [←Finset.mul_sum]
      ring

#print axioms edgeData_inj
#print axioms pairCapacity
end
end ASEPTwoPin
