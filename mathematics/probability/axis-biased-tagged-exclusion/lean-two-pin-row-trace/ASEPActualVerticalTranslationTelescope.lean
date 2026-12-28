import ASEPActualVerticalTranslationCloudGeometry
open Finset BigOperators ENNReal
namespace ASEPTwoPin
noncomputable section

def tyEquiv : Site≃Site := ⟨ty,tyInv,ty_inv,tyInv_inv⟩
def tyCloud (B:Finset Site) : Finset Site := B.map tyEquiv.toEmbedding

theorem vCloudCut_high (q:Site) (B:Finset Site) (h:∀ p∈B,¬above p q) : vCloudCut q B=B:=by
  ext p;unfold vCloudCut;constructor
  · intro hp;obtain ⟨r,hr,rfl⟩:=Finset.mem_map.mp hp;simpa [vAdvance,h r hr] using hr
  · intro hp;exact Finset.mem_map.mpr ⟨p,hp,by simp [vAdvance,h p hp]⟩

theorem vCloudCut_low (q:Site) (B:Finset Site) (h:∀ p∈B,above p q) : vCloudCut q B=tyCloud B:=by
  ext p;unfold vCloudCut tyCloud;constructor
  · intro hp;obtain ⟨r,hr,rfl⟩:=Finset.mem_map.mp hp;exact Finset.mem_map.mpr ⟨r,hr,by simp [vAdvance,h r hr,tyEquiv]⟩
  · intro hp;obtain ⟨r,hr,rfl⟩:=Finset.mem_map.mp hp;exact Finset.mem_map.mpr ⟨r,hr,by simp [vAdvance,h r hr,tyEquiv]⟩

theorem vCloudCut_congr (q q':Site) (B:Finset Site) (h:∀ p∈B,above p q↔above p q') : vCloudCut q B=vCloudCut q' B:=by
  have he:∀ p∈B,vAdvance q p=vAdvance q' p:=by
    intro p hp;by_cases hpq:above p q
    · simp [vAdvance,hpq,(h p hp).mp hpq]
    · have hh:¬above p q':=fun hh=>hpq ((h p hp).mpr hh)
      simp [vAdvance,hpq,hh]
  ext p;unfold vCloudCut;constructor
  · intro hp;obtain ⟨r,hr,rfl⟩:=Finset.mem_map.mp hp;exact Finset.mem_map.mpr ⟨r,hr,(he r hr).symm⟩
  · intro hp;obtain ⟨r,hr,rfl⟩:=Finset.mem_map.mp hp;exact Finset.mem_map.mpr ⟨r,hr,he r hr⟩

def verticalRadius (B:Finset Site) : ℕ := (∑ p∈B,(p.1.natAbs+p.2.natAbs))+1

theorem verticalRadius_bounds (B:Finset Site) (p:Site) (hp:p∈B) :
    -(verticalRadius B:ℤ)<p.1 ∧ p.1≤(verticalRadius B:ℤ) ∧ -(verticalRadius B:ℤ)<p.2 ∧ p.2≤(verticalRadius B:ℤ) := by
  have hs:=Finset.single_le_sum (f:=fun p:Site=>p.1.natAbs+p.2.natAbs) (fun _ _=>Nat.zero_le _) hp
  change p.1.natAbs+p.2.natAbs≤∑ q∈B,(q.1.natAbs+q.2.natAbs) at hs
  have hl:p.1≤(p.1.natAbs:ℤ):=Int.le_natAbs
  have hr:-p.1≤(p.1.natAbs:ℤ):=by simpa using (Int.le_natAbs (a:=-p.1))
  have hl':p.2≤(p.2.natAbs:ℤ):=Int.le_natAbs
  have hr':-p.2≤(p.2.natAbs:ℤ):=by simpa using (Int.le_natAbs (a:=-p.2))
  unfold verticalRadius;omega

theorem vBoundary (B:Finset Site) (x:ℤ) :
    vCloudCut (x,-(verticalRadius B:ℤ)) B=vCloudCut (x-1,(verticalRadius B:ℤ)) B := by
  apply vCloudCut_congr;intro p hp
  have h:=verticalRadius_bounds B p hp
  unfold above;simp only;omega

def vDiff (f:Finset Site→ℂ) (B:Finset Site) (p:Site) : ℂ := f (vCloudCut (tyInv p) B)-f (vCloudCut p B)

theorem vDiff_inactive (f:Finset Site→ℂ) (B:Finset Site) (p:Site) (hp:p∉B) : vDiff f B p=0:=by rw [vDiff,vCloudCut_inactive p B hp,sub_self]

theorem actualVCloudTelescope (f:Finset Site→ℂ) (B:Finset Site) :
    (∑ p∈B,vDiff f B p)=f (tyCloud B)-f B := by
  classical
  let M:=verticalRadius B
  let H:ℤ:=M
  let N:=2*M
  have hN:(N:ℤ)=2*H:=by unfold N H;push_cast;ring
  have hH:vCloudCut (H,H) B=B:=by
    apply vCloudCut_high;intro p hp
    have hh:=verticalRadius_bounds B p hp
    change ¬(H<p.1 ∨ H=p.1 ∧ H<p.2)
    change -(H)<p.1 ∧ p.1≤H ∧ -H<p.2 ∧ p.2≤H at hh
    omega
  have hL:vCloudCut (-H,H) B=tyCloud B:=by
    apply vCloudCut_low;intro p hp
    have hh:=verticalRadius_bounds B p hp
    change -H<p.1 ∧ p.1≤H ∧ -H<p.2 ∧ p.2≤H at hh
    exact Or.inl hh.1
  have hcol : ∀ x:ℤ,(∑ k∈Finset.range N,vDiff f B (x,H-(k:ℤ)))=f (vCloudCut (x-1,H) B)-f (vCloudCut (x,H) B):=by
    intro x
    have ht:=Finset.sum_range_sub (fun k:ℕ=>f (vCloudCut (x,H-(k:ℤ)) B)) N
    have he:∀ k:ℕ,vDiff f B (x,H-(k:ℤ))=f (vCloudCut (x,H-((k+1:ℕ):ℤ)) B)-f (vCloudCut (x,H-(k:ℤ)) B):=by
      intro k;unfold vDiff tyInv; simp only;push_cast;congr 2;ring
    simp_rw [he];rw [ht,show H-(N:ℤ)= -H by omega]
    change f (vCloudCut (x,-(verticalRadius B:ℤ)) B)-f (vCloudCut (x,H) B)=_
    rw [vBoundary]
  have hrect : (∑ j∈Finset.range N,∑ k∈Finset.range N,vDiff f B (H-(j:ℤ),H-(k:ℤ)))=f (tyCloud B)-f B := by
    simp_rw [hcol]
    have ht:=Finset.sum_range_sub (fun j:ℕ=>f (vCloudCut (H-(j:ℤ),H) B)) N
    have he:∀ j:ℕ,f (vCloudCut (H-(j:ℤ)-1,H) B)-f (vCloudCut (H-(j:ℤ),H) B)=f (vCloudCut (H-((j+1:ℕ):ℤ),H) B)-f (vCloudCut (H-(j:ℤ),H) B):=by intro j;push_cast;congr 2;ring
    simp_rw [he];rw [ht,show H-(N:ℤ)=-H by omega,hL];simp [hH]
  rw [←hrect]
  let R:Finset (ℕ×ℕ):=(Finset.range N).product (Finset.range N)
  let Q:=fun p:ℕ×ℕ=>(H-(p.1:ℤ),H-(p.2:ℤ))
  have he : (∑ e∈R,vDiff f B (Q e))=∑ j∈Finset.range N,∑ k∈Finset.range N,vDiff f B (H-(j:ℤ),H-(k:ℤ)) :=
    Finset.sum_product _ _ _
  rw [←he]
  have hfilter:(∑ e∈R.filter (fun e=>Q e∈B),vDiff f B (Q e))=∑ e∈R,vDiff f B (Q e):=by
    rw [Finset.sum_filter];apply Finset.sum_congr rfl;intro e he;split_ifs with h
    ·rfl
    ·exact (vDiff_inactive f B _ h).symm
  rw [←hfilter];symm
  apply Finset.sum_bij (fun e _=>Q e)
  ·intro e he;exact (Finset.mem_filter.mp he).2
  ·intro e he e' he' hh
   have h₁:=congrArg Prod.fst hh;have h₂:=congrArg Prod.snd hh
   apply Prod.ext <;> change _ <;> dsimp [Q] at h₁ h₂ <;> omega
  ·intro p hp
   have hB:=verticalRadius_bounds B p hp
   change -H<p.1 ∧ p.1≤H ∧ -H<p.2 ∧ p.2≤H at hB
   let i:ℕ:=(H-p.1).toNat
   let j:ℕ:=(H-p.2).toNat
   have hi:(i:ℤ)=H-p.1:=Int.toNat_of_nonneg (by omega)
   have hj:(j:ℤ)=H-p.2:=Int.toNat_of_nonneg (by omega)
   have hilt:i<N:=by omega
   have hjlt:j<N:=by omega
   have heq:Q (i,j)=p:=by apply Prod.ext <;> dsimp [Q] <;> omega
   exact ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hilt,Finset.mem_range.mpr hjlt⟩,by rw [heq];exact hp⟩,heq⟩
  ·intro e he;rfl

#print axioms actualVCloudTelescope
end
end ASEPTwoPin
