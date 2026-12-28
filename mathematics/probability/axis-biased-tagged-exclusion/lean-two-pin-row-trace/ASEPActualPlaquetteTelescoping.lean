import ASEPActualPlaquetteFiniteUnion
import ASEPActualConveyorDirectedForm
open Finset BigOperators
namespace ASEPTwoPin
noncomputable section
open ASEPPlaquette

def seqSkew (f g:Finset Site→ℂ) (S:Finset (Finset Site)) (x:ℤ) : ℂ := latticeEdgeSkew f g S (conveyorSite x) (conveyorSite (x+1))

def verticalSkew (f g:Finset Site→ℂ) (S:Finset (Finset Site)) (j:ℕ) : ℂ := latticeEdgeSkew f g S ((j:ℤ),-1) ((j:ℤ),0)

theorem conveyorSite_nonneg (j:ℕ) : conveyorSite (j:ℤ)=((j:ℤ),0):=by simp [conveyorSite]

theorem conveyorSite_negative (j:ℕ) : conveyorSite (-(j:ℤ)-1)=((j:ℤ),-1):=by
  have hh:-(j:ℤ)-1<0:=by omega
  simp [conveyorSite,hh]

theorem seqSkew_positive (f g:Finset Site→ℂ) (S:Finset (Finset Site)) (j:ℕ) :
    seqSkew f g S j=latticeEdgeSkew f g S ((j:ℤ),0) ((j:ℤ)+1,0) := by
  unfold seqSkew;rw [show (j:ℤ)+1=((j+1:ℕ):ℤ) by push_cast;ring,conveyorSite_nonneg,conveyorSite_nonneg]

theorem seqSkew_negative (f g:Finset Site→ℂ) (S:Finset (Finset Site)) (j:ℕ) :
    seqSkew f g S (-(j:ℤ)-2)=latticeEdgeSkew f g S ((j:ℤ)+1,-1) ((j:ℤ),-1) := by
  unfold seqSkew
  rw [show -(j:ℤ)-2= -((j+1:ℕ):ℤ)-1 by push_cast;ring,conveyorSite_negative,
      show -((j+1:ℕ):ℤ)-1+1=-(j:ℤ)-1 by push_cast;ring,conveyorSite_negative];rfl

theorem seqSkew_connector (f g:Finset Site→ℂ) (S:Finset (Finset Site)) : seqSkew f g S (-1)=verticalSkew f g S 0 := by rfl

theorem plaquette_four_terms (f g:Finset Site→ℂ) (S:Finset (Finset Site)) (hf:∀ C∉S,f C=0) (hg:∀ C∉S,g C=0) (j:ℕ) :
    (∑ i:Fin 4,latticeEdgeSkew f g S (qSite j i) (qSite j (next i)))=
      (seqSkew f g S j+seqSkew f g S (-(j:ℤ)-2))+(verticalSkew f g S j-verticalSkew f g S (j+1)) := by
  rw [Fin.sum_univ_four,next0,next1,next2,next3,qSite0,qSite1,qSite2,qSite3,seqSkew_positive,seqSkew_negative]
  have hr:=latticeEdgeSkew_reverse f g S hf hg (((j:ℤ)+1),-1) (((j:ℤ)+1),0)
  rw [hr]
  unfold verticalSkew
  push_cast
  ring

theorem finitePlaquetteTelescope (f g:Finset Site→ℂ) (S:Finset (Finset Site)) (hf:∀ C∉S,f C=0) (hg:∀ C∉S,g C=0) (N:ℕ) :
    (∑ j∈Finset.range N,∑ i:Fin 4,latticeEdgeSkew f g S (qSite j i) (qSite j (next i)))=
      (∑ j∈Finset.range N,seqSkew f g S j)+(∑ j∈Finset.range N,seqSkew f g S (-(j:ℤ)-2))+seqSkew f g S (-1)-verticalSkew f g S N := by
  simp_rw [plaquette_four_terms f g S hf hg]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_range_sub',seqSkew_connector]
  ring

theorem JSkew_eq_cloudIndices (f g:Finset Site→ℂ) (S:Finset (Finset Site)) :
    formJ f g S-star (formJ g f S)=∑ B∈S,∑ x∈conveyorIndices B,latticeSkewTerm f g (conveyorSite x) (conveyorSite (x+1)) B := by
  classical
  unfold formJ
  rw [star_sum,←Finset.sum_sub_distrib]
  have he : (∑ e∈directedList S, (star (g e.1)*(f (swapSet (conveyorSite e.2) (conveyorSite (e.2+1)) e.1)-f e.1) - star (star (f e.1)*(g (swapSet (conveyorSite e.2) (conveyorSite (e.2+1)) e.1)-g e.1))))=
      ∑ e∈directedList S,latticeSkewTerm f g (conveyorSite e.2) (conveyorSite (e.2+1)) e.1 := by
    apply Finset.sum_congr rfl;intro e he
    have hocc:conveyorSite e.2∈e.1:=(conveyorIndices_mem _ _).mp (Finset.mem_sigma.mp (Finset.mem_filter.mp he).1).2
    have hvac:conveyorSite (e.2+1)∉e.1:=(Finset.mem_filter.mp he).2
    simp [latticeSkewTerm,hocc,hvac,star_mul,star_sub];ring
  rw [he]
  unfold directedList
  rw [Finset.sum_filter,Finset.sum_sigma]
  apply Finset.sum_congr rfl;intro C hC
  apply Finset.sum_congr rfl;intro x hx
  by_cases hv:conveyorSite (x+1)∈C <;> simp [latticeSkewTerm,hv] 

def seqIndices (N:ℕ) : Finset ℤ :=
  (((Finset.range N).image (fun j:ℕ=>(j:ℤ)))∪((Finset.range N).image (fun j:ℕ=>-(j:ℤ)-2))) ∪ {-1}

theorem sum_seqIndices (N:ℕ) (f:ℤ→ℂ) :
    (∑ x∈seqIndices N,f x)=(∑ j∈Finset.range N,f j)+(∑ j∈Finset.range N,f (-(j:ℤ)-2))+f (-1) := by
  classical
  have hdis : Disjoint ((Finset.range N).image (fun j:ℕ=>(j:ℤ))) ((Finset.range N).image (fun j:ℕ=>-(j:ℤ)-2)):=by
    rw [Finset.disjoint_left];intro x hx hy
    obtain ⟨a,ha,he⟩:=Finset.mem_image.mp hx;obtain ⟨b,hb,he'⟩:=Finset.mem_image.mp hy;omega
  have hdis' : Disjoint (((Finset.range N).image (fun j:ℕ=>(j:ℤ)))∪((Finset.range N).image (fun j:ℕ=>-(j:ℤ)-2))) ({-1}:Finset ℤ):=by
    rw [Finset.disjoint_left];intro x hx hy
    have he:x=(-1):=Finset.mem_singleton.mp hy
    rcases Finset.mem_union.mp hx with h|h <;> obtain ⟨a,ha,hh⟩:=Finset.mem_image.mp h <;> omega
  unfold seqIndices
  rw [Finset.sum_union hdis',Finset.sum_union hdis,Finset.sum_singleton,Finset.sum_image (fun a _ b _ h=>by omega),Finset.sum_image (fun a _ b _ h=>by omega)]

def cloudHorizontalRadius (S:Finset (Finset Site)) : ℕ := (∑ C∈S,∑ p∈C,p.1.natAbs)+1

theorem cloudHorizontalBound (S:Finset (Finset Site)) (C:Finset Site) (hC:C∈S) (p:Site) (hp:p∈C) :
    p.1.natAbs<cloudHorizontalRadius S := by
  have hh:=Finset.single_le_sum (f:=fun q:Site=>q.1.natAbs) (fun _ _=>Nat.zero_le _) hp
  have hh':=Finset.single_le_sum (f:=fun B:Finset Site=>∑ q∈B,q.1.natAbs) (fun _ _=>Nat.zero_le _) hC
  change p.1.natAbs≤∑ q∈C,q.1.natAbs at hh
  change (∑ q∈C,q.1.natAbs)≤∑ B∈S,∑ q∈B,q.1.natAbs at hh'
  exact Nat.lt_succ_of_le (hh.trans hh')

theorem seqIndices_cover (S:Finset (Finset Site)) (C:Finset Site) (hC:C∈S) : conveyorIndices C⊆seqIndices (cloudHorizontalRadius S) := by
  intro x hx
  have hp:=cloudHorizontalBound S C hC (conveyorSite x) ((conveyorIndices_mem _ _).mp hx)
  unfold seqIndices
  by_cases hn:0≤x
  · have hsite:conveyorSite x=(x,0):=by simp [conveyorSite,not_lt.mpr hn]
    rw [hsite] at hp
    have hcast:(x.toNat:ℤ)=x:=Int.toNat_of_nonneg hn
    have hnat:x.toNat=x.natAbs:=by omega
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨x.toNat,Finset.mem_range.mpr (hnat.symm ▸ hp),hcast⟩))))
  · by_cases he:x=(-1)
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr he))
    · have hsite:conveyorSite x=(-x-1,-1):=by simp [conveyorSite,lt_of_not_ge hn]
      rw [hsite] at hp
      let j:ℕ:=(-x-2).toNat
      have hj:(j:ℤ)=-x-2:=Int.toNat_of_nonneg (by omega)
      have hjN:j<cloudHorizontalRadius S:=by omega
      have heq:-(j:ℤ)-2=x:=by omega
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hjN,heq⟩))))

theorem farVertical_zero (f g:Finset Site→ℂ) (S:Finset (Finset Site)) : verticalSkew f g S (cloudHorizontalRadius S)=0 := by
  unfold verticalSkew latticeEdgeSkew
  apply Finset.sum_eq_zero;intro C hC
  have hn:((cloudHorizontalRadius S:ℤ),-1)∉C:=by
    intro hp
    have hh:=cloudHorizontalBound S C hC _ hp
    change (cloudHorizontalRadius S:ℤ).natAbs<cloudHorizontalRadius S at hh
    simp at hh
  simp [latticeSkewTerm,hn]

theorem actualJSkewPlaquetteIdentity (f g:Finset Site→ℂ) (S:Finset (Finset Site)) (hf:∀ C∉S,f C=0) (hg:∀ C∉S,g C=0) :
    formJ f g S-star (formJ g f S)=∑ j∈Finset.range (cloudHorizontalRadius S),∑ i:Fin 4,latticeEdgeSkew f g S (qSite j i) (qSite j (next i)) := by
  rw [JSkew_eq_cloudIndices,finitePlaquetteTelescope f g S hf hg,farVertical_zero,sub_zero,←sum_seqIndices]
  unfold seqSkew latticeEdgeSkew
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro C hC
  apply Finset.sum_subset (seqIndices_cover S C hC)
  intro x hx hnx
  have hnot:conveyorSite x∉C:=fun h=>hnx ((conveyorIndices_mem _ _).mpr h)
  simp [latticeSkewTerm,hnot]

#print axioms finitePlaquetteTelescope
#print axioms JSkew_eq_cloudIndices
#print axioms actualJSkewPlaquetteIdentity
end
end ASEPTwoPin
