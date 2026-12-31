import KlingerTreePrefix

noncomputable section
open scoped BigOperators
namespace PushyBethe

def AddressAntichain (F : Finset Address) : Prop :=
  ∀ x∈F, ∀ y∈F, x≠y → ¬addressPrefix x y

def frontierRegion (b k : ℕ) (F : Finset Address) : Finset Address :=
  F.biUnion (fun x => descBall b x k)

theorem frontierRegion_mem {b k : ℕ} {F : Finset Address} {a : Address} :
    a∈frontierRegion b k F ↔ ∃ x∈F, a∈descBall b x k :=
  Finset.mem_biUnion

theorem frontierRegion_card {b k : ℕ} {F : Finset Address} (hF : AddressAntichain F) :
    (frontierRegion b k F).card=F.card*(∑ n ∈ Finset.range (k+1),b^n) := by
  unfold frontierRegion
  rw [Finset.card_biUnion]
  · simp_rw [descBall_card]
    simp [nsmul_eq_mul]
  · intro x hx y hy hxy
    exact descBall_disjoint (hF x hx y hy hxy) (hF y hy x hx hxy.symm)

theorem frontierRegion_erase {b k : ℕ} {F : Finset Address} {x : Address} (hx : x∈F) :
    frontierRegion b k F=frontierRegion b k (F.erase x) ∪ descBall b x k := by
  ext a
  simp only [frontierRegion_mem,Finset.mem_union,Finset.mem_erase]
  constructor
  · rintro ⟨v,hv,ha⟩
    by_cases he : v=x
    · right; rwa [he] at ha
    · exact Or.inl ⟨v,⟨he,hv⟩,ha⟩
  · rintro (⟨v,⟨hv',hv⟩,ha⟩|ha)
    · exact ⟨v,hv,ha⟩
    · exact ⟨x,hx,ha⟩

theorem frontierRegion_erase_disjoint {b k : ℕ} {F : Finset Address} {x : Address}
    (hx : x∈F) (hF : AddressAntichain F) :
    Disjoint (frontierRegion b k (F.erase x)) (descBall b x k) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨v,hv,hav⟩ := frontierRegion_mem.mp ha
  have hv' := Finset.mem_erase.mp hv
  exact (Finset.disjoint_left.mp (descBall_disjoint (hF v hv'.2 x hx hv'.1)
    (hF x hx v hv'.2 hv'.1.symm))) hav hb

def expandFrontier (b : ℕ) (F : Finset Address) (x : Address) : Finset Address :=
  F.erase x ∪ childAddress b x

theorem expandFrontier_antichain {b : ℕ} {F : Finset Address} {x : Address}
    (hx : x∈F) (hF : AddressAntichain F) :
    AddressAntichain (expandFrontier b F x) := by
  intro a ha c hc hac hpre
  simp only [expandFrontier,Finset.mem_union,Finset.mem_erase] at ha hc
  rcases ha with ⟨ha',ha⟩|ha <;> rcases hc with ⟨hc',hc⟩|hc
  · exact hF a ha c hc hac hpre
  · have hh := addressPrefix_comparable hpre (childAddress_prefix hc)
    exact hh.elim (hF a ha x hx ha') (hF x hx a ha ha'.symm)
  · exact hF x hx c hc hc'.symm (addressPrefix_trans (childAddress_prefix ha) hpre)
  · exact (childAddress_incomparable ha hc hac).1 hpre

theorem frontierRegion_union (b k : ℕ) (A B : Finset Address) :
    frontierRegion b k (A∪B)=frontierRegion b k A ∪ frontierRegion b k B := by
  ext a
  simp only [frontierRegion_mem,Finset.mem_union]
  constructor
  · rintro ⟨x,h|h,ha⟩; exact Or.inl ⟨x,h,ha⟩; exact Or.inr ⟨x,h,ha⟩
  · rintro (⟨x,h,ha⟩|⟨x,h,ha⟩); exact ⟨x,Or.inl h,ha⟩; exact ⟨x,Or.inr h,ha⟩

theorem frontierRegion_expand (b k : ℕ) (F : Finset Address) (x : Address) :
    frontierRegion b k (expandFrontier b F x)=
      frontierRegion b k (F.erase x) ∪ (descBall b x k).erase x ∪ descLayer b x (k+1) := by
  rw [expandFrontier,frontierRegion_union]
  change _ = _
  rw [show frontierRegion b k (childAddress b x)=(descBall b x k).erase x ∪ descLayer b x (k+1) by
    exact descBall_child_union b k x]
  simp [Finset.union_assoc]

theorem expanded_children_fresh {b k : ℕ} {F : Finset Address} {x : Address}
    (hx : x∈F) (hF : AddressAntichain F) :
    Disjoint (descLayer b x (k+1)) (frontierRegion b k F) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨v,hv,hav⟩:=frontierRegion_mem.mp hb
  by_cases he : v=x
  · subst v
    have h1:=descLayer_length ha;have h2:=descBall_length_le hav
    omega
  · exact (Finset.disjoint_left.mp (descLayer_ball_disjoint (hF x hx v hv (Ne.symm he))
      (hF v hv x hx he))) ha hav

theorem frontierRegion_expand_exact {b k : ℕ} {F : Finset Address} {x : Address}
    (hx : x∈F) (hF : AddressAntichain F) :
    frontierRegion b k (expandFrontier b F x)=
       (frontierRegion b k F).erase x ∪ descLayer b x (k+1) := by
  rw [frontierRegion_expand,frontierRegion_erase hx]
  have hdisj := frontierRegion_erase_disjoint (b:=b) (k:=k) hx hF
  have hx' : x∈descBall b x k := descBall_mem.mpr ⟨[],by simp,by simp,by simp⟩
  have hnot : x∉frontierRegion b k (F.erase x) := fun h=>Finset.disjoint_left.mp hdisj h hx'
  ext y
  simp only [Finset.mem_union,Finset.mem_erase]
  by_cases he : y=x
  · subst y; simp [hnot]
  · simp [he]

def rootFrontier (b : ℕ) : Finset Address := childAddress (b+1) []

theorem rootFrontier_antichain (b : ℕ) : AddressAntichain (rootFrontier b) := by
  intro x hx y hy he
  exact (childAddress_incomparable hx hy he).1

theorem rootFrontier_card (b : ℕ) : (rootFrontier b).card=b+1 := by
  unfold rootFrontier childAddress
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j h
    simpa using h

theorem root_region_card (b k : ℕ) :
    (frontierRegion b k (rootFrontier b)).card=(b+1)*(∑ n∈Finset.range (k+1),b^n) := by
  rw [frontierRegion_card (rootFrontier_antichain b),rootFrontier_card]

#print axioms frontierRegion_card
#print axioms expandFrontier_antichain
#print axioms expanded_children_fresh
#print axioms frontierRegion_expand_exact
#print axioms root_region_card
end PushyBethe
