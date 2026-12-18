import WannierLayers
namespace WannierLayers
abbrev Site := ℤ × ℤ × ℤ
def lev (x : Site) : ℤ := x.2.2
def line (u v z : ℤ) : Site := (u,v,z)
def aligned (B : Set ℤ) : Set Site := {x | lev x ∈ B}
def nn (x y : Site) : Prop :=
  |x.1-y.1|+|x.2.1-y.2.1|+|lev x-lev y|=1
def openNN (S : Set Site) (x y : Site) : Prop := x ∉ S ∧ y ∉ S ∧ nn x y
def component (S : Set Site) (x y : Site) : Prop :=
  x ∉ S ∧ y ∉ S ∧ Relation.ReflTransGen (openNN S) x y
def Osc3 (H : ℤ → ℤ) (C : ℤ) (S : Set Site) : Prop :=
  ∀ x y, component S x y → |H (lev x)-H (lev y)| ≤ C
def Cube (a : Site) (L : ℕ) (x : Site) : Prop :=
  a.1≤x.1 ∧ x.1<a.1+L ∧ a.2.1≤x.2.1 ∧ x.2.1<a.2.1+L ∧ lev a≤lev x ∧ lev x<lev a+L
def Sparse3 (S : Set Site) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ L₀ : ℕ, ∀ (L : ℕ), L₀≤L → ∀ (a : Site) (D : Finset Site),
    (∀ x ∈ D, x ∈ S ∧ Cube a L x) → (D.card:ℝ)≤ε*(L:ℝ)^3

theorem clear_path_aligned {B : Set ℤ} {x y : Site}
    (hx : x ∉ aligned B) (hp : Relation.ReflTransGen (openNN (aligned B)) x y) :
    ∀ k, min (lev x) (lev y) ≤ k → k ≤ max (lev x) (lev y) → k ∉ B := by
  induction hp with
  | refl =>
    intro k h₁ h₂
    have e : k=lev x := by simpa using le_antisymm h₂ h₁
    exact e ▸ hx
  | @tail b c _ hbc ih =>
    intro k h₁ h₂ hk
    have hb : |lev b-lev c|≤1 := by
      have z := hbc.2.2
      unfold nn at z
      have := abs_nonneg (b.1-c.1)
      have := abs_nonneg (b.2.1-c.2.1)
      omega
    have bd := abs_le.mp hb
    rcases le_total (lev x) (lev b) with ho | ho <;>
      rcases le_total (lev x) (lev c) with ho' | ho'
    · rw [min_eq_left ho'] at h₁
      rw [max_eq_right ho'] at h₂
      by_cases hh : k ≤ lev b
      · exact ih k (by rw [min_eq_left ho]; exact h₁)
          (by rw [max_eq_right ho]; exact hh) hk
      · have e : k=lev c := by omega
        apply hbc.2.1
        change lev c ∈ B
        rwa [← e]
    · rw [min_eq_right ho'] at h₁
      rw [max_eq_left ho'] at h₂
      by_cases hh : lev x≤k
      · exact ih k (by rw [min_eq_left ho]; exact hh)
          (by rw [max_eq_right ho]; omega) hk
      · have e : k=lev c := by omega
        apply hbc.2.1
        change lev c ∈ B
        rwa [← e]
    · rw [min_eq_left ho'] at h₁
      rw [max_eq_right ho'] at h₂
      by_cases hh : k≤lev x
      · exact ih k (by rw [min_eq_right ho]; omega)
          (by rw [max_eq_left ho]; exact hh) hk
      · have e : k=lev c := by omega
        apply hbc.2.1
        change lev c ∈ B
        rwa [← e]
    · rw [min_eq_right ho'] at h₁
      rw [max_eq_left ho'] at h₂
      by_cases hh : lev b≤k
      · exact ih k (by rw [min_eq_right ho]; exact hh)
          (by rw [max_eq_left ho]; exact h₂) hk
      · have e : k=lev c := by omega
        apply hbc.2.1
        change lev c ∈ B
        rwa [← e]

theorem aligned_osc {H C B} (hb : BoundedRemainingOscillation H C B) :
    Osc3 H C (aligned B) := by
  intro x y ⟨hx,hy,hp⟩
  let i := (min (lev x) (lev y), max (lev x) (lev y))
  have hd : Disjoint (span i) B :=
    Set.disjoint_left.mpr (fun k hk h => clear_path_aligned hx hp k hk.1 hk.2 h)
  exact hb i hd _ ⟨min_le_left _ _,le_max_left _ _⟩ _
    ⟨min_le_right _ _,le_max_right _ _⟩

theorem vertical_path {S : Set Site} (u v l : ℤ) (k : ℕ)
    (h : ∀ z, l≤z → z≤l+k → line u v z∉S) :
    Relation.ReflTransGen (openNN S) (line u v l) (line u v (l+k)) := by
  induction k with
  | zero => simpa using (Relation.ReflTransGen.refl :
      Relation.ReflTransGen (openNN S) (line u v l) (line u v l))
  | succ k ih =>
    have pre := ih (fun z h₁ h₂ => h z h₁ (by omega))
    refine pre.tail ⟨h _ (by omega) (by omega),h _ (by omega) (by omega),?_⟩
    simp only [nn,line,lev,sub_self,abs_zero,zero_add]
    rw [show l+(k:ℤ)-(l+(k+1:ℕ)) = -1 by push_cast; ring]
    norm_num

theorem every_bad_hits_line {H C S} (hs : Osc3 H C S)
    (i : ℤ×ℤ) (hi : bad H C i) (u v : ℤ) :
    ∃ z ∈ span i, line u v z ∈ S := by
  by_contra! h
  obtain ⟨a,ha,b,hb,hab⟩ := hi
  let l := min a b
  let r := max a b
  have hlo : i.1≤l := le_min ha.1 hb.1
  have hro : r ≤ i.2 := max_le ha.2 hb.2
  have hlr : l≤r := (min_le_left a b).trans (le_max_left a b)
  have hpath : Relation.ReflTransGen (openNN S) (line u v l) (line u v r) := by
    have hz : l+((r-l).toNat:ℤ)=r := by omega
    have p := vertical_path (S:=S) u v l (r-l).toNat
      (fun z hz₁ hz₂ => h z ⟨hlo.trans hz₁,by rw [hz] at hz₂; exact hz₂.trans hro⟩)
    rwa [hz] at p
  have ho := hs (line u v l) (line u v r)
    ⟨h l ⟨hlo,hlr.trans hro⟩,h r ⟨hlo.trans hlr,hro⟩,hpath⟩
  change |H l-H r|≤C at ho
  rcases le_total a b with hle | hle
  · rw [show l=a from min_eq_left hle, show r=b from max_eq_right hle] at ho
    exact (not_lt_of_ge ho) hab
  · have hp : |H b-H a|=|H a-H b| := abs_sub_comm _ _
    exact (not_lt_of_ge (by simpa [l,r,min_eq_right hle,max_eq_left hle,hp] using ho)) hab

theorem aligned_sparse {B : Set ℤ} (hB : Sparse B) : Sparse3 (aligned B) := by
  classical
  intro ε hε
  obtain ⟨L₀,h⟩ := hB ε hε
  refine ⟨L₀,fun L hL a D hD => ?_⟩
  let X := Finset.Ico a.1 (a.1+(L:ℤ))
  let Y := Finset.Ico a.2.1 (a.2.1+(L:ℤ))
  let Z := (Finset.Ico (lev a) (lev a+(L:ℤ))).filter (fun z => z∈B)
  have hZ : (Z.card:ℝ) ≤ ε*L := by
    apply h L hL (lev a)
    intro z hz
    have k := Finset.mem_filter.mp hz
    exact ⟨k.2,(Finset.mem_Ico.mp k.1).1,(Finset.mem_Ico.mp k.1).2⟩
  have hcard : D.card ≤ (X.product (Y.product Z)).card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hb,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hD x hx
    exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨h₁,h₂⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨h₃,h₄⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h₅,h₆⟩,hb⟩⟩⟩
  have hX : X.card = L := by simp [X,Int.card_Ico]
  have hY : Y.card = L := by simp [Y,Int.card_Ico]
  have p₁ : (X.product (Y.product Z)).card = X.card*(Y.product Z).card :=
    Finset.card_product X (Y.product Z)
  have p₂ : (Y.product Z).card = Y.card*Z.card := Finset.card_product Y Z
  rw [p₁,p₂,hX,hY] at hcard
  have hc : (D.card:ℝ) ≤ (L:ℝ)*((L:ℝ)*Z.card) := by exact_mod_cast hcard
  calc
    _ ≤ _ := hc
    _ ≤ (L:ℝ)*((L:ℝ)*(ε*L)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ (by positivity)) (by positivity)
    _ = _ := by ring

theorem spatial_implies_packing {H C S} (hS : Sparse3 S) (ho : Osc3 H C S) :
    PackingZero H C := by
  classical
  intro ε hε
  obtain ⟨L₀,h⟩ := hS ε hε
  refine ⟨max L₀ 1,fun L hL a D hd hp => ?_⟩
  let X := Finset.Ico (0:ℤ) (L:ℤ)
  let E := X.product (X.product D)
  let z (x : ℤ×ℤ×(ℤ×ℤ)) := if hx : x.2.2∈D then
    Classical.choose (every_bad_hits_line ho x.2.2 (hd _ hx).1 x.1 x.2.1) else 0
  have hz (x) (hx : x.2.2∈D) :
      z x ∈ span x.2.2 ∧ line x.1 x.2.1 (z x) ∈ S := by
    simpa [z,hx] using Classical.choose_spec
      (every_bad_hits_line ho x.2.2 (hd _ hx).1 x.1 x.2.1)
  let place (x : ℤ×ℤ×(ℤ×ℤ)) := line x.1 x.2.1 (z x)
  have hj : Set.InjOn place (↑E : Set (ℤ×ℤ×(ℤ×ℤ))) := by
    intro x hx y hy hxy
    have xd := (Finset.mem_product.mp (Finset.mem_product.mp hx).2).2
    have yd := (Finset.mem_product.mp (Finset.mem_product.mp hy).2).2
    have h₁ : x.1=y.1 := congrArg (fun t : Site => t.1) hxy
    have h₂ : x.2.1=y.2.1 := congrArg (fun t : Site => t.2.1) hxy
    have h₃ : z x=z y := congrArg lev hxy
    have h₄ : x.2.2=y.2.2 := by
      by_contra hn
      exact Set.disjoint_left.mp (hp xd yd hn) (hz x xd).1
        (show z x ∈ span y.2.2 from h₃.symm ▸ (hz y yd).1)
    exact Prod.ext h₁ (Prod.ext h₂ h₄)
  have hc : ((E.image place).card:ℝ) ≤ ε*(L:ℝ)^3 := by
    apply h L ((le_max_left _ _).trans hL) (line 0 0 a)
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hx₁,hxrest⟩ := Finset.mem_product.mp hx
    obtain ⟨hx₂,hxd⟩ := Finset.mem_product.mp hxrest
    obtain ⟨hz₁,hz₂⟩ := (hz x hxd).1
    exact ⟨(hz x hxd).2,(Finset.mem_Ico.mp hx₁).1,by simpa [place,line] using (Finset.mem_Ico.mp hx₁).2,
      (Finset.mem_Ico.mp hx₂).1,by simpa [place,line] using (Finset.mem_Ico.mp hx₂).2,
      (hd _ hxd).2.1.trans hz₁,hz₂.trans_lt (hd _ hxd).2.2⟩
  rw [Finset.card_image_iff.mpr hj] at hc
  have hX : X.card = L := by simp [X,Int.card_Ico]
  have p₁ : E.card = X.card*(X.product D).card := Finset.card_product X (X.product D)
  have p₂ : (X.product D).card = X.card*D.card := Finset.card_product X D
  rw [p₁,p₂,hX,Nat.cast_mul,Nat.cast_mul] at hc
  have hpos : 0 < (L:ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hL))
  apply (mul_le_mul_iff_right₀ (show 0<(L:ℝ)^2 by positivity)).mp
  nlinarith only [hc]

/-- The spatial and level deletion criteria for a coordinate-aligned stack
are equivalent, with actual nearest-neighbour connected components. -/
theorem spatial_iff_level_deletion (H : ℤ→ℤ) (C : ℤ) :
    (∃ S : Set Site, Sparse3 S ∧ Osc3 H C S) ↔
      ∃ B : Set ℤ, Sparse B ∧ BoundedRemainingOscillation H C B := by
  constructor
  · rintro ⟨S,hs,ho⟩
    exact (layer_packing_iff_sparse_deletion H C).mp (spatial_implies_packing hs ho)
  · rintro ⟨B,hb,h⟩
    exact ⟨aligned B,aligned_sparse hb,aligned_osc h⟩
end WannierLayers
#print axioms WannierLayers.spatial_iff_level_deletion
