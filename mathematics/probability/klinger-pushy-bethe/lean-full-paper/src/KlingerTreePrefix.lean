import KlingerTreeGeometry

noncomputable section
namespace PushyBethe

def addressPrefix (a x : Address) : Prop := ∃ w, x=a++w

theorem addressPrefix_refl (x : Address) : addressPrefix x x := ⟨[],by simp⟩
theorem addressPrefix_trans {a b c : Address} (hab : addressPrefix a b) (hbc : addressPrefix b c) :
    addressPrefix a c := by
  obtain ⟨u,rfl⟩:=hab; obtain ⟨v,rfl⟩:=hbc
  exact ⟨u++v,by simp [List.append_assoc]⟩

theorem addressPrefix_length {a x : Address} (h : addressPrefix a x) : a.length≤x.length := by
  obtain ⟨w,rfl⟩:=h; simp

theorem addressPrefix_take {a x : Address} (h : addressPrefix a x) : x.take a.length=a := by
  obtain ⟨w,rfl⟩:=h
  simp

theorem addressPrefix_of_take {a x : Address} (h : x.take a.length=a) : addressPrefix a x := by
  refine ⟨x.drop a.length,?_⟩
  calc
    x=x.take a.length++x.drop a.length := (List.take_append_drop _ _).symm
    _=a++x.drop a.length := by rw [h]

theorem addressPrefix_comparable {a b x : Address} (ha : addressPrefix a x) (hb : addressPrefix b x) :
    addressPrefix a b ∨ addressPrefix b a := by
  have hat := addressPrefix_take ha
  have hbt := addressPrefix_take hb
  rcases le_total a.length b.length with h|h
  · left; apply addressPrefix_of_take
    rw [←hbt,List.take_take,min_eq_left h,hat]
  · right; apply addressPrefix_of_take
    rw [←hat,List.take_take,min_eq_left h,hbt]

theorem addressPrefix_length_eq {a x : Address} (h : addressPrefix a x) (hl : a.length=x.length) :
    a=x := by
  obtain ⟨w,rfl⟩ := h
  have hw : w=[] := by apply List.length_eq_zero_iff.mp; simp only [List.length_append] at hl; omega
  simp [hw]

theorem descBall_prefix {b k : ℕ} {x y : Address} (hy : y∈descBall b x k) :
    addressPrefix x y := by
  obtain ⟨w,hw,hb,he⟩ := descBall_mem.mp hy
  exact ⟨w,he⟩

theorem descLayer_prefix {b n : ℕ} {x y : Address} (hy : y∈descLayer b x n) :
    addressPrefix x y := by
  obtain ⟨w,hw,hb,he⟩ := descLayer_mem.mp hy
  exact ⟨w,he⟩

theorem descBall_length_le {b k : ℕ} {x y : Address} (hy : y∈descBall b x k) :
    y.length≤x.length+k := by
  obtain ⟨w,hw,hb,rfl⟩ := descBall_mem.mp hy
  simp;omega

theorem descBall_disjoint {b k : ℕ} {x y : Address}
    (hxy : ¬addressPrefix x y) (hyx : ¬addressPrefix y x) :
    Disjoint (descBall b x k) (descBall b y k) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  exact (addressPrefix_comparable (descBall_prefix ha) (descBall_prefix hb)).elim hxy hyx

theorem descLayer_ball_disjoint {b k n : ℕ} {x y : Address}
    (hxy : ¬addressPrefix x y) (hyx : ¬addressPrefix y x) :
    Disjoint (descLayer b x n) (descBall b y k) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  exact (addressPrefix_comparable (descLayer_prefix ha) (descBall_prefix hb)).elim hxy hyx

theorem childAddress_prefix {b : ℕ} {x y : Address} (hy : y∈childAddress b x) :
    addressPrefix x y := by
  obtain ⟨j,hj,rfl⟩:=childAddress_mem.mp hy
  exact ⟨[j],rfl⟩

theorem childAddress_length {b : ℕ} {x y : Address} (hy : y∈childAddress b x) :
    y.length=x.length+1 := by
  obtain ⟨j,hj,rfl⟩:=childAddress_mem.mp hy
  simp

theorem childAddress_incomparable {b : ℕ} {x a c : Address}
    (ha : a∈childAddress b x) (hc : c∈childAddress b x) (he : a≠c) :
    ¬addressPrefix a c ∧ ¬addressPrefix c a := by
  have h1:=childAddress_length ha
  have h2:=childAddress_length hc
  exact ⟨fun h=>he (addressPrefix_length_eq h (by omega)),
    fun h=>he (addressPrefix_length_eq h (by omega)).symm⟩

theorem descLayer_fresh_vs_ancestor {b k : ℕ} {x v : Address}
    (h : addressPrefix v x) (hn : v≠x) :
    Disjoint (descLayer b x (k+1)) (descLayer b v (k+1)) := by
  apply Finset.disjoint_left.mpr
  intro y hy hz
  have h1:=descLayer_length hy
  have h2:=descLayer_length hz
  exact hn (addressPrefix_length_eq h (by omega))

#print axioms addressPrefix_comparable
#print axioms descBall_disjoint
#print axioms childAddress_incomparable
#print axioms descLayer_fresh_vs_ancestor
end PushyBethe
