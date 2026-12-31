import KlingerLocalRoute

noncomputable section
namespace PushyBethe
variable {b k : ℕ}

def pathSet (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool) (x : Address) : Finset Address :=
  (pathUsed r ω x).getD ∅

theorem pathSet_nil (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool) :
    pathSet r ω []=∅ := by simp [pathSet,pathUsed_nil]

theorem pathUsed_child_some (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool)
    {a : Address} {j : ℕ} {U : Finset Address}
    (h : pathUsed r ω (a++[j])=some U) :
    ∃ A : Finset Address, pathUsed r ω a=some A ∧
      (coneAvailable b k ω (a++[j]) A).Nonempty ∧
      U=insert (r.terminal (a++[j]) (coneAvailable b k ω (a++[j]) A)) A := by
  classical
  rw [pathUsed_child] at h
  unfold pathStep at h
  cases hp:pathUsed r ω a with
  | none => simp [hp] at h
  | some A =>
    simp only [hp,Option.bind_some] at h
    split_ifs at h with hs
    · exact ⟨A,rfl,hs,(Option.some.inj h).symm⟩

theorem pathUsed_prefix (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool)
    {a x : Address} {U : Finset Address} (hax : addressPrefix a x)
    (hx : pathUsed r ω x=some U) :
    ∃ V : Finset Address, pathUsed r ω a=some V ∧ V⊆U := by
  obtain ⟨w,rfl⟩ := hax
  induction w using List.reverseRecOn generalizing U with
  | nil => exact ⟨U,by simpa using hx,Finset.Subset.rfl⟩
  | append_singleton w j ih =>
    rw [←List.append_assoc] at hx
    obtain ⟨A,ha,hn,rfl⟩ := pathUsed_child_some r ω hx
    obtain ⟨V,hv,hsub⟩ := ih ha
    exact ⟨V,hv,hsub.trans (Finset.subset_insert _ _)⟩

theorem pathSet_prefix_subset (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool)
    {a x : Address} {U : Finset Address} (hax : addressPrefix a x)
    (hx : pathUsed r ω x=some U) : pathSet r ω a⊆pathSet r ω x := by
  obtain ⟨V,hv,hsub⟩ := pathUsed_prefix r ω hax hx
  simpa [pathSet,hv,hx] using hsub

theorem pathUsed_token_source (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool)
    {x : Address} {U : Finset Address} (hx : pathUsed r ω x=some U) {t : Address}
    (ht : t∈U) :
    ∃ y, addressPrefix y x ∧ t∈descBall b y k ∧ t∈pathSet r ω y := by
  induction x using List.reverseRecOn generalizing U with
  | nil =>
    rw [pathUsed_nil] at hx
    have he:=Option.some.inj hx
    rw [←he] at ht
    exact False.elim (Finset.notMem_empty _ ht)
  | append_singleton a j ih =>
    obtain ⟨A,ha,hn,rfl⟩:=pathUsed_child_some r ω hx
    rcases Finset.mem_insert.mp ht with he|ht
    · have hs : coneAvailable b k ω (a++[j]) A ⊆ descBall b (a++[j]) k := Finset.filter_subset _ _
      have hh := (r.legal _ _ hn hs).1
      refine ⟨a++[j],addressPrefix_refl _,?_,?_⟩
      · rw [he]; exact hs hh
      · rw [pathSet,hx]; exact Finset.mem_insert.mpr (Or.inl he)
    · obtain ⟨y,hy,hyt,hyp⟩:=ih ha ht
      exact ⟨y,addressPrefix_trans hy ⟨[j],rfl⟩,hyt,hyp⟩

#print axioms pathUsed_child_some
#print axioms pathUsed_prefix
#print axioms pathUsed_token_source
end PushyBethe
