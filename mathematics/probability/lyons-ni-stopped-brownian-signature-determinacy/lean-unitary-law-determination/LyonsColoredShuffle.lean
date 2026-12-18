import LyonsState
noncomputable section
namespace LyonsTransport
variable {A : Type*}

def eraseColor : List (A ⊕ A) → List A := List.map (Sum.elim id id)

def leftWord : List (A ⊕ A) → List A :=
  List.filterMap (Sum.elim some (fun _ => none))

def rightWord : List (A ⊕ A) → List A :=
  List.filterMap (Sum.elim (fun _ => none) some)

def taggedShuffle : List A → List A → List (List (A⊕A))
  | [], v => [v.map Sum.inr]
  | a::u, [] => [(a::u).map Sum.inl]
  | a::u, b::v =>
    (taggedShuffle u (b::v)).map (Sum.inl a :: ·) ++
    (taggedShuffle (a::u) v).map (Sum.inr b :: ·)
termination_by u v => u.length+v.length
decreasing_by all_goals simp_wf

theorem taggedShuffle_erase (u v : List A) :
    (taggedShuffle u v).map eraseColor = SignatureShuffle.shuffles u v := by
  induction u,v using taggedShuffle.induct with
  | case1 v => simp [taggedShuffle,SignatureShuffle.shuffles,eraseColor,List.map_map,Function.comp_def]
  | case2 a u => simp [taggedShuffle,SignatureShuffle.shuffles,eraseColor,List.map_map,Function.comp_def]
  | case3 a u b v ih₁ ih₂ =>
    simp only [taggedShuffle,SignatureShuffle.shuffles,List.map_append,List.map_map]
    rw [← ih₁,← ih₂]
    simp [List.map_map,Function.comp_def,eraseColor]

theorem taggedShuffle_mem_iff (u v : List A) (x : List (A⊕A)) :
    x ∈ taggedShuffle u v ↔ leftWord x=u ∧ rightWord x=v := by
  induction u,v using taggedShuffle.induct generalizing x with
  | case1 v =>
    constructor
    · rw [taggedShuffle,List.mem_singleton]
      intro h
      subst x
      induction v with
      | nil => simp [leftWord,rightWord]
      | cons b v ih =>
        exact ⟨ih.1,congrArg (b::·) ih.2⟩
    · intro h
      have aux (x : List (A⊕A)) (hx : leftWord x=[]) :
          x=(rightWord x).map Sum.inr := by
        induction x with
        | nil => rfl
        | cons y x ih =>
          cases y with
          | inl b => simp [leftWord] at hx
          | inr b => exact congrArg (Sum.inr b :: ·) (ih hx)
      rw [taggedShuffle,List.mem_singleton,← h.2]
      exact aux x h.1
  | case2 a u =>
    constructor
    · rw [taggedShuffle,List.mem_singleton]
      intro h
      subst x
      have aux (w : List A) : leftWord (w.map Sum.inl : List (A⊕A))=w ∧
          rightWord (w.map Sum.inl : List (A⊕A))=[] := by
        induction w with
        | nil => simp [leftWord,rightWord]
        | cons b w ih => exact ⟨congrArg (b::·) ih.1,ih.2⟩
      exact aux (a::u)
    · intro hx
      have aux (x : List (A⊕A)) (h : rightWord x=[]) :
          x=(leftWord x).map Sum.inl := by
        induction x with
        | nil => rfl
        | cons y x ih =>
          cases y with
          | inr b => simp [rightWord] at h
          | inl b => exact congrArg (Sum.inl b :: ·) (ih h)
      rw [taggedShuffle,List.mem_singleton,← hx.1]
      exact aux x hx.2
  | case3 a u b v ih₁ ih₂ =>
    cases x with
    | nil => simp [taggedShuffle,leftWord,rightWord]
    | cons c x =>
      cases c with
      | inl h =>
        simp [taggedShuffle,List.mem_map,ih₁,ih₂,leftWord,rightWord, and_assoc]
        rw [eq_comm (a:=a) (b:=h)]
        tauto
      | inr h =>
        simp [taggedShuffle,List.mem_map,ih₁,ih₂,leftWord,rightWord]
        tauto

theorem taggedShuffle_nodup (u v : List A) : (taggedShuffle u v).Nodup := by
  induction u,v using taggedShuffle.induct with
  | case1 v => simp [taggedShuffle]
  | case2 a u => simp [taggedShuffle]
  | case3 a u b v ih₁ ih₂ =>
    simp only [taggedShuffle,List.nodup_append]
    refine ⟨ih₁.map (fun _ _ H => List.cons.inj H |>.2), ih₂.map
      (fun _ _ H => List.cons.inj H |>.2),?_⟩
    simp only [List.disjoint_iff_ne,List.mem_map]
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hn
    cases hn

#print axioms taggedShuffle_mem_iff
#print axioms taggedShuffle_nodup
end LyonsTransport
