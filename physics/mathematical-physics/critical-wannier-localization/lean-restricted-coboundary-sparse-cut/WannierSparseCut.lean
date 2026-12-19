import Mathlib
open Set Filter
open scoped Topology
namespace WannierSparseCut
abbrev Site := Fin 3 → ℤ

def step (j : Fin 3) (x : Site) : Site := fun i => x i + if i = j then 1 else 0

def back (j : Fin 3) (x : Site) : Site := fun i => x i - if i = j then 1 else 0

theorem step_back (j : Fin 3) (x : Site) : step j (back j x) = x := by
  funext i
  simp [step,back]

theorem back_step (j : Fin 3) (x : Site) : back j (step j x) = x := by
  funext i
  simp [step,back]

def Adj (x y : Site) : Prop := ∃ j : Fin 3, y = step j x ∨ x = step j y

theorem adj_symm {x y : Site} : Adj x y → Adj y x := by
  rintro ⟨j,h⟩
  exact ⟨j,h.symm⟩

def Allowed (S : Set Site) (x y : Site) : Prop := x ∉ S ∧ y ∉ S ∧ Adj x y

def SameComponent (S : Set Site) (x y : Site) : Prop :=
  x ∉ S ∧ y ∉ S ∧ Relation.ReflTransGen (Allowed S) x y

theorem same_refl {S : Set Site} {x : Site} (hx : x ∉ S) : SameComponent S x x :=
  ⟨hx,hx,Relation.ReflTransGen.refl⟩

theorem same_symm {S : Set Site} {x y : Site} (h : SameComponent S x y) :
    SameComponent S y x := by
  refine ⟨h.2.1,h.1,?_⟩
  exact h.2.2.symmetric (fun _ _ h => ⟨h.2.1,h.1,adj_symm h.2.2⟩)

theorem same_trans {S : Set Site} {x y z : Site} (h : SameComponent S x y)
    (g : SameComponent S y z) : SameComponent S x z :=
  ⟨h.1,g.2.1,h.2.2.trans g.2.2⟩

def OscBound (S : Set Site) (h : Site → ℤ) (C : ℤ) : Prop :=
  ∀ x y, SameComponent S x y → |h x - h y| ≤ C

def errorSet (h r : Site → ℤ) (j : Fin 3) : Set Site :=
  {x | h (step j x) - h x ≠ r (step j x) - r x}

def boundaryBad (h r : Site → ℤ) : Set Site :=
  ⋃ j : Fin 3, (errorSet h r j ∪ step j '' errorSet h r j)

theorem constant_on_remaining (h r : Site → ℤ) {x y : Site}
    (hxy : SameComponent (boundaryBad h r) x y) : h x-r x = h y-r y := by
  have he {u v : Site} (huv : Allowed (boundaryBad h r) u v) : h u-r u = h v-r v := by
    obtain ⟨hu,hv,j,hj | hj⟩ := huv
    · have hh : u ∉ errorSet h r j := fun hbad => hu (mem_iUnion.2 ⟨j,Or.inl hbad⟩)
      change ¬_ ≠ _ at hh
      have hh := not_ne_iff.1 hh
      rw [hj]
      linarith
    · have hh : v ∉ errorSet h r j := fun hbad => hv (mem_iUnion.2 ⟨j,Or.inl hbad⟩)
      change ¬_ ≠ _ at hh
      have hh := not_ne_iff.1 hh
      rw [hj]
      linarith
  have ht := hxy.2.2
  clear hxy
  induction ht with
  | refl => rfl
  | tail _ ha ih => exact ih.trans (he ha)

theorem rank_osc_after_removal (h r : Site → ℤ) {M : ℤ} (hr : ∀ x, |r x| ≤ M) :
    OscBound (boundaryBad h r) h (2*M) := by
  intro x y hxy
  have hh := constant_on_remaining h r hxy
  rw [show h x - h y = r x-r y by linarith]
  exact (abs_sub _ _).trans (by linarith [hr x,hr y])

noncomputable def componentPick (A : Set Site) : Site := by
  classical exact if h : A.Nonempty then h.choose else 0

lemma componentPick_mem {A : Set Site} (h : A.Nonempty) : componentPick A ∈ A := by
  unfold componentPick
  rw [dif_pos h]
  exact h.choose_spec

noncomputable def correction (S : Set Site) (h : Site → ℤ) (x : Site) : ℤ := by
  classical
  exact if x ∉ S then h x - h (componentPick {y | SameComponent S x y}) else 0

lemma correction_bound {S : Set Site} {h : Site → ℤ} {C : ℤ} (hC : 0 ≤ C)
    (ho : OscBound S h C) (x : Site) : |correction S h x| ≤ C := by
  classical
  unfold correction
  by_cases hx : x ∉ S
  · rw [if_pos hx]
    exact ho x _ (componentPick_mem (show {y | SameComponent S x y}.Nonempty
      from ⟨x,same_refl hx⟩))
  · rw [if_neg hx,abs_zero]
    exact hC

lemma same_mem_class {S : Set Site} {x y : Site} (h : SameComponent S x y) :
    {z | SameComponent S x z} = {z | SameComponent S y z} := by
  ext z
  exact ⟨same_trans (same_symm h),same_trans h⟩

lemma correction_error_subset (S : Set Site) (h : Site → ℤ) (j : Fin 3) :
    errorSet h (correction S h) j ⊆ S ∪ step j ⁻¹' S := by
  classical
  intro x hx
  by_contra! hh
  have hx0 : x ∉ S := fun h => hh (Or.inl h)
  have hy0 : step j x ∉ S := fun h => hh (Or.inr h)
  have hA : Allowed S x (step j x) := ⟨hx0,hy0,⟨j,Or.inl rfl⟩⟩
  have hSame : SameComponent S x (step j x) := ⟨hx0,hy0,Relation.ReflTransGen.single hA⟩
  have he := same_mem_class hSame
  apply hx
  simp only [correction,if_pos hx0,if_pos hy0]
  rw [he]
  omega

def cube (b : Site) (L : ℕ) : Set Site :=
  {x | ∀ i, b i ≤ x i ∧ x i < b i + (L:ℤ)}

lemma cube_finite (b : Site) (L : ℕ) : (cube b L).Finite := by
  classical
  rw [show cube b L = Set.pi Set.univ (fun i => Ico (b i) (b i + (L:ℤ))) by
    ext x; simp [cube,Set.mem_pi]]
  exact Set.Finite.pi (fun i => Set.finite_Ico _ _)

def Sparse (S : Set Site) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ L : ℕ in atTop, ∀ b : Site,
    ((S ∩ cube b L).ncard : ℝ) ≤ η * (L:ℝ)^3

lemma sparse_mono {S T : Set Site} (hst : S ⊆ T) (hT : Sparse T) : Sparse S := by
  intro η hη
  filter_upwards [hT η hη] with L hL b
  exact (show ((S ∩ cube b L).ncard:ℝ) ≤ (T ∩ cube b L).ncard by
    exact_mod_cast Set.ncard_le_ncard (inter_subset_inter_left _ hst) 
      ((cube_finite b L).subset inter_subset_right)).trans (hL b)

lemma sparse_union {S T : Set Site} (hS : Sparse S) (hT : Sparse T) : Sparse (S ∪ T) := by
  intro η hη
  filter_upwards [hS (η/2) (by positivity),hT (η/2) (by positivity)] with L hs ht b
  rw [union_inter_distrib_right]
  have hc := Set.ncard_union_le (s := S ∩ cube b L) (t := T ∩ cube b L)
  have hh : (((S ∩ cube b L) ∪ T ∩ cube b L).ncard:ℝ) ≤
      (S ∩ cube b L).ncard + (T ∩ cube b L).ncard := by exact_mod_cast hc
  nlinarith [hs b,ht b]

lemma sparse_empty : Sparse (∅ : Set Site) := by
  intro η hη
  exact Eventually.of_forall (fun L b => by simp [show 0 ≤ η * (L:ℝ)^3 by positivity])

lemma cube_step_iff (b x : Site) (L : ℕ) (j : Fin 3) :
    step j x ∈ cube b L ↔ x ∈ cube (back j b) L := by
  simp only [cube,mem_setOf_eq,step,back]
  constructor <;> intro h i <;> specialize h i <;> omega

lemma sparse_step_image {S : Set Site} (hS : Sparse S) (j : Fin 3) : Sparse (step j '' S) := by
  intro η hη
  filter_upwards [hS η hη] with L hh b
  have he : (step j '' S) ∩ cube b L = step j '' (S ∩ cube (back j b) L) := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hc⟩
      exact ⟨y,⟨hy,(cube_step_iff b y L j).1 hc⟩,rfl⟩
    · rintro ⟨y,⟨hy,hc⟩,rfl⟩
      exact ⟨⟨y,hy,rfl⟩,(cube_step_iff b y L j).2 hc⟩
  have hinj : Function.Injective (step j) := fun x y h =>
    (back_step j x).symm.trans ((congrArg (back j) h).trans (back_step j y))
  rw [he,Set.ncard_image_of_injective _ hinj]
  exact hh (back j b)

lemma sparse_step_preimage {S : Set Site} (hS : Sparse S) (j : Fin 3) : Sparse (step j ⁻¹' S) := by
  intro η hη
  filter_upwards [hS η hη] with L hh b
  have he : (step j ⁻¹' S) ∩ cube b L = back j '' (S ∩ cube (step j b) L) := by
    ext x
    constructor
    · intro hx
      exact ⟨step j x,⟨hx.1,(cube_step_iff (step j b) x L j).2 (by simpa only [back_step] using hx.2)⟩,back_step j x⟩
    · rintro ⟨y,⟨hy,hc⟩,rfl⟩
      have hh' := (cube_step_iff (step j b) (back j y) L j).1 (by rwa [step_back])
      exact ⟨by simpa only [mem_preimage,step_back] using hy,by simpa only [back_step] using hh'⟩
  have hinj : Function.Injective (back j) := fun x y h =>
    (step_back j x).symm.trans ((congrArg (step j) h).trans (step_back j y))
  rw [he,Set.ncard_image_of_injective _ hinj]
  exact hh (step j b)

lemma sparse_iUnion_fin {n : ℕ} (S : Fin n → Set Site) (h : ∀ i, Sparse (S i)) :
    Sparse (⋃ i, S i) := by
  induction n with
  | zero => simpa using sparse_empty
  | succ n ih =>
    have hh : (⋃ i, S i) = S 0 ∪ ⋃ i : Fin n, S i.succ := by
      ext x
      simp only [mem_iUnion,mem_union]
      constructor
      · rintro ⟨i,hi⟩
        exact Fin.cases (fun h => Or.inl h) (fun i h => Or.inr ⟨i,h⟩) i hi
      · rintro (h|⟨i,h⟩)
        · exact ⟨0,h⟩
        · exact ⟨i.succ,h⟩
    rw [hh]
    exact sparse_union (h 0) (ih (fun i => S i.succ) (fun i => h i.succ))

theorem sparse_cut_iff_directional_correction (h : Site → ℤ) :
    (∃ S : Set Site, Sparse S ∧ ∃ C : ℤ, 0 ≤ C ∧ OscBound S h C) ↔
    (∃ r : Site → ℤ, ∃ M : ℤ, (∀ x, |r x| ≤ M) ∧ ∀ j, Sparse (errorSet h r j)) := by
  constructor
  · rintro ⟨S,hS,C,hC,ho⟩
    exact ⟨correction S h,C,correction_bound hC ho,
      fun j => sparse_mono (correction_error_subset S h j) (sparse_union hS (sparse_step_preimage hS j))⟩
  · rintro ⟨r,M,hr,hs⟩
    exact ⟨boundaryBad h r,sparse_iUnion_fin _ (fun j => sparse_union (hs j) (sparse_step_image (hs j) j)),
      2*M,by linarith [hr 0,abs_nonneg (r 0)],rank_osc_after_removal h r hr⟩


/-- The §6.5 support theorem concerns arbitrary clopen sets; unlike the final
cut assertion it has no height, gradient, or graph component. -/
def ClopenSpanSupport {X : Type*} [TopologicalSpace X] (ι : Site → X) (Y : Set X) : Prop :=
  ∀ A : Set X, IsClopen A → (Sparse (ι ⁻¹' A) ↔ Disjoint A Y)

lemma continuousInt_bounded {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (R : X → ℤ) (hR : Continuous R) : ∃ M : ℤ, ∀ x, |R x| ≤ M := by
  have hc : IsCompact (Set.range (fun x => |R x|)) := isCompact_range hR.abs
  obtain ⟨M,hM⟩ := hc.bddAbove
  exact ⟨M,fun x => hM ⟨x,rfl⟩⟩

lemma absBound_finite_range (r : Site → ℤ) {M : ℤ} (hm : ∀ x, |r x| ≤ M) :
    (Set.range r).Finite :=
  (Set.finite_Icc (-M) M).subset (fun _ ⟨x,hx⟩ => hx ▸ abs_le.1 (hm x))

lemma coboundary_sparse_iff {X : Type*} [TopologicalSpace X]
    (ι : Site → X) (Y : Set X) (T : Fin 3 → X → X) (hT : ∀ j, Continuous (T j))
    (hComm : ∀ j x, T j (ι x) = ι (step j x))
    (hsup : ClopenSpanSupport ι Y) {h : Site → ℤ} {g : Fin 3 → X → ℤ}
    (hg : ∀ j, Continuous (g j)) (hgrad : ∀ j x, g j (ι x) = h (step j x)-h x)
    {R : X → ℤ} (hR : Continuous R) (j : Fin 3) :
    Sparse (errorSet h (R ∘ ι) j) ↔ ∀ y ∈ Y, g j y = R (T j y)-R y := by
  let A : Set X := {y | g j y ≠ R (T j y) - R y}
  have heq : Continuous (fun y => g j y - (R (T j y) - R y)) :=
    (hg j).sub ((hR.comp (hT j)).sub hR)
  have hcl : IsClopen A := by
    have hpre : IsClopen ((fun y => g j y - (R (T j y) - R y)) ⁻¹' ({0} : Set ℤ)) :=
      (isClopen_discrete _).preimage heq
    have he : A = ((fun y => g j y - (R (T j y) - R y)) ⁻¹' ({0} : Set ℤ))ᶜ := by
      ext x
      simp [A, sub_eq_zero]
    rw [he]
    exact hpre.compl
  have htr : errorSet h (R ∘ ι) j = ι ⁻¹' A := by
    ext x
    change (_ ≠ _) ↔ g j (ι x) ≠ R (T j (ι x))-R (ι x)
    rw [hgrad,hComm]
    rfl
  rw [htr,(hsup A hcl)]
  constructor
  · intro hh y hy
    by_contra he
    exact Set.disjoint_left.1 hh he hy
  · intro hh
    exact Set.disjoint_left.2 (fun y ha hy => ha (hh y hy))

/-- Original §6.6/H.13: the single continuous integer coboundary on the
invariant support is equivalent to a genuine sparse cut on ℤ³. Classical
compactification extension is required only for arbitrary finite-valued
functions; the other extension is the zero-dimensional clopen partition
extension from the closed transversal subset. -/
theorem invariant_support_coboundary_iff_sparse_cut {X : Type*}
    [TopologicalSpace X] [CompactSpace X]
    (ι : Site → X) (Y : Set X) (T : Fin 3 → X → X)
    (hT : ∀ j, Continuous (T j)) (hY : ∀ j y, y ∈ Y → T j y ∈ Y)
    (hComm : ∀ j x, T j (ι x) = ι (step j x))
    (hsup : ClopenSpanSupport ι Y)
    (hExtendLattice : ∀ r : Site → ℤ, (Set.range r).Finite →
      ∃ R : X → ℤ, Continuous R ∧ R ∘ ι = r)
    (hExtendClosed : ∀ R₀ : Y → ℤ, Continuous R₀ →
      ∃ R : X → ℤ, Continuous R ∧ ∀ y : Y, R y = R₀ y)
    (h : Site → ℤ) (g : Fin 3 → X → ℤ) (hg : ∀ j, Continuous (g j))
    (hgrad : ∀ j x, g j (ι x) = h (step j x) - h x) :
    (∃ r : Y → ℤ, Continuous r ∧ ∀ (j : Fin 3) (y : Y),
      g j y = r ⟨T j y, hY j y y.property⟩ - r y) ↔
    (∃ S : Set Site, Sparse S ∧ ∃ C : ℤ, 0 ≤ C ∧ OscBound S h C) := by
  constructor
  · rintro ⟨r,hr,hc⟩
    obtain ⟨R,hR,hRr⟩ := hExtendClosed r hr
    obtain ⟨M,hM⟩ := continuousInt_bounded R hR
    apply (sparse_cut_iff_directional_correction h).2
    refine ⟨R ∘ ι,M,fun x => hM _,fun j => ?_⟩
    apply (coboundary_sparse_iff ι Y T hT hComm hsup hg hgrad hR j).2
    intro y hy
    simpa only [hRr ⟨y,hy⟩, hRr ⟨T j y,hY j y hy⟩] using hc j ⟨y,hy⟩
  · intro hs
    obtain ⟨r,M,hm,hr⟩ := (sparse_cut_iff_directional_correction h).1 hs
    obtain ⟨R,hR,he⟩ := hExtendLattice r (absBound_finite_range r hm)
    refine ⟨fun y => R y,hR.comp continuous_subtype_val,?_⟩
    intro j y
    apply (coboundary_sparse_iff ι Y T hT hComm hsup hg hgrad hR j).1 _ y y.property
    simpa only [he] using hr j


lemma relativeClopen_extends {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] {Y : Set X} (hY : IsClosed Y) (A : Set Y) (hA : IsClopen A) :
    ∃ C : Set X, IsClopen C ∧ (Subtype.val : Y → X) ⁻¹' C = A := by
  classical
  let f : Y → X := Subtype.val
  let K := f '' A
  let L := f '' Aᶜ
  have hf := hY.isClosedEmbedding_subtypeVal
  have hK : IsCompact K := (hf.isClosedMap A hA.1).isCompact
  have hL : IsClosed L := hf.isClosedMap _ hA.compl.1
  have hKL : K ⊆ Lᶜ := by
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact hy ((Subtype.ext he : y=x).symm ▸ hx)
  have hAt (x : K) : ∃ C : Set X, IsClopen C ∧ x.1 ∈ C ∧ C ⊆ Lᶜ :=
    compact_exists_isClopen_in_isOpen hL.isOpen_compl (hKL x.2)
  choose V hV hxV hVL using hAt
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover V (fun x => (hV x).2)
    (fun x hx => mem_iUnion.2 ⟨⟨x,hx⟩,hxV ⟨x,hx⟩⟩)
  let C : Set X := ⋃ i ∈ t, V i
  have hC : IsClopen C := isClopen_biUnion_finset (fun i _ => hV i)
  refine ⟨C,hC,?_⟩
  ext x
  constructor
  · intro hx
    by_contra hxA
    have hh : (x:X) ∈ ⋃ i ∈ t, V i := hx
    obtain ⟨i,hi⟩ := mem_iUnion.1 hh
    obtain ⟨_,hxi⟩ := mem_iUnion.1 hi
    exact hVL i hxi ⟨x,hxA,rfl⟩
  · intro hx
    exact ht ⟨x,hx,rfl⟩

lemma continuousInt_extends_closed {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TotallyDisconnectedSpace X] {Y : Set X} (hY : IsClosed Y)
    (r : Y → ℤ) (hr : Continuous r) :
    ∃ R : X → ℤ, Continuous R ∧ ∀ y : Y, R y = r y := by
  classical
  letI : CompactSpace Y := isCompact_iff_compactSpace.1 hY.isCompact
  let S := (isCompact_range hr).finite_of_discrete.toFinset
  have hS : ∀ y : Y, r y ∈ S := fun y => (Set.Finite.mem_toFinset _).2 ⟨y,rfl⟩
  have hf (z : ℤ) : ∃ C : Set X, IsClopen C ∧
      (Subtype.val : Y → X) ⁻¹' C = r ⁻¹' {z} :=
    relativeClopen_extends hY _ ((isClopen_discrete _).preimage hr)
  choose C hC hc using hf
  let R (x : X) := ∑ z ∈ S, (C z).indicator (fun _ => z) x
  have hRc : Continuous R :=
    continuous_finset_sum _ (fun z _ => (hC z).continuous_indicator continuous_const)
  refine ⟨R,hRc,fun y => ?_⟩
  have he (z : ℤ) : (y:X) ∈ C z ↔ r y = z := by
    change y ∈ (Subtype.val : Y → X) ⁻¹' C z ↔ _
    rw [hc]
    rfl
  unfold R
  rw [Finset.sum_eq_single (r y)]
  · simp [indicator_of_mem ((he _).2 rfl)]
  · intro z hz hzy
    exact indicator_of_notMem (fun hy => hzy ((he z).1 hy).symm) _
  · intro hy
    exact (hy (hS y)).elim

lemma finiteInt_extends_stoneCech (r : Site → ℤ) (hr : (Set.range r).Finite) :
    ∃ R : StoneCech Site → ℤ, Continuous R ∧ R ∘ stoneCechUnit = r := by
  let f : Site → Set.range r := fun x => ⟨r x,x,rfl⟩
  letI : Finite (Set.range r) := hr.to_subtype
  have hf : Continuous f := continuous_of_discreteTopology
  let v := stoneCechExtend hf
  refine ⟨Subtype.val ∘ v,continuous_subtype_val.comp (continuous_stoneCechExtend hf),?_⟩
  funext x
  change (v (stoneCechUnit x)).1 = r x
  rw [show v (stoneCechUnit x) = f x from stoneCechExtend_stoneCechUnit hf x]

noncomputable def stoneStep (j : Fin 3) : StoneCech Site → StoneCech Site :=
  stoneCechExtend (g := stoneCechUnit ∘ step j) continuous_of_discreteTopology

lemma continuous_stoneStep (j : Fin 3) : Continuous (stoneStep j) :=
  by unfold stoneStep; exact continuous_stoneCechExtend _

lemma stoneStep_unit (j : Fin 3) (x : Site) :
    stoneStep j (stoneCechUnit x) = stoneCechUnit (step j x) :=
  by unfold stoneStep; exact stoneCechExtend_stoneCechUnit _ _

/-- Specialization to the actual Stone–Čech transversal. Aside from the named
support/density correspondence (J.1), only its classical zero-dimensionality
and the already computed continuous height increments are external. -/
theorem stoneCech_H13_iff_sparse_cut [TotallyDisconnectedSpace (StoneCech Site)]
    (Y : Set (StoneCech Site)) (hClosed : IsClosed Y)
    (hY : ∀ j y, y ∈ Y → stoneStep j y ∈ Y)
    (hsup : ClopenSpanSupport stoneCechUnit Y)
    (h : Site → ℤ) (g : Fin 3 → StoneCech Site → ℤ)
    (hg : ∀ j, Continuous (g j))
    (hgrad : ∀ j x, g j (stoneCechUnit x) = h (step j x) - h x) :
    (∃ r : Y → ℤ, Continuous r ∧ ∀ (j : Fin 3) (y : Y),
      g j y = r ⟨stoneStep j y, hY j y y.property⟩ - r y) ↔
    (∃ S : Set Site, Sparse S ∧ ∃ C : ℤ, 0 ≤ C ∧ OscBound S h C) :=
  invariant_support_coboundary_iff_sparse_cut _ Y _ continuous_stoneStep hY stoneStep_unit hsup
    finiteInt_extends_stoneCech (fun r hr => continuousInt_extends_closed hClosed r hr)
    h g hg hgrad

end WannierSparseCut

#print axioms WannierSparseCut.sparse_cut_iff_directional_correction
#print axioms WannierSparseCut.invariant_support_coboundary_iff_sparse_cut
#print axioms WannierSparseCut.continuousInt_extends_closed
#print axioms WannierSparseCut.finiteInt_extends_stoneCech

#print axioms WannierSparseCut.stoneCech_H13_iff_sparse_cut
