import CDBipHeadline

open Set Complex Matrix
open scoped BigOperators ComplexOrder
noncomputable section
namespace CDBipartite

def embedPair {r s R S : ℕ} (e : Fin (r+1) ↪ Fin (R+1)) (f : Fin (s+1) ↪ Fin (S+1)) :
    PairIdx r s ↪ PairIdx R S :=
  ⟨fun x=>(e x.1,f x.2),fun x y h=>Prod.ext (e.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h))⟩

theorem mem_embedPair {r s R S : ℕ} (e : Fin (r+1) ↪ Fin (R+1)) (f : Fin (s+1) ↪ Fin (S+1))
    (p : PairIdx R S) :
    p∈Set.range (embedPair e f) ↔ p.1∈Set.range e ∧ p.2∈Set.range f := by
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨⟨q.1,rfl⟩,⟨q.2,rfl⟩⟩
  · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    exact ⟨(i,j),Prod.ext hi hj⟩

def zeroLift {A B : Type*} (e : A↪B) (u : A→ℂ) : B→ℂ :=
  Function.extend e u 0

@[simp] theorem zeroLift_in {A B : Type*} (e : A↪B) (u : A→ℂ) (i : A) :
    zeroLift e u (e i)=u i :=
  e.injective.extend_apply u _ i

theorem zeroLift_out {A B : Type*} (e : A↪B) (u : A→ℂ) (i : B) (hi : i∉Set.range e) :
    zeroLift e u i=0 := Function.extend_apply' _ _ _ hi

theorem normSum_zeroLift {A B : Type*} [Fintype A] [Fintype B] (e : A↪B) (u : A→ℂ) :
    normSum (zeroLift e u)=normSum u := by
  classical
  unfold normSum
  exact (Fintype.sum_of_injective e e.injective (fun i=>normSq (u i))
    (fun i=>normSq (zeroLift e u i)) (fun i hi=>by dsimp; rw [zeroLift_out _ _ _ hi,map_zero])
    (fun i=>by simp)).symm

theorem normSum_compress {A B : Type*} [Fintype A] [Fintype B] (e : A↪B) (u : B→ℂ)
    (hu : ∀ i∉Set.range e, u i=0) :
    normSum (u ∘ e)=normSum u := by
  classical
  unfold normSum
  exact Fintype.sum_of_injective e e.injective (fun i=>normSq (u (e i))) (fun i=>normSq (u i))
    (fun i hi=>by dsimp; rw [hu i hi,map_zero]) (fun i=>rfl)

def embeddingMatrix {A B : Type*} [DecidableEq B] (e : A↪B) : Matrix B A ℂ :=
  fun i j=>if i=e j then 1 else 0

def pad {A B : Type*} [Fintype A] [DecidableEq B] (e : A↪B) (M : Matrix A A ℂ) :
    Matrix B B ℂ := embeddingMatrix e * M * (embeddingMatrix e).conjTranspose

theorem pad_in {A B : Type*} [Fintype A] [DecidableEq B] (e : A↪B)
    (M : Matrix A A ℂ) (i j : A) : pad e M (e i) (e j)=M i j := by
  classical
  simp only [pad,Matrix.mul_apply,Matrix.conjTranspose_apply,embeddingMatrix,e.injective.eq_iff]
  simp [ite_mul,mul_ite,Finset.sum_ite_eq',Finset.sum_ite_eq]

theorem pad_out_left {A B : Type*} [Fintype A] [DecidableEq B] (e : A↪B)
    (M : Matrix A A ℂ) (i j : B) (hi : i∉Set.range e) : pad e M i j=0 := by
  have hh (k : A) : i≠e k := fun h=>hi ⟨k,h.symm⟩
  simp [pad,Matrix.mul_apply,embeddingMatrix,hh]

theorem pad_out_right {A B : Type*} [Fintype A] [DecidableEq B] (e : A↪B)
    (M : Matrix A A ℂ) (i j : B) (hj : j∉Set.range e) : pad e M i j=0 := by
  have hh (k : A) : j≠e k := fun h=>hj ⟨k,h.symm⟩
  simp [pad,Matrix.mul_apply,Matrix.conjTranspose_apply,embeddingMatrix,hh]

theorem pad_trace {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B] (e : A↪B) (M : Matrix A A ℂ) :
    (pad e M).trace=M.trace := by
  classical
  exact (Fintype.sum_of_injective e e.injective (fun i=>M i i) (fun i=>pad e M i i)
    (fun i hi=>pad_out_left e M _ _ hi) (fun i=>(pad_in e M i i).symm)).symm

theorem pad_density {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B] (e : A↪B)
    (M : Matrix A A ℂ) (h : density M) : density (pad e M) := by
  classical
  exact ⟨h.1.mul_mul_conjTranspose_same (embeddingMatrix e),by rw [pad_trace,h.2]⟩

def padLinear {A B : Type*} [Fintype A] [DecidableEq B] (e : A↪B) :
    Matrix A A ℂ →ₗ[ℝ] Matrix B B ℂ where
  toFun := pad e
  map_add' := by intro M N; simp [pad,Matrix.mul_add,Matrix.add_mul]
  map_smul' := by intro r M; simp [pad,Matrix.mul_smul,Matrix.smul_mul]

theorem pad_product_outer {r s R S : ℕ} (e : Fin (r+1)↪Fin (R+1)) (f : Fin (s+1)↪Fin (S+1))
    (a : Fin (r+1)→ℂ) (b : Fin (s+1)→ℂ) :
    pad (embedPair e f) (outer (fun i : PairIdx r s=>a i.1*b i.2)) =
       outer (fun i : PairIdx R S=>zeroLift e a i.1 * zeroLift f b i.2) := by
  ext i j
  by_cases hi : i∈Set.range (embedPair e f)
  · by_cases hj : j∈Set.range (embedPair e f)
    · obtain ⟨i,rfl⟩ := hi
      obtain ⟨j,rfl⟩ := hj
      rw [pad_in]
      simp [outer,embedPair]
    · rw [pad_out_right _ _ _ _ hj]
      have H : j.1∉Set.range e ∨ j.2∉Set.range f := by
        exact not_and_or.mp (mt (mem_embedPair e f j).mpr hj)
      rcases H with H|H <;> simp [outer,zeroLift_out _ _ _ H]
  · rw [pad_out_left _ _ _ _ hi]
    have H : i.1∉Set.range e ∨ i.2∉Set.range f := by
      exact not_and_or.mp (mt (mem_embedPair e f i).mpr hi)
    rcases H with H|H <;> simp [outer,zeroLift_out _ _ _ H]

theorem pad_sep {r s R S : ℕ} (e : Fin (r+1)↪Fin (R+1)) (f : Fin (s+1)↪Fin (S+1))
    {M : Matrix (PairIdx r s) (PairIdx r s) ℂ} (hm : M∈sep r s) :
    pad (embedPair e f) M∈sep R S := by
  let E := embedPair e f
  have hC : Convex ℝ {M : Matrix (PairIdx r s) (PairIdx r s) ℂ | padLinear E M∈sep R S} :=
    (convex_convexHull ℝ _).linear_preimage (padLinear E)
  exact (convexHull_min (by
    rintro M ⟨a,b,ha,hb,rfl⟩
    change pad E _∈sep R S
    apply subset_convexHull ℝ _
    exact ⟨zeroLift e a,zeroLift f b,by rwa [normSum_zeroLift],by rwa [normSum_zeroLift],pad_product_outer e f a b⟩) hC) hm

theorem available_coordinate {A : Type*} [Fintype A] (a : A→ℂ) (h : normSum a=1) :
    ∃ i, a i≠0 := by
  by_contra! H
  simp [normSum,H] at h

theorem pad_sep_reflect {r s R S : ℕ} (e : Fin (r+1)↪Fin (R+1)) (f : Fin (s+1)↪Fin (S+1))
    {M : Matrix (PairIdx r s) (PairIdx r s) ℂ} (hm : pad (embedPair e f) M∈sep R S) :
    M∈sep r s := by
  classical
  let E := embedPair e f
  obtain ⟨I,hI,z,w,hz,_,hw,hws,he⟩ := eq_pos_convex_span_of_mem_convexHull hm
  letI : Fintype I := hI
  have hExists (i : I) := hz (Set.mem_range_self i)
  choose a b ha hb hab using hExists
  let W := fun j (p : PairIdx R S)=>a j p.1*b j p.2
  have hOuter (p q : PairIdx R S) :
      pad E M p q=∑ j : I, (w j:ℂ)*outer (W j) p q := by
    change pad (embedPair e f) M p q=_
    rw [←he]
    simp_rw [hab]
    simp [W,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul]
  have hW (p : PairIdx R S) (hp : p∉Set.range E) (j : I) : W j p=0 := by
    have h0 : contrast (pad E M) p p 1 0=0 := by simp [contrast,pad_out_left E M p p hp]
    unfold contrast at h0
    simp_rw [hOuter] at h0
    have h := positive_terms_in_contrast_kernel Finset.univ w W p p 1 0
      (fun j _=>hw j) h0 j (Finset.mem_univ _)
    simpa using h
  have hA (j : I) (i : Fin (R+1)) (hi : i∉Set.range e) : a j i=0 := by
    obtain ⟨k,hk⟩ := available_coordinate (b j) (hb j)
    have hOut : (i,k)∉Set.range E := fun h=>hi ((mem_embedPair e f _).mp h).1
    exact (mul_eq_zero.mp (hW (i,k) hOut j)).resolve_right hk
  have hB (j : I) (i : Fin (S+1)) (hi : i∉Set.range f) : b j i=0 := by
    obtain ⟨k,hk⟩ := available_coordinate (a j) (ha j)
    have hOut : (k,i)∉Set.range E := fun h=>hi ((mem_embedPair e f _).mp h).2
    exact (mul_eq_zero.mp (hW (k,i) hOut j)).resolve_left hk
  let z' : I → Matrix (PairIdx r s) (PairIdx r s) ℂ :=
    fun j=>outer (fun p : PairIdx r s=>a j (e p.1)*b j (f p.2))
  have hZ (j : I) : z' j∈pureProducts r s := by
    exact ⟨a j ∘ e,b j ∘ f,by rw [normSum_compress _ _ (hA j),ha j],
      by rw [normSum_compress _ _ (hB j),hb j],rfl⟩
  have hSum : ∑ j, w j • z' j = M := by
    ext i j
    rw [←pad_in E M i j,hOuter]
    simp [Matrix.sum_apply,Matrix.smul_apply,z',W,E,embedPair,outer,Complex.real_smul]
  rw [←hSum]
  exact (convex_convexHull ℝ _).sum_mem (fun j _=>(hw j).le) hws
    (fun j _=>subset_convexHull ℝ _ (hZ j))

theorem pad_sep_iff {r s R S : ℕ} (e : Fin (r+1)↪Fin (R+1)) (f : Fin (s+1)↪Fin (S+1))
    (M : Matrix (PairIdx r s) (PairIdx r s) ℂ) :
    pad (embedPair e f) M∈sep R S ↔ M∈sep r s :=
  ⟨pad_sep_reflect e f,pad_sep e f⟩

#print axioms pad_density
#print axioms pad_sep_iff
end CDBipartite
