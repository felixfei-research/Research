import CDBipDeleteInvariant2
import CDBipFullClassification

open Matrix Set Complex
open scoped BigOperators ComplexOrder
noncomputable section
namespace CDBipartite
open ChenDokovic
attribute [local instance] Classical.propDecidable
variable {P : Type*} [Fintype P] (Y : P→Type*) [∀ i,Fintype (Y i)] [∀ i,Nonempty (Y i)]

def twoIndex {r s : ℕ} (e : Fin 2 ≃ P)
    (e0 : Y (e 0) ≃ Fin (r+1)) (e1 : Y (e 1) ≃ Fin (s+1)) :
    MultiIndex Y ≃ PairIdx r s :=
  ((Equiv.piCongrLeft Y e).symm.trans (piFinTwoEquiv (fun i=>Y (e i)))).trans
    (Equiv.prodCongr e0 e1)

theorem twoIndex_apply {r s : ℕ} (e : Fin 2 ≃ P)
    (e0 : Y (e 0) ≃ Fin (r+1)) (e1 : Y (e 1) ≃ Fin (s+1)) (x : MultiIndex Y) :
    twoIndex Y e e0 e1 x = (e0 (x (e 0)), e1 (x (e 1))) := by
  simp [twoIndex,piFinTwoEquiv]

theorem two_prod (e : Fin 2 ≃ P) {R : Type*} [CommMonoid R] (f : P→R) :
    ∏ i,f i = f (e 0)*f (e 1) := by
  rw [←Equiv.prod_comp e f,Fin.prod_univ_two]

theorem two_tensorCoordinates {r s : ℕ} (e : Fin 2 ≃ P)
    (e0 : Y (e 0) ≃ Fin (r+1)) (e1 : Y (e 1) ≃ Fin (s+1))
    (u : (i : P)→Y i→ℂ) (x : PairIdx r s) :
    tensorCoordinates24 u ((twoIndex Y e e0 e1).symm x) =
      u (e 0) (e0.symm x.1) * u (e 1) (e1.symm x.2) := by
  let k := twoIndex Y e e0 e1
  let a := k.symm x
  have he : (e0 (a (e 0)),e1 (a (e 1)))=x :=
    (twoIndex_apply Y e e0 e1 a).symm.trans (k.apply_symm_apply x)
  have h0 := e0.symm_apply_eq.mpr (congrArg Prod.fst he).symm
  have h1 := e1.symm_apply_eq.mpr (congrArg Prod.snd he).symm
  unfold tensorCoordinates24
  change (∏ i,u i (a i)) = _
  rw [two_prod e,←h0,←h1]

def reindexMap {I J : Type*} (f : J→I) : Matrix I I ℂ →ₗ[ℝ] Matrix J J ℂ where
  toFun A := A.submatrix f f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem normSum_equiv {I J : Type*} (fi : Fintype I) (fj : Fintype J) (f : J≃I) (x : I→ℂ) :
    @normSum J fj (x ∘ f) = @normSum I fi x := by
  letI : Fintype I := fi
  letI : Fintype J := fj
  exact Equiv.sum_comp f (fun i=>normSq (x i))

def twoAssemble {r s : ℕ} (e : Fin 2 ≃ P)
    (e0 : Y (e 0) ≃ Fin (r+1)) (e1 : Y (e 1) ≃ Fin (s+1))
    (a : Fin (r+1)→ℂ) (b : Fin (s+1)→ℂ) : (i : P)→Y i→ℂ :=
  Equiv.piCongrLeft (fun i=>Y i→ℂ) e
    ((piFinTwoEquiv (fun i=>Y (e i)→ℂ)).symm (a ∘ e0,b ∘ e1))

theorem two_assemble_eval {r s : ℕ} (e : Fin 2 ≃ P)
    (e0 : Y (e 0) ≃ Fin (r+1)) (e1 : Y (e 1) ≃ Fin (s+1))
    (a : Fin (r+1)→ℂ) (b : Fin (s+1)→ℂ) :
    twoAssemble Y e e0 e1 a b (e 0) = a∘e0 ∧
    twoAssemble Y e e0 e1 a b (e 1) = b∘e1 := by
  constructor <;> simp [twoAssemble,piFinTwoEquiv]

theorem two_assemble_norm {r s : ℕ} (e : Fin 2 ≃ P)
    (e0 : Y (e 0) ≃ Fin (r+1)) (e1 : Y (e 1) ≃ Fin (s+1))
    (a : Fin (r+1)→ℂ) (b : Fin (s+1)→ℂ) (ha : normSum a=1) (hb : normSum b=1) :
    ∀ i, normSum (twoAssemble Y e e0 e1 a b i)=1 := by
  obtain ⟨h0,h1⟩ := two_assemble_eval Y e e0 e1 a b
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  apply Fin.forall_fin_two.mpr _ j
  exact ⟨(congrArg normSum h0).trans ((normSum_equiv _ _ e0 a).trans ha),
    (congrArg normSum h1).trans ((normSum_equiv _ _ e1 b).trans hb)⟩

theorem two_pure_forward {r s : ℕ} (e : Fin 2 ≃ P)
    (e0 : Y (e 0) ≃ Fin (r+1)) (e1 : Y (e 1) ≃ Fin (s+1))
    {A : MultiMat Y} (hA : A∈multiUnitProducts Y) :
    reindexMap (twoIndex Y e e0 e1).symm A∈pureProducts r s := by
  obtain ⟨u,hu,rfl⟩ := hA
  refine ⟨u (e 0)∘e0.symm,u (e 1)∘e1.symm, (normSum_equiv _ _ _ _).trans (hu (e 0)),
    (normSum_equiv _ _ _ _).trans (hu (e 1)),?_⟩
  ext x y
  change tensorCoordinates24 u ((twoIndex Y e e0 e1).symm x) *
    star (tensorCoordinates24 u ((twoIndex Y e e0 e1).symm y)) = _
  rw [two_tensorCoordinates Y e e0 e1,two_tensorCoordinates Y e e0 e1]
  rfl

theorem two_pure_backward {r s : ℕ} (e : Fin 2 ≃ P)
    (e0 : Y (e 0) ≃ Fin (r+1)) (e1 : Y (e 1) ≃ Fin (s+1))
    {B : Matrix (PairIdx r s) (PairIdx r s) ℂ} (hB : B∈pureProducts r s) :
    reindexMap (twoIndex Y e e0 e1) B∈multiUnitProducts Y := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hB
  let u := twoAssemble Y e e0 e1 a b
  have hue := two_assemble_eval Y e e0 e1 a b
  have eq (x : PairIdx r s) : tensorCoordinates24 u ((twoIndex Y e e0 e1).symm x) =
      a x.1*b x.2 := by
    rw [two_tensorCoordinates Y e e0 e1]
    simp only [u,hue.1,hue.2,Function.comp_apply,Equiv.apply_symm_apply]
  refine ⟨u,two_assemble_norm Y e e0 e1 a b ha hb,?_⟩
  ext x y
  change a (twoIndex Y e e0 e1 x).1 * b (twoIndex Y e e0 e1 x).2 *
    star (a (twoIndex Y e e0 e1 y).1 * b (twoIndex Y e e0 e1 y).2) =
      tensorCoordinates24 u x * star (tensorCoordinates24 u y)
  have ex := eq (twoIndex Y e e0 e1 x)
  have ey := eq (twoIndex Y e e0 e1 y)
  rw [Equiv.symm_apply_apply] at ex ey
  rw [ex,ey]

theorem two_sep_iff {r s : ℕ} (e : Fin 2 ≃ P)
    (e0 : Y (e 0) ≃ Fin (r+1)) (e1 : Y (e 1) ≃ Fin (s+1))
    (A : MultiMat Y) : A∈multiSep Y ↔ reindexMap (twoIndex Y e e0 e1).symm A∈sep r s := by
  constructor
  · apply convexHull_min _ ((convex_convexHull ℝ _).linear_preimage
      (reindexMap (twoIndex Y e e0 e1).symm))
    intro D hD
    exact subset_convexHull ℝ _ (two_pure_forward Y e e0 e1 hD)
  · intro h
    have hc : Convex ℝ {B | reindexMap (twoIndex Y e e0 e1) B∈multiSep Y} :=
      (convex_convexHull ℝ _).linear_preimage (reindexMap (twoIndex Y e e0 e1))
    have hs : pureProducts r s ⊆ {B | reindexMap (twoIndex Y e e0 e1) B∈multiSep Y} :=
      fun _ hD=>subset_convexHull ℝ _ (two_pure_backward Y e e0 e1 hD)
    have hb := convexHull_min hs hc h
    have he : reindexMap (twoIndex Y e e0 e1) (reindexMap (twoIndex Y e e0 e1).symm A)=A := by
      ext x y
      change A ((twoIndex Y e e0 e1).symm (twoIndex Y e e0 e1 x))
        ((twoIndex Y e e0 e1).symm (twoIndex Y e e0 e1 y)) = _
      simp
    change reindexMap (twoIndex Y e e0 e1) (reindexMap (twoIndex Y e e0 e1).symm A)∈multiSep Y at hb
    simpa only [he] using hb

#print axioms two_tensorCoordinates
#print axioms two_sep_iff
end CDBipartite
