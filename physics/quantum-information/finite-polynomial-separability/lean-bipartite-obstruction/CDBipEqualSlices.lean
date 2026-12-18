import CDBipRawEval
import CDBipEntryBasis
import CDBipPhysicalLinear
import Mathlib.Analysis.Convex.Caratheodory

open Set Complex
open scoped BigOperators
noncomputable section
namespace CDBipartite

abbrev PairIdx (r s : ℕ) := Fin (r+1)×Fin (s+1)
def pureProducts (r s : ℕ) : Set (Matrix (PairIdx r s) (PairIdx r s) ℂ) :=
  { M | ∃ a : Fin (r+1)→ℂ, ∃ b : Fin (s+1)→ℂ, normSum a=1 ∧ normSum b=1 ∧
        M=outer (fun p : PairIdx r s=>a p.1*b p.2) }

def sep (r s : ℕ) := convexHull ℝ (pureProducts r s)

def kCount {r s : ℕ} (h : r+s=4) (p : PairIdx r s) := count h p.1 p.2

theorem kCount_surjective {r s : ℕ} (h : r+s=4) :
    Function.Surjective (kCount h) := by
  intro k
  have hk := k.isLt
  let i : Fin (r+1) := ⟨min r k.val,by omega⟩
  let j : Fin (s+1) := ⟨k.val-min r k.val,by omega⟩
  refine ⟨(i,j),Fin.ext ?_⟩
  simp [kCount,count,i,j]

def weightIJ {r s : ℕ} (p : PairIdx r s) : ℂ := (weight r p.1:ℂ)*(weight s p.2:ℂ)
theorem weightIJ_ne {r s : ℕ} (p : PairIdx r s) : weightIJ p≠0 :=
  mul_ne_zero (by exact_mod_cast (weight_pos r p.1).ne') (by exact_mod_cast (weight_pos s p.2).ne')

theorem phys_eq_weighted {r s : ℕ} (h : r+s=4) (m : V25) (i j : PairIdx r s) :
    physMatrix h m i j = weightIJ i*weightIJ j*massMatrix m (kCount h i) (kCount h j) := by
  unfold physMatrix weightIJ kCount
  ring

theorem phys_injective {r s : ℕ} (h : r+s=4) : Function.Injective (physMatrix h) := by
  intro a b hab
  apply matrix_moment_injective
  ext k l
  obtain ⟨i,hi⟩ := kCount_surjective h k
  obtain ⟨j,hj⟩ := kCount_surjective h l
  have H := congrArg (fun A : Matrix (PairIdx r s) (PairIdx r s) ℂ=>A i j) hab
  change physMatrix h a i j=physMatrix h b i j at H
  rw [phys_eq_weighted,phys_eq_weighted,hi,hj] at H
  exact mul_left_cancel₀ (mul_ne_zero (weightIJ_ne i) (weightIJ_ne j)) H

theorem contrast_phys_zero {r s : ℕ} (h : r+s=4) (m : V25)
    (i j : PairIdx r s) (hi : kCount h i=kCount h j) :
    contrast (physMatrix h m) i j (weightIJ i)⁻¹ (weightIJ j)⁻¹=0 := by
  have hI := weightIJ_ne i
  have hJ := weightIJ_ne j
  have hsi : star (weightIJ i)⁻¹ = (weightIJ i)⁻¹ := by
    simp [weightIJ,star_mul,mul_comm]
  have hsj : star (weightIJ j)⁻¹ = (weightIJ j)⁻¹ := by
    simp [weightIJ,star_mul,mul_comm]
  simp only [contrast,hsi,hsj,phys_eq_weighted,hi]
  have hEq : (weightIJ i)⁻¹*(weightIJ i)⁻¹*(weightIJ i*weightIJ i*massMatrix m (kCount h j) (kCount h j)) -
        (weightIJ i)⁻¹*(weightIJ j)⁻¹*(weightIJ i*weightIJ j*massMatrix m (kCount h j) (kCount h j)) -
        (weightIJ j)⁻¹*(weightIJ i)⁻¹*(weightIJ j*weightIJ i*massMatrix m (kCount h j) (kCount h j)) +
        (weightIJ j)⁻¹*(weightIJ j)⁻¹*(weightIJ j*weightIJ j*massMatrix m (kCount h j) (kCount h j))=0 := by
    field_simp
    ring
  rw [hEq]
  rfl

theorem grouped_norm {r s : ℕ} (a : Fin (r+1)→ℂ) (b : Fin (s+1)→ℂ)
    (ha : normSum a=1) (hb : normSum b=1) :
    normSum (fun ij : PairIdx r s=>a ij.1*b ij.2)=1 := by
  rw [normSum,Fintype.sum_prod_type]
  simp_rw [map_mul,←Finset.mul_sum,show ∑ j, normSq (b j)=1 from hb,mul_one]
  exact ha

theorem sep_forward {r s : ℕ} (h : r+s=4) (m : V25) :
    m∈moments → physMatrix h m∈sep r s := by
  intro hm
  have hPull : Convex ℝ {m : V25 | (physLin h) m∈sep r s} :=
    (convex_convexHull ℝ _).linear_preimage (physLin h)
  apply (convexHull_min _ hPull) hm
  rintro _ ⟨p,hp,rfl⟩
  apply subset_convexHull ℝ _
  let a := symVec r (spinA p.2.2) (spinB p.1 p.2.1 p.2.2)
  let b := symVec s (spinA p.2.2) (spinB p.1 p.2.1 p.2.2)
  obtain ⟨ha,hb,_⟩ := bloch_spinor p.1 p.2.1 p.2.2 hp
  refine ⟨a,b,?_,?_,?_⟩
  · rw [normSum,show a=symVec r _ _ by rfl,symVec_norm,ha,hb,bloch_diag_add,one_pow]
  · rw [normSum,show b=symVec s _ _ by rfl,symVec_norm,ha,hb,bloch_diag_add,one_pow]
  · ext i j
    exact pure_eval r s h p.1 p.2.1 p.2.2 hp i j

theorem sep_backward {r s : ℕ} (h : r+s=4) (m : V25)
    (hRank : ∀ (a : Fin (r+1)→ℂ) (b : Fin (s+1)→ℂ) (k : Fin 5→ℂ),
      (∀ i j, a i*b j=Wvec h k (i,j)) →
      ∃ u v d : ℂ, ∀ i j, a i*b j=d*(symVec r u v i*symVec s u v j)) :
    physMatrix h m∈sep r s → m∈moments := by
  intro hm
  obtain ⟨I,hI,z,w,hz,_,hw,hws,he⟩ := eq_pos_convex_span_of_mem_convexHull hm
  letI : Fintype I := hI
  have hExists (i : I) := hz (Set.mem_range_self i)
  choose A B hA hB hAB using hExists
  let W (i : I) : PairIdx r s→ℂ := fun p=>A i p.1*B i p.2
  have hSupport (i : I) : ∃ k : Fin 5→ℂ, ∀ p, W i p=Wvec h k p := by
    classical
    let τ := Function.surjInv (kCount_surjective h)
    have hτ : Function.RightInverse τ (kCount h) := Function.rightInverse_surjInv (kCount_surjective h)
    let k := fun j=> (weightIJ (τ j))⁻¹ * W i (τ j)
    refine ⟨k,fun p=>?_⟩
    let q := τ (kCount h p)
    have hEq : kCount h p=kCount h q := (hτ _).symm
    have hEq0 := contrast_phys_zero h m p q hEq
    have hOuter (a b : PairIdx r s) : physMatrix h m a b=∑ i : I, (w i:ℂ)*outer (W i) a b := by
      rw [←he]
      simp_rw [hAB]
      simp [W,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul]
    unfold contrast at hEq0
    simp_rw [hOuter] at hEq0
    have hh := positive_terms_in_contrast_kernel Finset.univ w W p q (weightIJ p)⁻¹ (weightIJ q)⁻¹
      (fun i _=>hw i) hEq0 i (Finset.mem_univ i)
    change W i p=weightIJ p*((weightIJ q)⁻¹*W i q)
    rw [←hh]
    field_simp [weightIJ_ne p]
  have hPoint (i : I) : ∃ p∈omega, z i=physMatrix h (featXYZ p) := by
    obtain ⟨k,hk⟩ := hSupport i
    obtain ⟨a,b,d,hab⟩ := hRank (A i) (B i) k (fun i j=>hk (i,j))
    obtain ⟨p,hp,hM⟩ := group_norm_phase h (W i) (grouped_norm _ _ (hA i) (hB i)) a b d
      (fun ij=>hab ij.1 ij.2)
    refine ⟨p,hp,?_⟩
    ext a b
    rw [hAB i]
    exact (hM a b).symm
  choose p hp hp' using hPoint
  let M : V25 := ∑ i, w i • featXYZ (p i)
  have hmM : M∈moments := (convex_convexHull ℝ _).sum_mem (fun i _=>(hw i).le) hws
    (fun i _=>subset_convexHull ℝ _ ⟨p i,hp i,rfl⟩)
  have hMM : physMatrix h M=physMatrix h m := by
    change physLin h M=_
    simp only [M,map_sum,map_smul]
    change ∑ i, w i • physMatrix h (featXYZ (p i))=_
    simpa only [←hp'] using he
  exact phys_injective h hMM ▸ hmM

theorem sep_one_three_iff (m : V25) :
    physMatrix (by decide : 1+3=4) m∈sep 1 3 ↔ m∈moments :=
  ⟨sep_backward (by decide) m weighted_hankel_one_three,sep_forward (by decide) m⟩

theorem sep_two_two_iff (m : V25) :
    physMatrix (by decide : 2+2=4) m∈sep 2 2 ↔ m∈moments :=
  ⟨sep_backward (by decide) m weighted_hankel_two_two,sep_forward (by decide) m⟩

#print axioms sep_one_three_iff
#print axioms sep_two_two_iff
end CDBipartite
