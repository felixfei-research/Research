import CDBipFoldingMatrix
import CDBipQubitInverse
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dimension.Finite

open scoped BigOperators
noncomputable section
namespace CDBipartite
open Complex MvPolynomial

abbrev Poly2 := MvPolynomial (Fin 2) ℂ

def kExp (p : Fin 5×Fin 5) : Fin 2→₀ℕ :=
  Finsupp.single 0 p.1.val+Finsupp.single 1 p.2.val

theorem kExp_inj : Function.Injective kExp := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  have h0 := congrArg (fun q : Fin 2→₀ℕ => q 0) h
  have h1 := congrArg (fun q : Fin 2→₀ℕ => q 1) h
  simp [kExp,Finsupp.single_apply] at h0 h1
  exact Prod.ext (Fin.ext h0) (Fin.ext h1)

def xySubs : Fin 2→Poly2 :=
  ![X 0+C I*X 1,X 0-C I*X 1]
def invSubs : Fin 2→Poly2 :=
  ![C (1/2:ℂ)*(X 0+X 1),C (1/(2*I):ℂ)*(X 0-X 1)]

def psi : Poly2→+*Poly2 := eval₂Hom C xySubs
def ipsi : Poly2→+*Poly2 := eval₂Hom C invSubs

theorem ipsi_psi : ipsi.comp psi = RingHom.id Poly2 := by
  have hI : (C I : Poly2) * C (I * (2:ℂ)⁻¹) = -C ((2:ℂ)⁻¹) := by
    rw [←map_mul,←map_neg]
    congr 1
    rw [←mul_assoc,Complex.I_mul_I]
    ring
  have hII : (C I : Poly2)^2 = -1 := by rw [←map_pow,Complex.I_sq,map_neg,map_one]
  have hN : C ((2:ℂ)⁻¹) + C ((2:ℂ)⁻¹) = (1:Poly2) := by
    rw [←map_add,←map_one C]
    congr 1
    norm_num
  apply MvPolynomial.ringHom_ext
  · intro r; simp [ipsi,psi]
  · intro i
    fin_cases i
    · simp [ipsi,psi,xySubs,invSubs]
      linear_combination X 0*hN+(X 1-X 0)*C ((2:ℂ)⁻¹)*hII
    · simp [ipsi,psi,xySubs,invSubs]
      linear_combination X 1*hN+(X 0-X 1)*C ((2:ℂ)⁻¹)*hII

theorem complex_bivariate_independence (c : (Fin 5×Fin 5)→ℂ)
    (h : ∀ z : ℂ, ∑ p : Fin 5×Fin 5, c p*z^p.1.val*(star z)^p.2.val=0) :
    c=0 := by
  let p : Poly2 := ∑ ij : Fin 5×Fin 5, monomial (kExp ij) (c ij)
  have hp : psi p=0 := by
    apply funext_set (fun _ : Fin 2 => Set.range ((↑) : ℝ→ℂ))
      (fun _ => Set.infinite_range_of_injective (by exact_mod_cast Complex.ofReal_injective))
    intro a ha
    have ha' (i : Fin 2) : a i ∈ Set.range ((↑) : ℝ→ℂ) := ha i (by simp)
    obtain ⟨x,hx⟩ := ha' 0
    obtain ⟨y,hy⟩ := ha' 1
    have hconj : star ((x:ℂ)+I*(y:ℂ)) = (x:ℂ)-I*(y:ℂ) := by simp [Complex.star_def]; ring
    have mapA : (eval a).comp (C : ℂ→+*Poly2) = RingHom.id ℂ := by ext z; simp
    have hSub : (fun i => eval a (xySubs i)) = ![(x:ℂ)+I*(y:ℂ),(x:ℂ)-I*(y:ℂ)] := by
      funext i
      fin_cases i <;> simp [xySubs,←hx,←hy]
    have hg : eval a (psi p)=eval₂ (RingHom.id ℂ) (fun i=>eval a (xySubs i)) p := by
      change eval a (eval₂ C xySubs p)=_
      rw [eval₂_comp_left,mapA]
      rfl
    rw [hg,hSub,map_zero]
    change (eval₂Hom (RingHom.id ℂ) ![(x:ℂ)+I*(y:ℂ),(x:ℂ)-I*(y:ℂ)]) p=0
    unfold p
    rw [map_sum]
    rw [←h ((x:ℂ)+I*(y:ℂ))]
    apply Finset.sum_congr rfl
    intro ij _
    change eval₂ (RingHom.id ℂ) ![(x:ℂ)+I*(y:ℂ),(x:ℂ)-I*(y:ℂ)]
      (monomial (kExp ij) (c ij))=_
    simp [eval₂_monomial,kExp,Finsupp.prod_add_index,Finsupp.prod_single_index,hconj,pow_add]
    ring
  have hp0 : p=0 := by
    have e := DFunLike.congr_fun ipsi_psi p
    simpa [hp] using e.symm
  funext i
  have hz := congrArg (coeff (kExp i)) hp0
  simpa [p,coeff_sum,coeff_monomial,kExp_inj.eq_iff] using hz

#print axioms complex_bivariate_independence
end CDBipartite
