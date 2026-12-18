import CDBipFoldingMatrix
import CDBipQubitInverse

open Complex
open scoped BigOperators
noncomputable section
namespace CDBipartite

def rawSpinor (u v : ℂ) (a : Bool) := if a then v else u

theorem same_qubit_outer (u v : ℂ) (h : normSq u+normSq v=1) (a b : Bool) :
    let p := fromSpin u v
    spinor p.1 p.2.1 p.2.2 a * star (spinor p.1 p.2.1 p.2.2 b) =
      rawSpinor u v a * star (rawSpinor u v b) := by
  let p := fromSpin u v
  obtain ⟨hp,hA,hB,hC⟩ := fromSpin_actual u v h
  obtain ⟨hL,hR,hD⟩ := bloch_spinor p.1 p.2.1 p.2.2 hp
  have ha : spinA p.2.2*star (spinA p.2.2)=u*star u := by
    change spinA p.2.2 * (starRingEnd ℂ) (spinA p.2.2)=u*(starRingEnd ℂ) u
    rw [Complex.mul_conj,Complex.mul_conj,hL,hA]
  have hb : spinB p.1 p.2.1 p.2.2*star (spinB p.1 p.2.1 p.2.2)=v*star v := by
    change spinB p.1 p.2.1 p.2.2 * (starRingEnd ℂ) (spinB p.1 p.2.1 p.2.2)=v*(starRingEnd ℂ) v
    rw [Complex.mul_conj,Complex.mul_conj,hR,hB]
  have hc : spinB p.1 p.2.1 p.2.2*star (spinA p.2.2)=v*star u := hD.trans hC
  have hd : spinA p.2.2*star (spinB p.1 p.2.1 p.2.2)=u*star v := by
    simpa [star_mul,mul_comm] using congrArg (star : ℂ→ℂ) hc
  change spinor p.1 p.2.1 p.2.2 a * star (spinor p.1 p.2.1 p.2.2 b) = _
  cases a <;> cases b
  · exact ha
  · exact hd
  · exact hc
  · exact hb

theorem pure_raw_entry (u v : ℂ) (huv : normSq u+normSq v=1) (k l : Fin 5) :
    pairC (entryCoeff k l) (featXYZ (fromSpin u v)) =
      binomialPower u v k.val * star (binomialPower u v l.val) := by
  let p := fromSpin u v
  have hp := (fromSpin_actual u v huv).1
  change pairC (entryCoeff k l) (feat p.1 p.2.1 p.2.2) = _
  rw [entryCoeff,formPairC _ _ _ _ p.1 p.2.1 p.2.2 hp]
  simp_rw [qubitAffine_eval _ _ p.1 p.2.1 p.2.2 hp]
  simp_rw [show ∀ a b, spinor p.1 p.2.1 p.2.2 a * star (spinor p.1 p.2.1 p.2.2 b) = rawSpinor u v a * star (rawSpinor u v b) from same_qubit_outer u v huv]
  have hk := select_four k u v
  have hl := congrArg (star : ℂ→ℂ) (select_four l u v)
  simp only [star_mul] at hl
  simp only [rawSpinor]
  rw [←hk,←hl]
  ring

theorem pure_raw_eval (r s : ℕ) (h : r+s=4) (u v : ℂ) (huv : normSq u+normSq v=1) :
    ∀ i j, physMatrix h (featXYZ (fromSpin u v)) i j =
      outer (fun i : Fin (r+1)×Fin (s+1) => symVec r u v i.1 * symVec s u v i.2) i j := by
  intro i j
  rcases i with ⟨i,i'⟩
  rcases j with ⟨j,j'⟩
  unfold physMatrix massMatrix
  rw [pure_raw_entry u v huv]
  change _ = (symVec r u v i * symVec s u v i') * star (symVec r u v j * symVec s u v j')
  rw [words_split _ _ h,words_split _ _ h]
  simp only [Wvec,star_mul,Complex.star_def,Complex.conj_ofReal]
  ring

def normSum {I : Type*} [Fintype I] (w : I→ℂ) := ∑ i, normSq (w i)
def groupProd {r s : ℕ} (u v : ℂ) : Fin (r+1)×Fin (s+1)→ℂ :=
  fun ij=>symVec r u v ij.1 * symVec s u v ij.2

theorem normSum_prod (r s : ℕ) (u v : ℂ) :
    normSum (groupProd (r:=r) (s:=s) u v)=(normSq u+normSq v)^(r+s) := by
  rw [normSum,Fintype.sum_prod_type,pow_add]
  simp_rw [groupProd,map_mul,←Finset.mul_sum,symVec_norm]
  rw [←Finset.sum_mul,symVec_norm]

theorem symVec_scale (n : ℕ) (c u v : ℂ) (i : Fin (n+1)) :
    symVec n (c*u) (c*v) i=c^n*symVec n u v i := by
  have hi : i.val≤n := by have := i.isLt; omega
  have hn : c^n=c^(n-i.val)*c^i.val := by rw [←pow_add,Nat.sub_add_cancel hi]
  rw [hn]
  simp only [symVec,mul_pow]
  ring

theorem group_norm_phase {r s : ℕ} (h : r+s=4) (w : Fin (r+1)×Fin (s+1)→ℂ)
    (hn : normSum w=1) (u v d : ℂ) (hw : ∀ i, w i=d*groupProd u v i) :
    ∃ p∈omega, ∀ i j, physMatrix h (featXYZ p) i j=outer w i j := by
  let n := normSq u+normSq v
  have hn0 : 0<n := by
    have hnN : 0≤n := add_nonneg (normSq_nonneg _) (normSq_nonneg _)
    by_contra! H
    have hz : n=0 := le_antisymm H hnN
    have hh : normSum w= normSq d*n^4 := by
      simp_rw [normSum,hw,map_mul,←Finset.mul_sum]
      have hN := normSum_prod r s u v
      rw [normSum,h] at hN
      rw [hN]
    simp [hn,hz] at hh
  let D : ℝ := Real.sqrt n
  let a : ℂ := u/(D:ℂ)
  let b : ℂ := v/(D:ℂ)
  have hD : 0<D := Real.sqrt_pos.mpr hn0
  have hDz : (D:ℂ)≠0 := by exact_mod_cast hD.ne'
  have huv : normSq a+normSq b=1 := by
    have hDA : normSq (D:ℂ)=n := by rw [normSq_ofReal,←pow_two]; exact Real.sq_sqrt hn0.le
    rw [show a=u/(D:ℂ) by rfl,show b=v/(D:ℂ) by rfl,normSq_div,normSq_div,hDA,←add_div]
    exact div_self hn0.ne'
  let c := d*(D:ℂ)^4
  have hrep (i : Fin (r+1)×Fin (s+1)) : w i=c*groupProd a b i := by
    have ha : u=(D:ℂ)*a := by dsimp [a]; field_simp
    have hb : v=(D:ℂ)*b := by dsimp [b]; field_simp
    rw [hw,ha,hb]
    simp only [groupProd,symVec_scale]
    have hPow : (D:ℂ)^r*(D:ℂ)^s=(D:ℂ)^4 := by rw [←pow_add,h]
    unfold c
    rw [←hPow]
    ring
  have hc : normSq c=1 := by
    have k : normSum w=normSq c*normSum (groupProd (r:=r) (s:=s) a b) := by
      simp_rw [normSum,hrep,map_mul,←Finset.mul_sum]
    rwa [hn,normSum_prod,huv,one_pow,mul_one,eq_comm] at k
  refine ⟨fromSpin a b,(fromSpin_actual a b huv).1,?_⟩
  intro i j
  rw [pure_raw_eval r s h a b huv i j]
  unfold outer
  rw [hrep i,hrep j]
  simp only [star_mul]
  have hc' : c * star c = 1 := (Complex.mul_conj c).trans (by rw [hc,Complex.ofReal_one])
  calc
    _ = groupProd a b i * star (groupProd a b j) := by simp [groupProd,star_mul]
    _ = c*groupProd a b i*(star (groupProd a b j)*star c) := by
      rw [←one_mul (groupProd a b i * star (groupProd a b j)),←hc']
      ring

#print axioms group_norm_phase
end CDBipartite
