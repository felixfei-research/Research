import GinibreBulkOfficialDensity
import Mathlib.GroupTheory.Perm.Fin

open MeasureTheory Filter Set Finset Equiv Matrix
open scoped ENNReal Topology Real
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1800000

def bulkCons {X : Type*} {m : ℕ} (t : X) (x : Fin m → X) : Fin (m+1) → X :=
  Fin.cons (α := fun _ => X) t x

@[simp] lemma bulkCons_zero {X : Type*} {m : ℕ} (t : X) (x : Fin m → X) :
    bulkCons t x 0 = t := rfl

@[simp] lemma bulkCons_succ {X : Type*} {m : ℕ} (t : X) (x : Fin m → X) (i : Fin m) :
    bulkCons t x i.succ = x i := by simp [bulkCons]

def bulkCorrDet {X : Type*} (K : X → X → ℂ) (m : ℕ) (x : Fin m → X) : ℂ :=
  (Matrix.of (fun i j => K (x i) (x j))).det

lemma bulkDyson_signed_cycle {X : Type*} [MeasurableSpace X] (μ : Measure X) (K : X → X → ℂ)
    (N : ℂ) (hdiagI : Integrable (fun t => K t t) μ)
    (htrace : (∫ t, K t t ∂μ) = N)
    (hpairI : ∀ x y, Integrable (fun t => K x t * K t y) μ)
    (hprojection : ∀ x y, (∫ t, K x t * K t y ∂μ) = K x y)
    (m : ℕ) (x : Fin m → X) (p : Fin (m+1)) (e : Equiv.Perm (Fin m)) :
    let σ := Equiv.Perm.decomposeFin.symm (p,e)
    let sgn := fun {k : ℕ} (σ : Equiv.Perm (Fin k)) => (↑↑(Equiv.Perm.sign σ):ℂ)
    Integrable (fun t => sgn σ * ∏ i, K (bulkCons t x (σ i)) (bulkCons t x i)) μ ∧
      (∫ t, sgn σ * ∏ i, K (bulkCons t x (σ i)) (bulkCons t x i) ∂μ) =
        (if p=0 then N else -1) * (sgn e * ∏ i, K (x (e i)) (x i)) := by
  dsimp only
  refine Fin.cases ?_ (fun r => ?_) p
  · have hP (t : X) : (∏ i, K (bulkCons t x (Equiv.Perm.decomposeFin.symm (0,e) i))
        (bulkCons t x i)) = K t t * ∏ i, K (x (e i)) (x i) := by
      rw [Fin.prod_univ_succ]
      simp
    have hsign : (↑↑(Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (0,e))):ℂ) =
        (↑↑(Equiv.Perm.sign e):ℂ) := by rw [Equiv.Perm.decomposeFin.symm_sign]; simp
    simp only [hP,hsign,if_pos rfl]
    have heq (t : X) : (↑↑(Equiv.Perm.sign e):ℂ)*(K t t * ∏ i,K (x (e i)) (x i)) =
        ((↑↑(Equiv.Perm.sign e):ℂ)*∏ i,K (x (e i)) (x i))*K t t := by ring
    simp_rw [heq]
    exact ⟨hdiagI.const_mul _,by rw [integral_const_mul,htrace]; simp; ring⟩
  · let q := e.symm r
    let base := fun i : Fin m => K (x (e i)) (x i)
    let rest := ∏ i ∈ Finset.univ.erase q, base i
    have heq : e q = r := e.apply_symm_apply r
    have hswap : Equiv.swap (0 : Fin (m+1)) r.succ (e q).succ = 0 := by simp [heq]
    have hn (i : Fin m) (hi : i ≠ q) : (e i).succ ≠ r.succ :=
      fun h => hi (e.injective ((Fin.succ_injective m h).trans heq.symm))
    have hProd (t : X) :
        (∏ i, K (bulkCons t x (Equiv.Perm.decomposeFin.symm (r.succ,e) i)) (bulkCons t x i)) =
            (K (x r) t * K t (x q))*rest := by
      rw [Fin.prod_univ_succ,Equiv.Perm.decomposeFin_symm_apply_zero,bulkCons_succ,bulkCons_zero]
      let Z := fun i : Fin m => K (bulkCons t x (Equiv.Perm.decomposeFin.symm (r.succ,e) i.succ))
        (bulkCons t x i.succ)
      change _*(∏ i, Z i) = _
      rw [← Finset.mul_prod_erase Finset.univ Z (Finset.mem_univ q)]
      have hz : Z q = K t (x q) := by
        unfold Z
        rw [Equiv.Perm.decomposeFin_symm_apply_succ,hswap,bulkCons_zero,bulkCons_succ]
      have hrest : (∏ i ∈ Finset.univ.erase q,Z i) = rest := by
        apply Finset.prod_congr rfl
        intro i hi
        have hi' := (Finset.mem_erase.mp hi).1
        unfold Z base
        rw [Equiv.Perm.decomposeFin_symm_apply_succ,
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (hn i hi'),bulkCons_succ,bulkCons_succ]
      rw [hz,hrest]
      ring
    have hfull : K (x r) (x q)*rest = ∏ i,base i := by
      rw [← Finset.mul_prod_erase Finset.univ base (Finset.mem_univ q)]
      rw [show base q = K (x r) (x q) by unfold base; rw [heq]]
    simp_rw [hProd,Equiv.Perm.decomposeFin.symm_sign,if_neg (Fin.succ_ne_zero r),neg_one_mul]
    have hs (t : X) :
        (↑↑(-Equiv.Perm.sign e):ℂ)*((K (x r) t*K t (x q))*rest) =
          (-((↑↑(Equiv.Perm.sign e):ℂ)*rest))*(K (x r) t*K t (x q)) := by
      simp [Units.val_neg]
      ring
    simp_rw [hs]
    refine ⟨(hpairI _ _).const_mul _,?_⟩
    rw [integral_const_mul,hprojection]
    change -((↑↑(Equiv.Perm.sign e):ℂ)*rest)*K (x r) (x q) =
      -((↑↑(Equiv.Perm.sign e):ℂ)*∏ i,base i)
    rw [← hfull]
    ring

theorem bulkDyson_integral_contraction {X : Type*} [MeasurableSpace X] (μ : Measure X) (K : X → X → ℂ)
    (N : ℂ) (hdiagI : Integrable (fun t => K t t) μ)
    (htrace : (∫ t, K t t ∂μ) = N)
    (hpairI : ∀ x y, Integrable (fun t => K x t * K t y) μ)
    (hprojection : ∀ x y, (∫ t, K x t * K t y ∂μ) = K x y)
    (m : ℕ) (x : Fin m → X) :
    (∫ t, bulkCorrDet K (m+1) (bulkCons t x) ∂μ) = (N-m)*bulkCorrDet K m x := by
  unfold bulkCorrDet
  simp only [Matrix.det_apply',Matrix.of_apply]
  let F := fun (p : Fin (m+1)) (e : Equiv.Perm (Fin m)) (t : X) =>
    let σ := Equiv.Perm.decomposeFin.symm (p,e)
    (↑↑(Equiv.Perm.sign σ):ℂ)*∏ i,K (bulkCons t x (σ i)) (bulkCons t x i)
  have hr (t : X) :
      (∑ σ : Equiv.Perm (Fin (m+1)), (↑↑(Equiv.Perm.sign σ):ℂ) *
        ∏ i,K (bulkCons t x (σ i)) (bulkCons t x i)) = ∑ p,∑ e,F p e t := by
    rw [← Fintype.sum_prod_type (f := fun pe : Fin (m+1) × Equiv.Perm (Fin m) => F pe.1 pe.2 t)]
    exact Fintype.sum_equiv Equiv.Perm.decomposeFin _ _ (fun σ => by simp only [F,Prod.eta,Equiv.symm_apply_apply])
  simp_rw [hr]
  have hi (p : Fin (m+1)) (e : Equiv.Perm (Fin m)) : Integrable (F p e) μ :=
    (bulkDyson_signed_cycle μ K N hdiagI htrace hpairI hprojection m x p e).1
  rw [integral_finset_sum _ (fun p _ => integrable_finset_sum _ (fun e _ => hi p e))]
  have hinner (p : Fin (m+1)) : (∫ t, ∑ e,F p e t ∂μ) = ∑ e, ∫ t, F p e t ∂μ :=
    integral_finset_sum _ (fun e _ => hi p e)
  simp_rw [hinner]
  have hres (p : Fin (m+1)) (e : Equiv.Perm (Fin m)) : (∫ t, F p e t ∂μ) =
      (if p=0 then N else -1)*((↑↑(Equiv.Perm.sign e):ℂ)*∏ i,K (x (e i)) (x i)) :=
    (bulkDyson_signed_cycle μ K N hdiagI htrace hpairI hprojection m x p e).2
  simp_rw [hres]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul,Fin.sum_univ_succ]
  simp [sub_eq_add_neg]

#print axioms bulkDyson_integral_contraction
end
end GinibreWall
