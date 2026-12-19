import BoseManyBondSectors

open MeasureTheory Set
open scoped BigOperators Matrix Matrix.Norms.Operator ENNReal
noncomputable section
namespace BoseTransfer
open Classical
set_option maxHeartbeats 5200000

abbrev LatticeMatrix (L Q : ℕ) := Mat (WindingTilt.Config L Q)
def manySiteTensor {L Q : ℕ} (A : Fin L → Mat (SiteConfig Q)) : LatticeMatrix L Q :=
  fun i j => ∏ x, A x (i x) (j x)

theorem manySiteTensor_mul {L Q : ℕ} (A B : Fin L → Mat (SiteConfig Q)) :
    manySiteTensor A * manySiteTensor B = manySiteTensor (fun x => A x * B x) := by
  ext i j
  simp only [Matrix.mul_apply,manySiteTensor,← Finset.prod_mul_distrib,Fintype.prod_sum]

theorem manySiteTensor_trace {L Q : ℕ} (A : Fin L → Mat (SiteConfig Q)) :
    (manySiteTensor A).trace = ∏ x, (A x).trace := by
  simp only [Matrix.trace,manySiteTensor,Matrix.diag,Fintype.prod_sum]

theorem manySiteTensor_diag {L Q : ℕ} (d : Fin L → SiteConfig Q → ℝ) :
    manySiteTensor (fun x => Matrix.diagonal (d x)) = Matrix.diagonal (fun i => ∏ x,d x (i x)) := by
  ext i j
  by_cases he : i = j
  · subst j
    simp [manySiteTensor]
  · have hne : ∃ x, i x ≠ j x := by contrapose! he; funext x; exact he x
    obtain ⟨x,hx⟩ := hne
    rw [Matrix.diagonal_apply_ne _ he]
    exact Finset.prod_eq_zero (Finset.mem_univ x) (Matrix.diagonal_apply_ne _ hx)

lemma lattice_factor_tensor {L Q : ℕ} (β U μ t : ℝ) :
    matExp ((-β) • (BoseWinding.onsite U μ : LatticeMatrix L Q)) t =
      manySiteTensor (fun _ => factor Q β U μ t) := by
  unfold matExp BoseWinding.onsite factor
  rw [manySiteTensor_diag,smul_smul,← Matrix.diagonal_smul,Matrix.exp_diagonal]
  congr 1
  funext i
  rw [← Real.exp_sum,← Finset.mul_sum]
  rw [Pi.coe_exp]
  simp only [Pi.smul_apply,smul_eq_mul,Real.exp_eq_exp_ℝ,site]
  congr 1
  ring

/-- Directed edge, with the orientation used by the two local histories. -/
structure PhysicalEndpoints (E : Type*) (L : ℕ) where
  left : E → Fin L
  right : E → Fin L
  distinct : ∀ e, left e ≠ right e

variable {E : Type*} {L Q : ℕ}

def localBondMark (σ : PhysicalEndpoints E L) (β J : ℝ) (e : E) (b : Bool)
    (x : Fin L) : Mat (SiteConfig Q) :=
  if x = σ.left e then Real.sqrt (β*J) • ladder Q (!b)
  else if x = σ.right e then Real.sqrt (β*J) • ladder Q b
  else 1

def physicalBondHop (σ : PhysicalEndpoints E L) (β J : ℝ) (e : E) (b : Bool) :
    LatticeMatrix L Q :=
  (β*J) • if b then BoseWinding.ordinaryHop (σ.right e) (σ.left e)
    else BoseWinding.ordinaryHop (σ.left e) (σ.right e)

lemma hop_manySiteTensor_base (d s : Fin L) (hds : d ≠ s) (β J : ℝ) (hβJ : 0 ≤ β*J) :
    manySiteTensor (fun x => if x = d then Real.sqrt (β*J) • create Q
        else if x = s then Real.sqrt (β*J) • annihilate Q else 1) =
      (β*J) • (BoseWinding.ordinaryHop d s : LatticeMatrix L Q) := by
  ext i j
  let w (x : Fin L) := (if x = d then Real.sqrt (β*J) • create Q
        else if x = s then Real.sqrt (β*J) • annihilate Q else (1 : Mat (SiteConfig Q))) (i x) (j x)
  change (∏ x,w x) = _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ d),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hds.symm,Finset.mem_univ s⟩)]
  have hd : w d = Real.sqrt (β*J) * (create Q (i d) (j d)) := by simp [w]
  have hs : w s = Real.sqrt (β*J) * (annihilate Q (i s) (j s)) := by simp [w,hds.symm]
  rw [hd,hs]
  have hc :
      (∏ x ∈ (Finset.univ.erase d).erase s,w x) =
        if ∀ x, x ≠ d → x ≠ s → i x = j x then 1 else 0 := by
    split_ifs with he
    · apply Finset.prod_eq_one
      intro x hx
      have hh := Finset.mem_erase.mp hx
      have hh' := Finset.mem_erase.mp hh.2
      have hi : i x = j x := he x hh'.1 hh.1
      simp [w,hh.1,hh'.1,Matrix.one_apply,hi]
    · push_neg at he
      obtain ⟨x,hxd,hxs,hij⟩ := he
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hxs,Finset.mem_erase.mpr ⟨hxd,Finset.mem_univ _⟩⟩)
        (by simp [w,hxs,hxd,Matrix.one_apply_ne hij])
  rw [hc]
  have hV : WindingTilt.Valid i j d s 1 ↔
      ((i d).val = (j d).val+1) ∧ ((j s).val = (i s).val+1) ∧
       ∀ x, x ≠ d → x ≠ s → i x = j x := by
    constructor
    · intro h
      refine ⟨?_,?_,fun x hxd hxs => ?_⟩
      · have H := h.2 d
        simp [hds] at H
        exact_mod_cast H
      · have H := h.2 s
        simp [hds.symm] at H
        omega
      · have H := h.2 x
        simp [hxd,hxs] at H
        exact Fin.ext (by exact_mod_cast H)
    · rintro ⟨hd,hs,ho⟩
      refine ⟨hds,fun x => ?_⟩
      by_cases hx : x = d
      · subst x
        simp [hds]
        exact_mod_cast hd
      · by_cases hxs : x = s
        · subst x
          simp [hx]
          omega
        · simp [hx,hxs,ho x hx hxs]
  simp only [BoseWinding.ordinaryHop,WindingTilt.hop,Matrix.smul_apply,smul_eq_mul,hV,
    create,annihilate,Matrix.transpose_apply]
  split_ifs with hd hs' hv <;> simp_all
  have hjs : ((j s).val : ℝ) = (i s).val+1 := by
    have h0 := hV.2 s
    simp [Ne.symm hds] at h0
    exact_mod_cast (show (j s).val = (i s).val+1 by omega)
  rw [← hjs]
  calc
    _ = (Real.sqrt (β*J)*Real.sqrt (β*J)) *
      (Real.sqrt ((j d).val+1)*Real.sqrt ((j s).val:ℝ)) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hβJ]

theorem localBondMark_tensor (σ : PhysicalEndpoints E L) (β J : ℝ)
    (hβJ : 0 ≤ β*J) (e : E) (b : Bool) :
    manySiteTensor (localBondMark (Q:=Q) σ β J e b) = physicalBondHop σ β J e b := by
  cases b
  · simpa [localBondMark,physicalBondHop,ladder] using
      (hop_manySiteTensor_base (Q:=Q) (σ.left e) (σ.right e) (σ.distinct e) β J hβJ)
  · have hi : localBondMark (Q:=Q) σ β J e true = fun x =>
        if x = σ.right e then Real.sqrt (β*J) • create Q
          else if x = σ.left e then Real.sqrt (β*J) • annihilate Q else 1 := by
      funext x
      by_cases h : x = σ.left e <;> by_cases h' : x = σ.right e <;>
        simp_all [localBondMark,ladder,(σ.distinct e),(σ.distinct e).symm]
    rw [hi]
    simpa [physicalBondHop] using
      (hop_manySiteTensor_base (Q:=Q) (σ.right e) (σ.left e) (σ.distinct e).symm β J hβJ)

#print axioms localBondMark_tensor
end BoseTransfer
