import EndoPhysicalModeBasis
import Mathlib.Topology.Algebra.InfiniteSum.Real
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1200000

theorem endo_mode_coeff_summable {a b : ℝ} (ha : 0<a) (hb : 0<b) (s t : Bool)
    (u : EndoRectL2 a b) :
    Summable (fun k => ⟪endoModeLp a b s t k,u⟫_ℝ^2) := by
  let B := endoModeBasis ha hb s t
  have H (k : ℕ×ℕ) : B.repr u k = ⟪endoModeLp a b s t k,u⟫_ℝ := by
    rw [B.repr_apply_apply,endo_modeBasis_eq]
  simp_rw [←H]
  have K := (lp.memℓp (B.repr u)).summable (by norm_num : 0<(2:ℝ≥0∞).toReal)
  simpa [Real.norm_eq_abs,sq_abs] using K

theorem endo_sum_shift_y (F : ℕ×ℕ→ℝ) (hF : ∀ k, 0≤F k)
    (h0 : ∀ i,F (i,0)=0) :
    (Summable F ↔ Summable (fun k : ℕ×ℕ => F (k.1,k.2+1))) ∧
    (Summable F → (∑' k,F k)=∑' k : ℕ×ℕ,F (k.1,k.2+1)) := by
  let G : ℕ×ℕ→ℝ := fun k=>F (k.1,k.2+1)
  have hG : ∀ k,0≤G k := fun k=> hF _
  have hFsplit := summable_prod_of_nonneg hF
  have hGsplit := summable_prod_of_nonneg hG
  have HR (hr : ∀ i, Summable (fun j=>F (i,j))) (i : ℕ) :
      (∑' j,F (i,j)) = ∑' j,G (i,j) := by
    rw [(hr i).tsum_eq_zero_add,h0,zero_add]
  have HE : Summable F ↔ Summable G := by
    constructor
    · intro h
      obtain ⟨h1,h2⟩ := hFsplit.mp h
      exact hGsplit.mpr ⟨fun i=>(summable_nat_add_iff 1).mpr (h1 i), h2.congr (HR h1)⟩
    · intro h
      obtain ⟨h1,h2⟩ := hGsplit.mp h
      have hF1 : ∀ i,Summable (fun j=>F (i,j)) := fun i=>(summable_nat_add_iff 1).mp (h1 i)
      exact hFsplit.mpr ⟨hF1,h2.congr (fun i => (HR hF1 i).symm)⟩
  refine ⟨HE,fun h=>?_⟩
  change (∑' k,F k)=∑' k,G k
  rw [h.tsum_prod,(HE.mp h).tsum_prod]
  exact tsum_congr (HR (hFsplit.mp h).1)

theorem endo_sum_shift_x (F : ℕ×ℕ→ℝ) (hF : ∀ k, 0≤F k)
    (h0 : ∀ j,F (0,j)=0) :
    (Summable F ↔ Summable (fun k : ℕ×ℕ => F (k.1+1,k.2))) ∧
    (Summable F → (∑' k,F k)=∑' k : ℕ×ℕ,F (k.1+1,k.2)) := by
  let E := Equiv.prodComm ℕ ℕ
  let G : ℕ×ℕ→ℝ := F ∘ E
  let J : ℕ×ℕ→ℝ := fun k => F (k.1+1,k.2)
  have HG := endo_sum_shift_y G (fun k=>hF _) h0
  have H1 : Summable G ↔ Summable F := E.summable_iff (f:=F)
  have H2 : Summable (fun k : ℕ×ℕ => G (k.1,k.2+1)) ↔ Summable J := by
    change Summable (J ∘ E) ↔ Summable J
    exact E.summable_iff (f:=J)
  have HE := H1.symm.trans (HG.1.trans H2)
  refine ⟨HE,fun h=>?_⟩
  calc
    (∑' k,F k) = ∑' k,G k := (E.tsum_eq F).symm
    _ = ∑' k : ℕ×ℕ,G (k.1,k.2+1) := HG.2 (H1.mpr h)
    _ = ∑' k,J k := by
      change (∑' k : ℕ×ℕ, F (k.2+1,k.1)) = ∑' k : ℕ×ℕ,F (k.1+1,k.2)
      exact E.tsum_eq J

#print axioms endo_mode_coeff_summable
#print axioms endo_sum_shift_y
#print axioms endo_sum_shift_x
end EndoConnected
