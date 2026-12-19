import LondonCorrelatedTrial
open Finset
open scoped BigOperators InnerProductSpace
namespace LondonUniform
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {P : Type*} [DecidableEq P]

/-- Exact normalized disjoint-sector energy algebra. In the physical
application u enumerates the permuted copies and sign their permutation
signature. Mutual norm/form orthogonality is the continuum locality input. -/
theorem signed_disjoint_orbit_preserves_norm_and_energy
    (S : Finset P) (hS : S.Nonempty) (u : P→H) (sign : P→ℝ) (q : Form H) (a : ℝ)
    (hSig : ∀ p∈S,(sign p)^2=1) (hU : ∀ p∈S,‖u p‖=1)
    (hn : ∀ p∈S,∀ r∈S,p≠r → ⟪u p,u r⟫_ℝ=0)
    (hf : ∀ p∈S,∀ r∈S,p≠r → q (u p) (u r)=0)
    (hDiag : ∀ p∈S,q (u p) (u p)=a) :
    let v := (Real.sqrt (S.card:ℝ))⁻¹ • (∑ p∈S,sign p • u p)
    ‖v‖=1 ∧ q v v=a := by
  let z := ∑ p∈S, sign p • u p
  have hExpand {a : ℝ} (M : Form H) (hD : ∀ p∈S,M (u p) (u p)=a)
      (hO : ∀ p∈S,∀ r∈S,p≠r → M (u p) (u r)=0) :
      M z z=(S.card:ℝ)*a := by
    dsimp only [z]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    calc
      _ = ∑ p∈S,a := by
        apply sum_congr rfl
        intro p hp
        rw [sum_eq_single_of_mem p hp]
        · have hm := hSig p hp
          rw [hD p hp]
          nlinarith only [congrArg (fun t : ℝ => t*a) hm]
        · intro r hr hne
          rw [hO r hr p hp hne,mul_zero]
      _ = _ := by simp [nsmul_eq_mul]
  have hN : 0<(S.card:ℝ) := by exact_mod_cast card_pos.2 hS
  have hroot : 0<Real.sqrt (S.card:ℝ) := Real.sqrt_pos.2 hN
  have hsq : (Real.sqrt (S.card:ℝ))^2=(S.card:ℝ) := Real.sq_sqrt hN.le
  let M : Form H := innerₗ H
  have hNormN : ‖z‖^2=(S.card:ℝ) := by
    have h := hExpand (a:=1) M (fun p hp => by
      change ⟪u p,u p⟫_ℝ=1
      rw [real_inner_self_eq_norm_sq,hU p hp]; norm_num) hn
    change ⟪z,z⟫_ℝ = (S.card:ℝ)*1 at h
    simpa only [real_inner_self_eq_norm_sq,mul_one] using h
  have hNorm : ‖z‖=Real.sqrt (S.card:ℝ) := by
    rw [← hNormN,Real.sqrt_sq (norm_nonneg _)]
  dsimp only
  change ‖(Real.sqrt (S.card:ℝ))⁻¹ • z‖=1 ∧
    q ((Real.sqrt (S.card:ℝ))⁻¹ • z) ((Real.sqrt (S.card:ℝ))⁻¹ • z) = a
  constructor
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 hroot),hNorm,inv_mul_cancel₀ hroot.ne']
  · simp only [map_smul, LinearMap.smul_apply,smul_eq_mul]
    rw [hExpand q hDiag hf]
    calc
      _ = ((Real.sqrt (S.card:ℝ))^2)⁻¹ * ((S.card:ℝ)*a) := by rw [← inv_pow]; ring
      _ = _ := by rw [hsq,← mul_assoc,inv_mul_cancel₀ hN.ne',one_mul]

#print axioms signed_disjoint_orbit_preserves_norm_and_energy
end
end LondonUniform
