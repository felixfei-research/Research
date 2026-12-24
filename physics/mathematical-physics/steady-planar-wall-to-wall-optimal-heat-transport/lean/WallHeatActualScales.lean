import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open Finset Real
noncomputable section
namespace PlanarWallHeat

def L (A : ℝ) (j : ℕ) : ℝ := 16*A*16^j
def lambda (A Eξ : ℝ) (m j : ℕ) : ℝ := (1/16)*Real.sqrt ((m:ℝ)*L A j/Eξ)

/-- Exact dyadic-by-four label scale and 16-fold spatial scale. -/
theorem actual_scale_ratio (A Eξ : ℝ) (m j : ℕ)
    (hA : 0<A) (hE : 0<Eξ) :
    L A (j+1)=16*L A j ∧ lambda A Eξ m (j+1)=4*lambda A Eξ m j := by
  have he : L A (j+1)=16*L A j := by unfold L; rw [pow_succ]; ring
  refine ⟨he,?_⟩
  unfold lambda
  rw [he,show (m:ℝ)*(16*L A j)/Eξ=16*((m:ℝ)*L A j/Eξ) by ring,
    Real.sqrt_mul (by norm_num : (0:ℝ)≤16)]
  norm_num
  ring

/-- The actual low-label flux bound of Section 3.1 is exactly 1/8 on
each good interval at its prescribed lambda threshold. -/
theorem actual_low_label_cost (A Eξ E : ℝ) (m j : ℕ)
    (hA : 0<A) (hEξ : 0<Eξ) (hm : 0<m)
    (hE : 0≤E) (hgood : E≤4*Eξ/(m:ℝ)) :
    lambda A Eξ m j*Real.sqrt (E/L A j)≤1/8 := by
  have hL : 0<L A j := by unfold L; positivity
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hs := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hgood hL.le)
  have hlam : 0≤lambda A Eξ m j := by unfold lambda; positivity
  apply (mul_le_mul_of_nonneg_left hs hlam).trans
  unfold lambda
  rw [mul_assoc,← Real.sqrt_mul (by positivity : 0≤(m:ℝ)*L A j/Eξ)]
  have he : (m:ℝ)*L A j/Eξ*(4*Eξ/(m:ℝ)/L A j)=4 := by field_simp
  rw [he]
  norm_num

/-- The ordinary mean-flux defect on I_j is at most sqrt(A/L_j) ≤1/4. -/
theorem actual_mean_flux_cost (A : ℝ) (j : ℕ) (hA : 0<A) :
    Real.sqrt (A/L A j)≤1/4 := by
  have hj : 1≤(16:ℝ)^j := one_le_pow₀ (by norm_num)
  have hL : 0<L A j := by unfold L; positivity
  have hb : A/L A j≤1/16 := by
    apply (div_le_iff₀ hL).mpr
    unfold L
    nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hj)]
  have h1 := Real.sqrt_le_sqrt hb
  norm_num [show (1/16:ℝ)=(1/4)^2 by norm_num] at h1
  exact h1

/-- The actual two errors leave pairing at least 5/8 on every good scale. -/
theorem actual_good_dual_pairing (p low val : ℝ)
    (hp : |p-1|≤1/4) (hl : |low|≤1/8) (hval : val=p-low) :
    5/8≤val := by
  have hp' := (abs_le.mp hp).1
  have hl' := (abs_le.mp hl).2
  linarith

/-- Energy counting: at least 3/4 of the m geometric intervals are good
when their disjoint horizontal-gradient energy sum is at most Eξ. -/
theorem actual_good_count (m : ℕ) (Eξ : ℝ) (e : ℕ→ℝ)
    (hm : 0<m) (hE : 0<Eξ)
    (he : ∀ j∈Finset.range m, 0≤e j)
    (hBudget : ∑ j∈Finset.range m,e j≤Eξ) :
    let G := (Finset.range m).filter (fun j => e j≤4*Eξ/(m:ℝ))
    (3/4:ℝ)*(m:ℝ)≤G.card := by
  dsimp
  let G := (Finset.range m).filter (fun j => e j≤4*Eξ/(m:ℝ))
  let B := (Finset.range m).filter (fun j => ¬ e j≤4*Eξ/(m:ℝ))
  have hBsub : B⊆Finset.range m := filter_subset _ _
  have hBsum := Finset.sum_le_sum_of_subset_of_nonneg hBsub (fun j hj _ => he j hj)
  have hBad : (∑ j∈B,(4*Eξ/(m:ℝ)))≤∑ j∈B,e j := by
    apply Finset.sum_le_sum
    intro j hj
    exact le_of_lt (lt_of_not_ge (mem_filter.mp hj).2)
  rw [Finset.sum_const,nsmul_eq_mul] at hBad
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hLe : ((B.card:ℝ)*4*Eξ)/(m:ℝ)≤Eξ := by
    have hh := hBad.trans (hBsum.trans hBudget)
    rw [← mul_div_assoc] at hh
    ring_nf at hh ⊢
    exact hh
  have hBcard : (B.card:ℝ)≤(m:ℝ)/4 := by
    have hh := (div_le_iff₀ hmR).mp hLe
    nlinarith [mul_le_mul_of_nonneg_right (show (0:ℝ)≤B.card by positivity) hE.le,
      (le_of_mul_le_mul_right (show (B.card:ℝ)*4*Eξ≤(m:ℝ)*Eξ by linarith) hE)]
  have hcards : G.card+B.card=m := by
    unfold G B
    rw [Finset.filter_card_add_filter_neg_card_eq_card,card_range]
  have hcast : (G.card:ℝ)+(B.card:ℝ)=(m:ℝ) := by exact_mod_cast hcards
  change (3/4:ℝ)*(m:ℝ)≤G.card
  linarith

/-- The exact disjoint geometric label bands do not overlap; thresholds
can grow by factors of 4 without any Fourier-structure assumption. -/
theorem label_bands_disjoint (lami lamj ψ : ℝ)
    (hlam : 0<lami) (hscale : 4*lami≤lamj) :
    ¬ (lami/2< |ψ| ∧ |ψ|<lami ∧ lamj/2< |ψ| ∧ |ψ|<lamj) := by
  rintro ⟨_,hi,hj,_⟩
  linarith

#print axioms actual_scale_ratio
#print axioms actual_low_label_cost
#print axioms actual_mean_flux_cost
#print axioms actual_good_dual_pairing
#print axioms actual_good_count
#print axioms label_bands_disjoint
end PlanarWallHeat

