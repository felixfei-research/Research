import CHKCapacityRestriction
namespace CHKClock
open Finset
variable {V : Type*} [Fintype V]

noncomputable def charge (w : V→V→ℝ) (u : V→ℝ) (i : V) :=
  ∑ j,w i j*(u i-u j)

noncomputable def greenEnergy (w : V→V→ℝ) (u f : V→ℝ) :=
  (∑ i,∑ j,w i j*(u i-u j)*(f i-f j))/2

theorem green_eq_charge (w : V→V→ℝ) (hs : ∀ i j,w i j=w j i) (u f : V→ℝ) :
    greenEnergy w u f=∑ i, f i*charge w u i := by
  have hswap : (∑ i,∑ j,w i j*(u i-u j)*f j) =
      -(∑ i,∑ j,w i j*(u i-u j)*f i) := by
    rw [Finset.sum_comm,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hs j i]
    ring
  unfold greenEnergy charge
  have he : (∑ i,∑ j,w i j*(u i-u j)*(f i-f j)) =
      (∑ i,∑ j,w i j*(u i-u j)*f i)-(∑ i,∑ j,w i j*(u i-u j)*f j) := by
    rw [←Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [he,hswap]
  simp_rw [Finset.mul_sum, mul_comm (f _)]
  ring

theorem charge_sum_zero (w : V→V→ℝ) (hs : ∀ i j,w i j=w j i) (u : V→ℝ) :
    ∑ i,charge w u i=0 := by
  have h := green_eq_charge w hs u (fun _ => 1)
  simpa [greenEnergy] using h.symm

theorem energy_swap (w : V→V→ℝ) (u f : V→ℝ) :
    greenEnergy w u f=greenEnergy w f u := by
  unfold greenEnergy
  congr 1
  exact Finset.sum_congr rfl (fun i _=> Finset.sum_congr rfl (fun j _ => by ring))

theorem trace_pairing (w : V→V→ℝ) (hs : ∀ i j,w i j=w j i)
    {u H : V→ℝ} {ports : Set V}
    (hH : ∀ i∉ports,charge w H i=0)
    (huH : ∀ i∈ports,u i=H i) :
    greenEnergy w u H=greenEnergy w H H := by
  rw [energy_swap w u H,green_eq_charge w hs,green_eq_charge w hs]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i∈ports
  · rw [huH i h]
  · simp [hH i h]

end CHKClock
