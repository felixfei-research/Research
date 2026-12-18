import EndoGlueVerticalLoops
noncomputable section
namespace EndoJordan
open Set
open scoped Topology

def flipPlane : Plane ≃ₜ Plane := Homeomorph.prodComm ℝ ℝ

theorem endpoints_below_connector (y l a b : ℝ) (hl : 0<l)
    {E L : Set Plane} (hE : E⊆(univ:Set ℝ)×ˢ Iic (y-l))
    (hL : L⊆(univ:Set ℝ)×ˢ Ici y) :
    horizontalEnds y a b ⊆
      (interior (E ∪ (Icc a b ×ˢ Icc (y-l) y) ∪ L))ᶜ := by
  let H := flipPlane
  have hE' : H ⁻¹' E ⊆ Iic (y-l)×ˢ (univ:Set ℝ) :=
    fun p hp => ⟨(hE hp).2,mem_univ _⟩
  have hL' : H ⁻¹' L ⊆ Ici y×ˢ (univ:Set ℝ) :=
    fun p hp => ⟨(hL hp).2,mem_univ _⟩
  have h := left_band_limit_points y l a b hl hE' hL'
  intro z hz HZ
  have hp : H z∈doorEnds y a b := by
    rcases hz with h|h
    · change z=(a,y) at h
      subst z
      exact Or.inl rfl
    · change z=(b,y) at h
      subst z
      exact Or.inr rfl
  apply h hp
  have hEpre : H ⁻¹' (E ∪ Icc a b ×ˢ Icc (y-l) y ∪ L) =
      H ⁻¹' E ∪ leftTile y l a b ∪ H ⁻¹' L := by
    simp only [preimage_union]
    have H' : H ⁻¹' (Icc a b ×ˢ Icc (y-l) y) = leftTile y l a b := by
      ext p
      change (p.2∈Icc a b ∧ p.1∈Icc (y-l) y) ↔ (p.1∈Icc (y-l) y ∧ p.2∈Icc a b)
      exact and_comm
    rw [H']
  rw [← hEpre,← H.preimage_interior]
  exact HZ

theorem endpoints_above_connector (y r a b : ℝ)
    {K : Set Plane} (hK : K⊆(univ:Set ℝ)×ˢ Iic y) :
    horizontalEnds y a b⊆(interior (K ∪ Icc a b ×ˢ Icc y (y+r)))ᶜ := by
  let H := flipPlane
  have hK' : H ⁻¹' K ⊆ Iic y×ˢ (univ:Set ℝ) := fun p hp => ⟨(hK hp).2,mem_univ _⟩
  have h := right_band_limit_points y r a b hK'
  intro z hz HZ
  have hp : H z∈doorEnds y a b := by
    rcases hz with h|h
    · change z=(a,y) at h
      subst z
      exact Or.inl rfl
    · change z=(b,y) at h
      subst z
      exact Or.inr rfl
  apply h hp
  have hEpre : H ⁻¹' (K∪ Icc a b ×ˢ Icc y (y+r)) =
      H ⁻¹' K ∪ rightTile y r a b := by
    simp only [preimage_union]
    have H' : H ⁻¹' (Icc a b ×ˢ Icc y (y+r)) = rightTile y r a b := by
      ext p
      change (p.2∈Icc a b ∧ p.1∈Icc y (y+r)) ↔ (p.1∈Icc y (y+r) ∧ p.2∈Icc a b)
      exact and_comm
    rw [H']
  rw [← hEpre,← H.preimage_interior]
  exact HZ

#print axioms endpoints_below_connector
end EndoJordan
