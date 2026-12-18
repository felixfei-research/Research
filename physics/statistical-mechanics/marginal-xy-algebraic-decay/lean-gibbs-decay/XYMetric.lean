import XYGeometries
open Complex
noncomputable section
namespace MarginalXY

lemma shortest_lift {L : ℕ} (c x : Fin L) :
    ∃ k : ℤ, shortestFrom c x = (x.val:ℤ)-c.val + k*(L:ℤ) := by
  unfold shortestFrom
  dsimp only
  split <;> unfold residueFrom <;> split
  · refine ⟨0,?_⟩; ring
  · refine ⟨1,?_⟩; ring
  · refine ⟨-1,?_⟩; ring
  · refine ⟨0,?_⟩; ring

lemma shortest_le_any_lift {L : ℕ} (c x : Fin L) (k : ℤ) :
    |shortestFrom c x| ≤ |(x.val:ℤ)-c.val + k*(L:ℤ)| := by
  obtain ⟨t,ht⟩ := shortest_lift c x
  have hh := shortest_min_periodic c x (k-t)
  convert hh using 2
  rw [ht]
  ring

lemma shortest_add_le {L : ℕ} (c x y : Fin L) :
    |shortestFrom c y| ≤ |shortestFrom c x+shortestFrom x y| := by
  obtain ⟨k,hk⟩ := shortest_lift c x
  obtain ⟨l,hl⟩ := shortest_lift x y
  rw [hk,hl,show (x.val:ℤ)-c.val+k*(L:ℤ)+((y.val:ℤ)-x.val+l*(L:ℤ)) =
    (y.val:ℤ)-c.val+(k+l)*(L:ℤ) by ring]
  exact shortest_le_any_lift c y _

lemma chord_mono_abs (p q : ℤ × ℤ) (h₁ : |p.1| ≤ |q.1|) (h₂ : |p.2| ≤ |q.2|) :
    chordDistance p ≤ chordDistance q := by
  apply Real.sqrt_le_sqrt
  have h₁' : |(p.1:ℝ)| ≤ |(q.1:ℝ)| := by exact_mod_cast h₁
  have h₂' : |(p.2:ℝ)| ≤ |(q.2:ℝ)| := by exact_mod_cast h₂
  have t₁ := pow_le_pow_left₀ (abs_nonneg _) h₁' 2
  have t₂ := pow_le_pow_left₀ (abs_nonneg _) h₂' 2
  simp only [sq_abs] at t₁ t₂
  exact add_le_add t₁ t₂

lemma chord_eq_norm (p : ℤ × ℤ) :
    chordDistance p = ‖(p.1:ℂ)+(p.2:ℂ)*I‖ := by
  unfold chordDistance
  rw [Complex.norm_def]
  congr 1
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two]

lemma chord_triangle (p q : ℤ × ℤ) : chordDistance (p+q) ≤ chordDistance p+chordDistance q := by
  rw [chord_eq_norm,chord_eq_norm,chord_eq_norm]
  have he : (((p+q).1:ℤ):ℂ) + (((p+q).2:ℤ):ℂ)*I =
     ((p.1:ℂ)+(p.2:ℂ)*I) + ((q.1:ℂ)+(q.2:ℂ)*I) := by
    simp only [Prod.fst_add,Prod.snd_add,Int.cast_add]
    ring
  rw [he]
  exact norm_add_le _ _

theorem torus_triangle {L : ℕ} (c x y : Fin L × Fin L) :
    torusDistance c y ≤ torusDistance c x+torusDistance x y := by
  unfold torusDistance
  refine (chord_mono_abs (torusOffset c y) (torusOffset c x+torusOffset x y) ?_ ?_).trans
    (chord_triangle _ _)
  · exact shortest_add_le c.1 x.1 y.1
  · exact shortest_add_le c.2 x.2 y.2

#print axioms torus_triangle
end MarginalXY
