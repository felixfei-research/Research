import XYCount
open Finset
noncomputable section
namespace MarginalXY

def chordDistance (p : ℤ × ℤ) : ℝ := Real.sqrt ((p.1:ℝ)^2+(p.2:ℝ)^2)
def latticeDistance (p q : ℤ × ℤ) : ℝ := chordDistance (p.1-q.1,p.2-q.2)

lemma abs_fst_le_chord (p : ℤ × ℤ) : |(p.1:ℝ)| ≤ chordDistance p := by
  unfold chordDistance
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (p.1:ℝ),sq_nonneg (p.2:ℝ)])

lemma abs_snd_le_chord (p : ℤ × ℤ) : |(p.2:ℝ)| ≤ chordDistance p := by
  unfold chordDistance
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (p.1:ℝ),sq_nonneg (p.2:ℝ)])

theorem lattice_annulus_count (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ) (r : ℕ) :
    (S.filter (fun p => latticeDistance p c ≤ r)).card ≤ (2*r+1)^2 := by
  apply planar_site_count _ id (fun i _ j _ he => he) c r
  intro i hi
  have hh := (mem_filter.mp hi).2
  have h₁ := (abs_fst_le_chord (i.1-c.1,i.2-c.2)).trans hh
  have h₂ := (abs_snd_le_chord (i.1-c.1,i.2-c.2)).trans hh
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

def residueFrom {L : ℕ} (c x : Fin L) : ℤ :=
  if c.val ≤ x.val then (x.val:ℤ)-c.val else (x.val:ℤ)-c.val+L

def shortestFrom {L : ℕ} (c x : Fin L) : ℤ :=
  let d := residueFrom c x
  if 2*d ≤ (L:ℤ) then d else d-L

lemma residue_range {L : ℕ} (c x : Fin L) :
    0 ≤ residueFrom c x ∧ residueFrom c x < L := by
  have h₁ := c.isLt
  have h₂ := x.isLt
  unfold residueFrom
  split <;> omega

lemma shortestFrom_inj {L : ℕ} (c : Fin L) : Function.Injective (shortestFrom c) := by
  intro x y h
  have hx := residue_range c x
  have hy := residue_range c y
  have he : residueFrom c x = residueFrom c y := by
    unfold shortestFrom at h
    dsimp only at h
    split at h <;> split at h <;> omega
  apply Fin.ext
  have h₁ := x.isLt
  have h₂ := y.isLt
  unfold residueFrom at he
  split at he <;> split at he <;> omega

lemma shortest_abs_twice {L : ℕ} (c x : Fin L) : 2*|shortestFrom c x| ≤ L := by
  have hx := residue_range c x
  unfold shortestFrom
  dsimp only
  split
  · rw [abs_of_nonneg hx.1]; assumption
  · rw [abs_of_nonpos (by omega)]
    omega

lemma shortest_min_periodic {L : ℕ} (c x : Fin L) (k : ℤ) :
    |shortestFrom c x| ≤ |shortestFrom c x+k*(L:ℤ)| := by
  let a := shortestFrom c x
  have ha := shortest_abs_twice c x
  change 2*|a| ≤ (L:ℤ) at ha
  change |a| ≤ |a+k*(L:ℤ)|
  by_cases h : k=0
  · simp [h]
  have hab : |k| ≥ 1 := Int.one_le_abs h
  have hl : (L:ℤ) ≤ |k*(L:ℤ)| := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg L)]
    simpa using mul_le_mul_of_nonneg_right hab (Int.natCast_nonneg L)
  have ht : |k*(L:ℤ)| ≤ |a+k*(L:ℤ)|+|a| := by
    convert abs_sub (a+k*(L:ℤ)) a using 1 <;> ring
  omega

def torusOffset {L : ℕ} (c x : Fin L × Fin L) : ℤ × ℤ :=
  (shortestFrom c.1 x.1, shortestFrom c.2 x.2)

def torusDistance {L : ℕ} (c x : Fin L × Fin L) : ℝ := chordDistance (torusOffset c x)

theorem torus_annulus_count {L : ℕ} (S : Finset (Fin L × Fin L)) (c : Fin L × Fin L) (r : ℕ) :
    (S.filter (fun p => torusDistance c p ≤ r)).card ≤ (2*r+1)^2 := by
  have hinj : Function.Injective (torusOffset c) := by
    intro i j he
    exact Prod.ext (shortestFrom_inj c.1 (congrArg Prod.fst he))
      (shortestFrom_inj c.2 (congrArg Prod.snd he))
  apply planar_site_count _ (torusOffset c) hinj.injOn (0,0) r
  intro i hi
  have hh := (mem_filter.mp hi).2
  have h₁ := (abs_fst_le_chord (torusOffset c i)).trans hh
  have h₂ := (abs_snd_le_chord (torusOffset c i)).trans hh
  change |(torusOffset c i).1 - 0| ≤ _ ∧ |(torusOffset c i).2 - 0| ≤ _
  rw [sub_zero,sub_zero]
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

#print axioms lattice_annulus_count
#print axioms shortest_min_periodic
#print axioms torus_annulus_count
end MarginalXY
