import CHKCapacityGeometry
import Mathlib.Topology.Instances.ENNReal.Lemmas
namespace CHKClock
open scoped ENNReal

noncomputable def edgeContribution {d : ℕ} (u : ConeNode d→ℝ) (v w : ConeNode d) :
    ℝ≥0∞ := if displacementSq v w=1 then ENNReal.ofReal (((u v-u w)^2)/2) else 0

noncomputable def coneEnergy {d : ℕ} (u : ConeNode d→ℝ) : ℝ≥0∞ :=
  ∑' v,∑' w,edgeContribution u v w

noncomputable def cellEnergy {d : ℕ} (l : ℕ) (u : ConeNode d→ℝ) : ℝ≥0∞ :=
  ∑' v,∑' w,if cellNode l v ∧ cellNode l w then edgeContribution u v w else 0

def grounded {d : ℕ} (R : ℝ) (u : ConeNode d→ℝ) : Prop :=
    u 0=1 ∧ ∀ v,R^2≤radialSq v → u v=0

theorem displacement_symm {d : ℕ} (v w : ConeNode d) : displacementSq v w=displacementSq w v := by
  unfold displacementSq
  have h₁ : ((height v:ℝ)-(height w:ℝ))^2 = ((height w:ℝ)-(height v:ℝ))^2 := by ring
  have h₂ : (∑ i : Fin d, (v i - w i : ℝ)^2) = ∑ i : Fin d,(w i-v i : ℝ)^2 := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h₁,h₂]

theorem actual_energy_restriction {d : ℕ} {l : ℕ} {R : ℝ} (hR : 0≤R)
    (hl : Real.sqrt 2*R+1≤l) {u : ConeNode d→ℝ} (hu : grounded R u) :
    cellEnergy l u=coneEnergy u := by
  unfold cellEnergy coneEnergy
  refine tsum_congr (fun v => tsum_congr (fun w => ?_))
  split
  · rfl
  rename_i hn
  by_cases hEdge : displacementSq v w=1
  · have hInside (a b : ConeNode d) (hab : displacementSq a b=1)
        (hF : u a≠0) : cellNode l a ∧ cellNode l b := by
      have hr : radialSq a≤R^2 := le_of_not_ge (fun h=>hF (hu.2 a h))
      have hla : Real.sqrt 2*R≤(l:ℝ) := by linarith
      have hH : (height a:ℝ)≤Real.sqrt 2*R := by
        have hSq : (height a:ℝ)^2≤(Real.sqrt 2*R)^2 := by
          rw [mul_pow,Real.sq_sqrt (by norm_num)]
          linarith [height_sq_le_radius a]
        exact le_of_sq_le_sq hSq (by positivity)
      refine ⟨collar_inside_cell a hR hla hr,?_⟩
      unfold cellNode
      have hEnd : (height b : ℝ) ≤ (l : ℝ) := (unit_edge_height_difference a b hab).trans (by linarith)
      exact_mod_cast hEnd
    have hv : u v=0 := not_not.mp (fun hh=>hn (hInside v w hEdge hh))
    have hw : u w=0 := not_not.mp (fun hh=>hn ((hInside w v ((displacement_symm w v).trans hEdge) hh).symm))
    simp [edgeContribution,hEdge,hv,hw]
  · simp [edgeContribution,hEdge]

noncomputable def coneCapacity (d : ℕ) (R : ℝ) : ℝ≥0∞ :=
  ⨅ u : {f : ConeNode d→ℝ // grounded R f},coneEnergy u.val

noncomputable def cellCapacity (d l : ℕ) (R : ℝ) : ℝ≥0∞ :=
  ⨅ u : {f : ConeNode d→ℝ // grounded R f},cellEnergy l u.val

theorem actual_cap_restriction (d l : ℕ) {R : ℝ} (hR : 0≤R)
    (hl : Real.sqrt 2*R+1≤l) : cellCapacity d l R=coneCapacity d R := by
  unfold cellCapacity coneCapacity
  congr 1
  funext u
  exact actual_energy_restriction hR hl u.property

theorem cap_antitone {d : ℕ} {R S : ℝ} (hR : 0≤R) (hRS : R≤S) :
    coneCapacity d S≤coneCapacity d R := by
  unfold coneCapacity
  apply le_iInf
  intro u
  have hu : grounded S u.val := ⟨u.property.1,fun v hv =>
    u.property.2 _ ((pow_le_pow_left₀ hR hRS 2).trans hv)⟩
  exact iInf_le (fun w : {f : ConeNode d→ℝ // grounded S f} => coneEnergy w.val) ⟨u.val,hu⟩

end CHKClock
