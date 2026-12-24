import SSHPeierlsActualSeamLadders

noncomputable section
open scoped BigOperators

namespace SSHPeierls

section HalfAverage
variable {β X Y : Type*} [Fintype β] [DecidableEq β]

def halfAverage (S : Finset X) (a : X → ℂ)
    (U : X → Matrix (β → Bool) (β → Bool) ℂ) : Matrix (β → Bool) (β → Bool) ℂ :=
  fun s t => ∑ x ∈ S, a x * U x s t

/-- Sums over the two interiors are independent; both may share the fixed seam radii. -/
theorem canonicalPairTrace_avg (e : β ≃ β) (S : Finset X) (T : Finset Y)
    (a : X → ℂ) (b : Y → ℂ) (U : X → Matrix (β → Bool) (β → Bool) ℂ)
    (V : Y → Matrix (β → Bool) (β → Bool) ℂ) :
    canonicalPairTrace e (halfAverage S a U) (halfAverage T b V) =
      ∑ x ∈ S, ∑ y ∈ T, (a x * star (b y)) * canonicalPairTrace e (U x) (V y) := by
  change (∑ p : HalfFilledPair β, (∑ x ∈ S, a x * U x p.1.1 p.1.1) *
      star (∑ y ∈ T, b y * V y (holeMap e p.1.2) (holeMap e p.1.2))) =
    ∑ x ∈ S, ∑ y ∈ T, (a x * star (b y)) *
      ∑ p : HalfFilledPair β, U x p.1.1 p.1.1 * star (V y (holeMap e p.1.2) (holeMap e p.1.2))
  let g (p : HalfFilledPair β) (x : X) (y : Y) : ℂ :=
    (a x * star (b y)) * (U x p.1.1 p.1.1 * star (V y (holeMap e p.1.2) (holeMap e p.1.2)))
  calc
    _ = ∑ p : HalfFilledPair β, ∑ x ∈ S, ∑ y ∈ T, g p x y := by
      apply Finset.sum_congr rfl
      intro p _
      rw [star_sum, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      dsimp only [g]
      rw [star_mul]
      ring
    _ = ∑ x ∈ S, ∑ y ∈ T, ∑ p : HalfFilledPair β, g p x y := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      exact (Finset.mul_sum _ _ _).symm

theorem canonicalPairTrace_same_avg_nonneg (e : β ≃ β) (S : Finset X)
    (a : X → ℂ) (U : X → Matrix (β → Bool) (β → Bool) ℂ) :
    0 ≤ (∑ x ∈ S, ∑ y ∈ S, (a x * star (a y)) * canonicalPairTrace e (U x) (U y)).re := by
  rw [← canonicalPairTrace_avg e S S a a U U, canonicalPairTrace_self_re]
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

end HalfAverage

/-- Two opposite seams, each with its own actual periodic Mehler time circle. -/
def actualTwoSeamAverage (nt : ℕ) [NeZero nt] (M ω h t : ℝ)
    (r : Bool × ZMod nt → ℝ) (u : Bool × ZMod nt → ℕ) : ℝ :=
  ∑ s : Bool × ZMod nt → Bool, monomial u s *
    Real.exp (meshMehlerExponent (bondTimeStep Bool nt) (mehlerA M ω h) (mehlerD M ω h) t r s)

theorem actualTwoSeamAverage_nonneg (nt : ℕ) [NeZero nt] (M ω h t : ℝ)
    (hM : 0 < M) (hω : 0 < ω) (hh : 0 < h) (ht : 0 ≤ t)
    (r : Bool × ZMod nt → ℝ) (hr : ∀ i, 0 ≤ r i) (u : Bool × ZMod nt → ℕ) :
    0 ≤ actualTwoSeamAverage nt M ω h t r u := by
  let next := bondTimeStep Bool nt
  let K := meshCoupling next (mehlerA M ω h) (mehlerD M ω h) t r
  let C := meshConstant next (mehlerA M ω h) (mehlerD M ω h) t r
  have hq : actualTwoSeamAverage nt M ω h t r u =
      Real.exp C * moment Finset.univ (meshPower next) K u := by
    unfold actualTwoSeamAverage moment
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [meshMehlerExponent_eq, Real.exp_add]
    change monomial u s * (Real.exp C * Real.exp (action Finset.univ (meshPower next) K s)) = _
    ring
  rw [hq]
  exact mul_nonneg (Real.exp_pos C).le (griffithsI_raw Finset.univ (meshPower next) K
    (fun j _ => physical_meshCoupling_nonneg next M ω h t hM hω hh ht r hr j) u)

theorem sshCanonicalTrace_pair (k : ℕ) (e : Fin (2*k+1) ≃ Fin (2*k+1))
    (U V : Matrix (Fin (2*k+1) → Bool) (Fin (2*k+1) → Bool) ℂ) :
    Matrix.trace (sshCanonicalReflected k e U V) = canonicalPairTrace e U V :=
  (sshHalfFilledChart k).sum_comp (fun p => tensorEntries U (halfTheta e V) p.1 p.1)

/-- Original finite seam algebra with literal half-filling and actual shifted harmonic seam
weights. The finite index T describes shared radius data; the interior indices on the reflected
sides are independent and have exactly the same family of weighted half-words. -/
theorem finite_original_spatial_seam_reflection_nonneg {R W X : Type*}
    (k nt : ℕ) [NeZero nt] (e : Fin (2*k+1) ≃ Fin (2*k+1))
    (M ω h t : ℝ) (hM : 0 < M) (hω : 0 < ω) (hh : 0 < h) (ht : 0 ≤ t)
    (T : Finset R) (d : R → ℝ) (hd : ∀ q ∈ T, 0 ≤ d q)
    (wordSet : Finset W) (c : R → W → ℝ) (hc : ∀ q ∈ T, ∀ w ∈ wordSet, 0 ≤ c q w)
    (r : R → Bool × ZMod nt → ℝ) (hr : ∀ q ∈ T, ∀ j, 0 ≤ r q j)
    (u : W → Bool × ZMod nt → ℕ)
    (interior : Finset X) (a : R → W → X → ℂ)
    (U : R → W → X → Matrix (Fin (2*k+1) → Bool) (Fin (2*k+1) → Bool) ℂ) :
    0 ≤ ∑ q ∈ T, d q * ∑ w ∈ wordSet, (c q w * actualTwoSeamAverage nt M ω h t (r q) (u w)) *
      (∑ x ∈ interior, ∑ y ∈ interior, (a q w x * star (a q w y)) *
        Matrix.trace (sshCanonicalReflected k e (U q w x) (U q w y))).re := by
  apply Finset.sum_nonneg
  intro q hq
  apply mul_nonneg (hd q hq)
  apply Finset.sum_nonneg
  intro w hw
  apply mul_nonneg
  · exact mul_nonneg (hc q hq w hw)
      (actualTwoSeamAverage_nonneg nt M ω h t hM hω hh ht (r q) (hr q hq) (u w))
  · simp only [sshCanonicalTrace_pair]
    exact canonicalPairTrace_same_avg_nonneg e interior (a q w) (U q w)

end SSHPeierls

#print axioms SSHPeierls.canonicalPairTrace_eq
#print axioms SSHPeierls.sshCanonicalTrace_chargeGram
#print axioms SSHPeierls.halfTheta_ladder
#print axioms SSHPeierls.seamHop_reflected_ladders
#print axioms SSHPeierls.halfTheta_mul
#print axioms SSHPeierls.canonicalPairTrace_avg
#print axioms SSHPeierls.actualTwoSeamAverage_nonneg
#print axioms SSHPeierls.finite_original_spatial_seam_reflection_nonneg
