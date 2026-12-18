import GibbsOrbit
import Mathlib.Data.ZMod.Basic
open scoped BigOperators
open Set Filter MeasureTheory
namespace GibbsFit.Binary
structure AbsInteraction where
  term : ℕ → OrbitTerm
  summable_norm : Summable (fun j => (term j).normB)
noncomputable def AbsInteraction.normB (D : AbsInteraction) : ℝ := ∑' j, (D.term j).normB
theorem OrbitTerm.normB_nonneg (d : OrbitTerm) : 0 ≤ d.normB :=
  mul_nonneg (Nat.cast_nonneg _) d.cap_nonneg
theorem OrbitTerm.cap_le_normB (d : OrbitTerm) : d.cap ≤ d.normB := by
  have hcard : (1:ℝ) ≤ (d.supp.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr d.nonempty
  simpa [OrbitTerm.normB] using mul_le_mul_of_nonneg_right hcard d.cap_nonneg

noncomputable def AbsInteraction.circle {N : ℕ} [NeZero N] (D : AbsInteraction) (u : Fin N → Bool) : ℝ :=
  ∑' j, orbitCircleEnergy (D.term j) u

theorem AbsInteraction.summable_circle {N : ℕ} [NeZero N] (D : AbsInteraction)
    (u : Fin N → Bool) : Summable (fun j => orbitCircleEnergy (D.term j) u) := by
  apply Summable.of_norm_bounded (g:=fun j => (N:ℝ)*(D.term j).normB) (D.summable_norm.mul_left _)
  intro j
  rw [Real.norm_eq_abs]
  exact (one_orbit_circle_bound (D.term j) u).trans
    (mul_le_mul_of_nonneg_left (D.term j).cap_le_normB (Nat.cast_nonneg _))

theorem AbsInteraction.circle_flip {N : ℕ} [NeZero N] (D : AbsInteraction)
    (u : Fin N → Bool) (z : Fin N) :
    |D.circle (flip z u)-D.circle u| ≤ 2*D.normB := by
  unfold AbsInteraction.circle AbsInteraction.normB
  have h := (D.summable_circle (flip z u)).sub (D.summable_circle u)
  have habs : Summable (fun j => |orbitCircleEnergy (D.term j) (flip z u) -
      orbitCircleEnergy (D.term j) u|) := by
    apply Summable.of_nonneg_of_le (fun j => abs_nonneg _) (fun j => one_orbit_circle_flip (D.term j) u z)
    exact D.summable_norm.mul_left _
  rw [← (D.summable_circle (flip z u)).tsum_sub (D.summable_circle u), ← tsum_mul_left]
  have hn : |∑' j, (orbitCircleEnergy (D.term j) (flip z u) - orbitCircleEnergy (D.term j) u)| ≤
      ∑' j, |orbitCircleEnergy (D.term j) (flip z u) - orbitCircleEnergy (D.term j) u| := by
    let g : ℕ → ℝ := fun j => orbitCircleEnergy (D.term j) (flip z u) - orbitCircleEnergy (D.term j) u
    have hnorm : Summable (fun j => ‖g j‖) := by simpa only [Real.norm_eq_abs,g] using habs
    simpa only [Real.norm_eq_abs,g] using norm_tsum_le_tsum_norm hnorm
  refine hn.trans ?_
  exact habs.tsum_le_tsum (fun j => one_orbit_circle_flip (D.term j) u z) (D.summable_norm.mul_left _)

def orbitLocal (d : OrbitTerm) (u : Configuration) : ℝ :=
  d.value (fun j => u (j.val:ℤ))
noncomputable def AbsInteraction.density (D : AbsInteraction) (u : Configuration) : ℝ :=
  ∑' j, orbitLocal (D.term j) u
theorem AbsInteraction.summable_density (D : AbsInteraction) (u : Configuration) :
    Summable (fun j => orbitLocal (D.term j) u) := by
  apply Summable.of_norm_bounded (g:=fun j => (D.term j).normB) D.summable_norm
  intro j
  rw [Real.norm_eq_abs]
  exact ((D.term j).le_cap _).trans (D.term j).cap_le_normB

def cyclicEmbedding {N : ℕ} [NeZero N] (u : Fin N → Bool) (i : Fin N) : Configuration :=
  fun j => u ((ZMod.finEquiv N).symm ((ZMod.finEquiv N) i + (j:ZMod N)))
theorem cyclicEmbedding_measurable {N : ℕ} [NeZero N] (u : Fin N → Bool) :
    Measurable (cyclicEmbedding u) :=
  measurable_pi_iff.mpr (fun i => Measurable.of_discrete)

theorem orbitLocal_cyclic {N : ℕ} [NeZero N]
    (d : OrbitTerm) (u : Fin N → Bool) (i : Fin N) :
    orbitLocal d (cyclicEmbedding u i) = d.value (sampleOrbit d u i) := by
  unfold orbitLocal cyclicEmbedding sampleOrbit
  congr 1
  funext j
  rw [Int.cast_natCast,Fin.ofNat_eq_cast]
  apply congrArg u
  apply (ZMod.finEquiv N).injective
  rw [RingEquiv.apply_symm_apply,map_add]
  congr 1
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

theorem AbsInteraction.density_sum_is_circle {N : ℕ} [NeZero N]
    (D : AbsInteraction) (u : Fin N → Bool) :
    (∑ i, D.density (cyclicEmbedding u i)) = D.circle u := by
  classical
  unfold AbsInteraction.density AbsInteraction.circle
  rw [← Summable.tsum_finsetSum (fun i (_:i ∈ Finset.univ) => D.summable_density (cyclicEmbedding u i))]
  congr 1
  funext j
  simp_rw [orbitLocal_cyclic,orbitCircleEnergy]
end GibbsFit.Binary
