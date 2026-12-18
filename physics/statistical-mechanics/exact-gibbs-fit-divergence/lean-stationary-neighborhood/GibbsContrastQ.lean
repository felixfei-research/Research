import GibbsUniformStage
open scoped BigOperators
open Filter Set MeasureTheory
namespace GibbsFit.Binary
variable {k : ℕ}
local notation "S" => @src k
local notation "T" => @dst k
local notation "A" => Block k → ℝ

theorem AbsInteraction.circle_norm_bound {N : ℕ} [NeZero N] (D : AbsInteraction)
    (u : Fin N → Bool) : |D.circle u| ≤ (N:ℝ)*D.normB := by
  unfold AbsInteraction.circle AbsInteraction.normB
  let f (j : ℕ) := orbitCircleEnergy (D.term j) u
  have h (j : ℕ) : |f j| ≤ (N:ℝ)*(D.term j).normB :=
    (one_orbit_circle_bound (D.term j) u).trans
      (mul_le_mul_of_nonneg_left (D.term j).cap_le_normB (Nat.cast_nonneg _))
  have hs : Summable (fun j => |f j|) :=
    Summable.of_nonneg_of_le (fun j => abs_nonneg _) h (D.summable_norm.mul_left _)
  have hn : Summable (fun j => ‖f j‖) := by simpa only [Real.norm_eq_abs] using hs
  have hnorm := norm_tsum_le_tsum_norm hn
  simp only [Real.norm_eq_abs] at hnorm
  rw [← tsum_mul_left]
  exact hnorm.trans (hs.tsum_le_tsum h (D.summable_norm.mul_left _))

theorem circle_mean_bound_of_representative (f : A) (D : AbsInteraction) (c : ℝ)
    (h : ∀ (ν : MeasureTheory.Measure Configuration) [MeasureTheory.IsProbabilityMeasure ν],
      MeasureTheory.MeasurePreserving shift ν ν →
      (∫ x, (blockInteraction f).density x ∂ν) - (∫ x,D.density x ∂ν) = c)
    (n : ℕ) (u : Fin (n+k+1)→Bool) :
    |cyclicEnergy f u / ((n+k+1:ℕ):ℝ) - c| ≤ D.normB := by
  have hh := h (periodicLaw u) (periodicLaw_stationary u)
  rw [periodicLaw_expectation,periodicLaw_expectation,blockInteraction_circle] at hh
  have he : cyclicEnergy f u / ((n+k+1:ℕ):ℝ)-c =
      D.circle u / ((n+k+1:ℕ):ℝ) := by linarith
  have hp : (0:ℝ)<((n+k+1:ℕ):ℝ) := by positivity
  rw [he,abs_div,abs_of_pos hp,(div_le_iff₀ hp)]
  rw [mul_comm]
  exact D.circle_norm_bound u

theorem openEnergy_attains_both_mean_sides (q : A) (hq : Flow S T q) (f : A) (n : ℕ) :
    (∃ u : Fin (n+k+1)→Bool, openEnergy f u ≤ ((n+1:ℕ):ℝ)*mean q f) ∧
    (∃ u : Fin (n+k+1)→Bool, ((n+1:ℕ):ℝ)*mean q f ≤ openEnergy f u) := by
  have hl (g : A) : ∃ u : Fin (n+k+1)→Bool, openEnergy g u ≤ ((n+1:ℕ):ℝ)*mean q g := by
    obtain ⟨v,w,hw⟩ := exists_literal_walk_of_at_most_mean_energy S T g (source_surjective k) q hq (n+1)
    let P : Path S T (n+1) := ⟨w.sequence S T,w.sequence_path S T⟩
    refine ⟨pathToWord P,?_⟩
    unfold openEnergy
    rw [word_path_inv]
    exact (Walk.energy_sequence S T g w).symm.le.trans hw
  refine ⟨hl f,?_⟩
  obtain ⟨u,hu⟩ := hl (-f)
  refine ⟨u,?_⟩
  have hmean : mean q (-f)= -mean q f := by
    unfold mean
    simp [Pi.neg_apply, mul_neg,Finset.sum_neg_distrib]
  have hopen : openEnergy (-f) u= -openEnergy f u := by
    unfold openEnergy
    simp [Pi.neg_apply,Finset.sum_neg_distrib]
  rw [hmean,hopen,mul_neg] at hu
  linarith

theorem flow_mean_bound_of_abs_representative (q : A) (hq : Flow S T q) (f : A)
    (D : AbsInteraction) (c : ℝ)
    (h : ∀ (ν : MeasureTheory.Measure Configuration) [MeasureTheory.IsProbabilityMeasure ν],
      MeasureTheory.MeasurePreserving shift ν ν →
      (∫ x, (blockInteraction f).density x ∂ν) - (∫ x,D.density x ∂ν) = c) :
    |mean q f-c| ≤ D.normB := by
  have hb (n : ℕ) : (c-D.normB)*((n+k+1:ℕ):ℝ) ≤
      ((n+1:ℕ):ℝ)*mean q f +(k:ℝ)*‖f‖ ∧
      ((n+1:ℕ):ℝ)*mean q f ≤ (c+D.normB)*((n+k+1:ℕ):ℝ) +(k:ℝ)*‖f‖ := by
    constructor
    · obtain ⟨u,hu⟩ := (openEnergy_attains_both_mean_sides q hq f n).1
      have hcir := (abs_le.mp (circle_mean_bound_of_representative f D c h n u)).1
      have hn : (0:ℝ)<((n+k+1:ℕ):ℝ) := by positivity
      have hh : (c-D.normB)*((n+k+1:ℕ):ℝ) ≤ cyclicEnergy f u :=
        (le_div_iff₀ hn).mp (by linarith)
      linarith [(abs_le.mp (periodic_open_energy_error f u)).2]
    · obtain ⟨u,hu⟩ := (openEnergy_attains_both_mean_sides q hq f n).2
      have hcir := (abs_le.mp (circle_mean_bound_of_representative f D c h n u)).2
      have hn : (0:ℝ)<((n+k+1:ℕ):ℝ) := by positivity
      have hh : cyclicEnergy f u ≤ (c+D.normB)*((n+k+1:ℕ):ℝ) :=
        (div_le_iff₀ hn).mp (by linarith)
      linarith [(abs_le.mp (periodic_open_energy_error f u)).1]
  apply abs_le.mpr
  constructor
  · let C := (k:ℝ)*‖f‖ - (c-D.normB)*(k:ℝ)
    have hC : Tendsto (fun n : ℕ => C / ((n+1:ℕ):ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hl : c-D.normB ≤ mean q f+0 := by
      apply ge_of_tendsto (tendsto_const_nhds.add hC)
      exact Eventually.of_forall (fun n => by
        have hn : (0:ℝ)<((n+1:ℕ):ℝ) := by positivity
        have hz := (hb n).1
        -- Multiply the desired inequality by the positive number of open windows.
        have h' : c-D.normB ≤ mean q f+C/((n+1:ℕ):ℝ) := by
          apply (mul_le_mul_iff_of_pos_right hn).mp
          have hh : (c-D.normB)*((n+1:ℕ):ℝ) ≤ (mean q f+C/((n+1:ℕ):ℝ))*((n+1:ℕ):ℝ) := by
            rw [add_mul,div_mul_cancel₀ _ hn.ne']
            dsimp only [C]
            push_cast at hz ⊢
            linarith
          exact hh
        exact h')
    linarith
  · let C := (k:ℝ)*‖f‖ + (c+D.normB)*(k:ℝ)
    have hC : Tendsto (fun n : ℕ => C / ((n+1:ℕ):ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hl : mean q f ≤ c+D.normB+0 := by
      apply ge_of_tendsto (tendsto_const_nhds.add hC)
      exact Eventually.of_forall (fun n => by
        have hn : (0:ℝ)<((n+1:ℕ):ℝ) := by positivity
        have hz := (hb n).2
        have hh : mean q f*((n+1:ℕ):ℝ) ≤ ((c+D.normB)+C/((n+1:ℕ):ℝ))*((n+1:ℕ):ℝ) := by
          rw [add_mul,div_mul_cancel₀ _ hn.ne']
          dsimp only [C]
          push_cast at hz ⊢
          linarith
        exact (mul_le_mul_iff_of_pos_right hn).mp hh)
    linarith

theorem contrast_le_physical_quotient (r : A) (hr : Flow S T r) (f : A) :
    contrast S T r f ≤ 2*quotientNorm (blockInteraction f) := by
  have hb (D : AbsInteraction) (hD : PhysicallyEquivalent (blockInteraction f) D) :
      contrast S T r f ≤ 2*D.normB := by
    obtain ⟨c,h⟩ := hD
    unfold contrast
    apply csSup_le
    · exact ⟨0,r,hr,(sub_self _).symm⟩
    · rintro _ ⟨p,hp,rfl⟩
      have h₁ := (abs_le.mp (flow_mean_bound_of_abs_representative r hr f D c h)).2
      have h₂ := (abs_le.mp (flow_mean_bound_of_abs_representative p hp f D c h)).1
      linarith
  have hl : contrast S T r f / 2 ≤ quotientNorm (blockInteraction f) := by
    unfold quotientNorm
    apply le_csInf
    · exact ⟨(blockInteraction f).normB,blockInteraction f,⟨0,fun _ _ _ => sub_self _⟩,rfl⟩
    · rintro _ ⟨D,h,rfl⟩
      linarith [hb D h]
  linarith
#print axioms contrast_le_physical_quotient
end GibbsFit.Binary
