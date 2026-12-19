import IntrinsicCriticalClosedLeg
import Mathlib.Analysis.Normed.Group.FunctionSeries

open Set Filter Topology Function MeasureTheory AddCircle
open scoped ContDiff

noncomputable section
namespace VirasoroCritical
local instance : Fact (0<period) := ⟨by unfold period; positivity⟩
open VirasoroDistance (BaseLeg SmoothLift turn)

theorem physical_coefficient_lipschitz (k : ℤ) :
    LipschitzWith 1 (fun f : PeriodicProfile => fourierCoeff f k) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  have h : fourierCoeff f k-fourierCoeff g k = fourierCoeff (f-g : PeriodicProfile) k := by
    unfold fourierCoeff
    have hg (u : PeriodicProfile) :
        Integrable (fun x : PeriodicCircle => fourier (-k) x • u x) haarAddCircle :=
      ((fourier (-k)).continuous.smul u.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [←integral_sub (hg f) (hg g)]
    simp only [ContinuousMap.sub_apply,smul_sub]
  rw [dist_eq_norm,dist_eq_norm,h,NNReal.coe_one,one_mul]
  exact coefficient_norm_le_sup _ _

def criticalWeight (k : ℤ) : ℝ := (Real.sqrt (1+(k:ℝ)^2))^3

theorem critical_weight_majorizes (k : ℤ) :
    |(k:ℝ)|^3 ≤ criticalWeight k ∧ |(k:ℝ)| ≤ criticalWeight k := by
  have h₀ : 0≤1+(k:ℝ)^2 := by positivity
  have hh := Real.sq_sqrt h₀
  have hp := Real.sqrt_nonneg (1+(k:ℝ)^2)
  have h1 : 1≤Real.sqrt (1+(k:ℝ)^2) := by nlinarith [sq_nonneg (k:ℝ)]
  have hb : |(k:ℝ)|≤Real.sqrt (1+(k:ℝ)^2) := by nlinarith [sq_abs (k:ℝ),abs_nonneg (k:ℝ)]
  exact ⟨pow_le_pow_left₀ (abs_nonneg _) hb 3,hb.trans (by
    unfold criticalWeight
    nlinarith [mul_nonneg hp (show 0≤(Real.sqrt (1+(k:ℝ)^2))^2-1 by nlinarith)])⟩

theorem leg_fourier_uniform_majorant {p : BaseLeg} (P : ClosedPeriodicLeg p) :
    ∃ m : ℤ→ℝ, Summable m ∧ ∀ s : LegTimes p, ∀ k,
      criticalWeight k * ‖fourierCoeff (P.circ s) k‖^2≤m k := by
  letI : CompactSpace (LegTimes p) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨C,hC⟩ := (isCompact_univ.image P.circ_cont.norm).bddAbove
  obtain ⟨D,hD⟩ := (isCompact_univ.image P.dx.dx.dx.circ_cont.norm).bddAbove
  let m₁ := fun k : ℤ => if k=0 then C^2 else 0
  have hm₁ : Summable m₁ := summable_of_ne_finset_zero (s:={0}) (by
    intro k hk
    have hk' : k ≠ 0 := by simpa using hk
    simp [m₁,hk'])
  have hm₂ : Summable (fun k : ℤ => (|(k:ℝ)|^3)⁻¹) := by
    have h := (Real.summable_one_div_int_pow.mpr (by decide : 1 < (3:ℕ))).norm
    simpa only [Real.norm_eq_abs,one_div,abs_inv,abs_pow] using h
  refine ⟨fun k => m₁ k+8*D^2*(|(k:ℝ)|^3)⁻¹,hm₁.add (hm₂.mul_left _),fun s k=>?_⟩
  exact critical_three_jet_majorant _ _ _ _ (P.circ_dx s) (P.dx.circ_dx s) (P.dx.dx.circ_dx s)
    (hC ⟨s,mem_univ _,rfl⟩) (hD ⟨s,mem_univ _,rfl⟩) k

theorem closed_leg_weighted_energy_continuous {p : BaseLeg} (P : ClosedPeriodicLeg p)
    (w : ℤ→ℝ) (hw₀ : ∀ k, 0≤w k) (hw : ∀ k, w k≤criticalWeight k) :
    (∀ s : LegTimes p, Summable (fun k => w k*‖fourierCoeff (P.circ s) k‖^2)) ∧
    Continuous (fun s : LegTimes p => ∑' k, w k*‖fourierCoeff (P.circ s) k‖^2) := by
  obtain ⟨m,hm,hbound⟩ := leg_fourier_uniform_majorant P
  have hle (s : LegTimes p) (k : ℤ) : w k*‖fourierCoeff (P.circ s) k‖^2≤m k :=
    (mul_le_mul_of_nonneg_right (hw k) (sq_nonneg _)).trans (hbound s k)
  refine ⟨fun s => Summable.of_nonneg_of_le (fun k => mul_nonneg (hw₀ k) (sq_nonneg _)) (hle s) hm,?_⟩
  refine continuous_tsum (u := m) ?_ hm ?_
  · intro k
    exact continuous_const.mul (((physical_coefficient_lipschitz k).continuous.comp P.circ_cont).norm.pow 2)
  · intro k s
    simpa only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hw₀ k) (sq_nonneg _))] using hle s k

theorem closed_leg_original_energies {p : BaseLeg} (P : ClosedPeriodicLeg p) :
    (∀ s : LegTimes p, Summable (fun k : ℤ => criticalWeight k*‖fourierCoeff (P.circ s) k‖^2)) ∧
    (∀ s : LegTimes p, Summable (fun k : ℤ => |(k:ℝ)|^3*‖fourierCoeff (P.circ s) k‖^2)) ∧
    (∀ s : LegTimes p, Summable (fun k : ℤ => |(k:ℝ)| *‖fourierCoeff (P.circ s) k‖^2)) ∧
    Continuous (fun s : LegTimes p => fullCritical (P.circ s)) ∧
    Continuous (fun s : LegTimes p => homogeneousCritical (P.circ s)) ∧
    Continuous (fun s : LegTimes p => halfEnergy (P.circ s)) := by
  obtain ⟨h₁,c₁⟩ := closed_leg_weighted_energy_continuous P criticalWeight
    (fun k => pow_nonneg (Real.sqrt_nonneg _) _) (fun _=>le_rfl)
  obtain ⟨h₂,c₂⟩ := closed_leg_weighted_energy_continuous P (fun k=>|(k:ℝ)|^3)
    (fun _=>by positivity) (fun k=>(critical_weight_majorizes k).1)
  obtain ⟨h₃,c₃⟩ := closed_leg_weighted_energy_continuous P (fun k=>|(k:ℝ)|)
    (fun _=>abs_nonneg _) (fun k=>(critical_weight_majorizes k).2)
  exact ⟨h₁,h₂,h₃,Real.continuous_sqrt.comp c₁,Real.continuous_sqrt.comp c₂,c₃⟩

#print axioms closed_leg_original_energies
end VirasoroCritical
