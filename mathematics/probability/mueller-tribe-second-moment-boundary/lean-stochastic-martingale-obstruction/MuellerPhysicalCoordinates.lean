import MuellerPairNonexistence
import MuellerTensorLimit
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace MuellerMartingale
noncomputable section
open MuellerPair

def relativePair {d : ℕ} (z : Euc d × Euc d) : Euc d × Euc d :=
  ((Real.sqrt 2)⁻¹ • (z.1 + z.2), (Real.sqrt 2)⁻¹ • (z.1 - z.2))

theorem relativePair_involution (d : ℕ) : Function.Involutive (relativePair (d:=d)) := by
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).ne'
  have hSq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hscale : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 = 1 := by
    field_simp
    linarith
  intro z
  rcases z with ⟨x,y⟩
  apply Prod.ext
  · change (Real.sqrt 2)⁻¹ • ((Real.sqrt 2)⁻¹ • (x+y) + (Real.sqrt 2)⁻¹ • (x-y)) = x
    rw [← smul_add, smul_smul, show x+y+(x-y) = (2:ℝ) • x by module,
      smul_smul,hscale,one_smul]
  · change (Real.sqrt 2)⁻¹ • ((Real.sqrt 2)⁻¹ • (x+y) - (Real.sqrt 2)⁻¹ • (x-y)) = y
    rw [← smul_sub, smul_smul, show x+y-(x-y) = (2:ℝ) • y by module,
      smul_smul,hscale,one_smul]

theorem relativePair_measurable (d : ℕ) : Measurable (relativePair (d:=d)) := by
  exact (measurable_const.smul (measurable_fst.add measurable_snd)).prodMk
    (measurable_const.smul (measurable_fst.sub measurable_snd))

def relativePairEquiv (d : ℕ) : Euc d × Euc d ≃ᵐ Euc d × Euc d where
  toEquiv := (relativePair_involution d).toPerm _
  measurable_toFun := relativePair_measurable d
  measurable_invFun := relativePair_measurable d

def physicalToNormal (d : ℕ) : Euc d × Euc d ≃ᵐ PairE (d:=d) :=
  (relativePairEquiv d).trans (pairCoordinate d).symm

theorem normalized_pair_coordinates {d : ℕ} (z : Euc d × Euc d) :
    pairCoordinate d (physicalToNormal d z) = relativePair z := by
  exact (pairCoordinate d).apply_symm_apply _

def physicalSingular {d : ℕ} (p κ : ℝ) (z : Euc d × Euc d) : ℝ≥0∞ :=
  if z.1 = z.2 then ⊤ else ENNReal.ofReal (κ^2*‖z.1-z.2‖^(-p))

theorem physical_singular_coordinate_readout {d : ℕ} (p κ : ℝ) (z : Euc d × Euc d) :
    actualPairSingular p κ (physicalToNormal d z) = physicalSingular p κ z := by
  have hS := Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)
  have hI := inv_pos.2 hS
  unfold actualPairSingular physicalSingular
  rw [normalized_pair_coordinates]
  change (if (Real.sqrt 2)⁻¹ • (z.1-z.2) = 0 then ⊤ else ENNReal.ofReal
    (pairPotential p κ ((Real.sqrt 2)⁻¹ • (z.1-z.2)))) = _
  simp only [smul_eq_zero_iff_right hI.ne',sub_eq_zero]
  split
  · rfl
  · congr 1
    unfold pairPotential
    rw [norm_smul,Real.norm_of_nonneg hI.le,Real.mul_rpow hI.le (norm_nonneg _),
      Real.inv_rpow hS.le, ← Real.rpow_neg hS.le, neg_neg,Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    have hpow : (1/2 : ℝ)*p = p/2 := by ring
    rw [hpow]
    have hN : (2:ℝ)^(p/2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    field_simp

theorem physical_singular_pushforward {d : ℕ} (p κ : ℝ) (ν : Measure (Euc d × Euc d)) :
    (ν.withDensity (physicalSingular p κ)).map (physicalToNormal d) =
      (ν.map (physicalToNormal d)).withDensity (actualPairSingular p κ) := by
  apply Measure.ext
  intro K hK
  let e := physicalToNormal d
  have he : Measurable e := e.measurable
  have hA := actualPairSingular_measurable (d:=d) p κ
  change (ν.withDensity (physicalSingular p κ)).map e K =
    ((ν.map e).withDensity (actualPairSingular p κ)) K
  rw [Measure.map_apply he hK, withDensity_apply _ (he hK), withDensity_apply _ hK,
    ← lintegral_indicator (he hK), ← lintegral_indicator hK, lintegral_map (hA.indicator hK) he]
  apply lintegral_congr
  intro z
  by_cases hz : e z ∈ K
  · have hz' : z ∈ e ⁻¹' K := hz
    rw [Set.indicator_of_mem hz', Set.indicator_of_mem hz]
    exact (physical_singular_coordinate_readout p κ z).symm
  · have hz' : z ∉ e ⁻¹' K := hz
    rw [Set.indicator_of_notMem hz',Set.indicator_of_notMem hz]

#print axioms physical_singular_pushforward
#print axioms physical_singular_coordinate_readout
end
end MuellerMartingale
