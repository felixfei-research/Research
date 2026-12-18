import GinibreEdgeCoordinates
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open MeasureTheory Filter Set
open scoped ENNReal Topology Real SchwartzMap ComplexConjugate InnerProductSpace
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1600000

def edgeModelN (n : ℕ) : ℝ := (edgeWeight n)⁻¹
def edgeCenter (n : ℕ) : ℝ := edgeScale n * Real.sqrt 2
def edgeEnergy (n : ℕ) : ℝ := 2 * (edgeScale n)^2
def edgeRatio (n : ℕ) := (edgeScale n)⁻¹

lemma edgeModelN_pos (n : ℕ) : 0 < edgeModelN n := inv_pos.mpr (edgeWeight_pos n)
lemma edgeEnergy_pos (n : ℕ) : 0 < edgeEnergy n := mul_pos (by norm_num) (sq_pos_of_pos (edgeScale_pos n))

theorem edgePhysicalBasis_eq_old (n : ℕ) :
    edgePhysicalBasis n = bulkPhysicalBasis (edgeModelN n) (edgeModelN_pos n) (edgeCenter n) := by
  have he : edgeModelN n * edgeCenter n = edgeDen n * Real.sqrt 2 := by
    unfold edgeModelN edgeWeight edgeCenter edgeScale
    field_simp [(edgeDen_pos n).ne',(bulkN_pos n).ne']
  unfold edgePhysicalBasis bulkPhysicalBasis
  unfold edgeModelN at he
  simp only [he, edgeModelN, inv_inv]

def edgeProjector (n : ℕ) : BulkEnd :=
  bulkDefFiniteCutoff (edgeModelN n) (edgeModelN_pos n) (edgeCenter n) (bulkBandThreshold (edgeEnergy n))

def edgeLower (n : ℕ) : BulkEnd :=
  edgeRatio n • bulkFiniteLower (edgeModelN n) (edgeModelN_pos n) (edgeCenter n)
    (edgeEnergy n) (edgeEnergy_pos n)

def edgeRaise (n : ℕ) : BulkEnd :=
  edgeRatio n • bulkFiniteRaise (edgeModelN n) (edgeModelN_pos n) (edgeCenter n)
    (edgeEnergy n) (edgeEnergy_pos n)

lemma edgeRatio_energy (n : ℕ) : (edgeRatio n) * Real.sqrt (edgeEnergy n) = Real.sqrt 2 := by
  unfold edgeRatio edgeEnergy
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_sq (edgeScale_pos n).le]
  field_simp [(edgeScale_pos n).ne']

lemma edgeRatio_center (n : ℕ) : (edgeRatio n) * edgeCenter n = Real.sqrt 2 := by
  unfold edgeRatio edgeCenter
  field_simp [(edgeScale_pos n).ne']

lemma edgeRatio_weight (n : ℕ) : (edgeRatio n) * (edgeModelN n)⁻¹ = (edgeDen n)⁻¹ := by
  unfold edgeRatio edgeModelN edgeWeight edgeScale
  field_simp [(edgeDen_pos n).ne',(bulkN_pos n).ne']

lemma edgeRatio_tendsto : Tendsto edgeRatio atTop (𝓝 0) := by
  have hn : Tendsto bulkN atTop atTop := by
    unfold bulkN
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hs (n : ℕ) : edgeRatio n = (bulkN n)^(-(1/3:ℝ)) := by
    unfold edgeRatio edgeScale edgeDen
    rw [inv_div]
    have h := Real.rpow_sub (bulkN_pos n) (2/3:ℝ) 1
    rw [show -(1/3:ℝ)=(2/3:ℝ)-1 by norm_num]
    simpa only [Real.rpow_one] using h.symm
  rw [show edgeRatio = (fun n => (bulkN n)^(-(1/3:ℝ))) from funext hs]
  exact (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/3)).comp hn

lemma edgeInvDen_tendsto : Tendsto (fun n => (edgeDen n)⁻¹) atTop (𝓝 0) := by
  have hn : Tendsto bulkN atTop atTop := by
    unfold bulkN
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  unfold edgeDen
  simp_rw [← Real.rpow_neg (bulkN_pos _).le]
  exact (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2/3)).comp hn

lemma edgeRaise_bound (n : ℕ) (x : BulkL2) : ‖edgeRaise n x‖ ≤ Real.sqrt 2 * ‖x‖ := by
  unfold edgeRaise
  rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < edgeRatio n from inv_pos.mpr (edgeScale_pos n))]
  refine (mul_le_mul_of_nonneg_left (bulkFiniteRaise_bound _ _ _ _ _ _) (inv_pos.mpr (edgeScale_pos n)).le).trans_eq ?_
  change edgeRatio n * _ = _
  rw [← mul_assoc, edgeRatio_energy]

lemma edgeRaise_core (n : ℕ) (f : 𝓢(ℝ, ℂ)) :
    edgeRaise n (bulkSchwartzLp f) = edgeProjector n
      ((-(edgeRatio n)) • bulkSchwartzLp (bulkD f) +
        Real.sqrt 2 • bulkSchwartzLp f + (edgeDen n)⁻¹ • bulkSchwartzLp (bulkWeightX f)) := by
  have mapR (c : ℝ) (g : 𝓢(ℝ, ℂ)) : bulkSchwartzLp (c • g) = c • bulkSchwartzLp g := by
    have eq : c • g = (c:ℂ) • g := by ext x; simp [Complex.real_smul]
    rw [eq,map_smul,← IsScalarTower.algebraMap_smul ℂ]
    rfl
  unfold edgeRaise
  rw [ContinuousLinearMap.smul_apply,bulkFiniteRaise_core]
  change _ • edgeProjector n (bulkSchwartzLp (bulkRaiseCore _ _ f)) = _
  rw [← LinearMapClass.map_smul_of_tower]
  unfold bulkRaiseCore
  simp only [map_add,map_neg,mapR,smul_add,smul_neg,smul_smul,edgeRatio_center,edgeRatio_weight,neg_smul]

theorem edgeRaise_strong (P : BulkEnd) (hP : ∀ f, Tendsto (fun n => edgeProjector n f) atTop (𝓝 (P f)))
    (f : BulkL2) :
    Tendsto (fun n => edgeRaise n f) atTop (𝓝 (Real.sqrt 2 • P f)) := by
  refine bulk_strong_of_dense_uniform edgeRaise (Real.sqrt 2 • P) (Real.sqrt 2) (by positivity)
    edgeRaise_bound ?_ (range bulkSchwartzLp) bulkSchwartzLp_denseRange ?_ f
  · intro x
    rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_of_tendsto (hP x).norm (Eventually.of_forall
      (fun n => bulkDefFiniteCutoff_contracts _ _ _ _ _))) (by positivity)
  · rintro _ ⟨g,rfl⟩
    simp_rw [edgeRaise_core]
    have h1 := edgeRatio_tendsto.neg.smul (tendsto_const_nhds (x := bulkSchwartzLp (bulkD g)))
    have h2 := edgeInvDen_tendsto.smul (tendsto_const_nhds (x := bulkSchwartzLp (bulkWeightX g)))
    have hh : Tendsto (fun n => -(edgeRatio n) • bulkSchwartzLp (bulkD g) +
        Real.sqrt 2 • bulkSchwartzLp g + (edgeDen n)⁻¹ • bulkSchwartzLp (bulkWeightX g)) atTop
        (𝓝 (Real.sqrt 2 • bulkSchwartzLp g)) := by
      simpa using (h1.add (tendsto_const_nhds (x := Real.sqrt 2 • bulkSchwartzLp g))).add h2
    have hp := bulkStrongProjection_apply_moving edgeProjector P
      (fun n f => bulkDefFiniteCutoff_contracts _ _ _ _ _) hP _ _ hh
    have hc : P (Real.sqrt 2 • bulkSchwartzLp g) = Real.sqrt 2 • P (bulkSchwartzLp g) :=
      LinearMapClass.map_smul_of_tower P (Real.sqrt 2) (bulkSchwartzLp g)
    rw [hc] at hp
    exact hp

#print axioms edgeRaise_strong
end
end GinibreWall
