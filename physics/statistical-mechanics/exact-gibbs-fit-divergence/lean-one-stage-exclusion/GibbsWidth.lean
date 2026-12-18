import GibbsStageCoeff
open scoped BigOperators
open Filter Set MeasureTheory
namespace GibbsFit.Binary
def prefixBlock {k m : ℕ} (h : k ≤ m) (w : Block m) : Block k :=
  fun i => w (Fin.castLE (Nat.succ_le_succ h) i)
def liftBlock {k m : ℕ} (h : k ≤ m) (f : Block k → ℝ) (w : Block m) : ℝ :=
  f (prefixBlock h w)

theorem prefix_cut_identity {k m : ℕ} (h : k≤m) (x : Configuration) :
    prefixBlock h (cut (m+1) x) = cut (k+1) x := by rfl

theorem liftBlock_short {k m : ℕ} (h : k≤m) (f : Block k → ℝ) :
    ShortBlock k (liftBlock h f) := by
  intro b c hc
  unfold liftBlock
  congr 1
  funext i
  exact hc _ (by simp; omega)
theorem liftBlock_mean {k m : ℕ} (h : k≤m) (f : Block k → ℝ)
    (ν : Measure Configuration) [IsProbabilityMeasure ν] :
    mean (cylinderMass ν) (liftBlock h f) = mean (cylinderMass ν) f := by
  rw [mean_eq_stationary_expectation,mean_eq_stationary_expectation]
  rfl

def circleLengthEq (k d n : ℕ) : n+(k+d)+1=(n+d)+k+1 := by omega

theorem cyclicEnergy_liftBlock {k : ℕ} (d n : ℕ) (f : Block k→ℝ)
    (u : Fin (n+(k+d)+1)→Bool) :
    cyclicEnergy (liftBlock (show k≤k+d by omega) f) u =
      cyclicEnergy f (u ∘ finCongr (circleLengthEq k d n).symm) := by
  let e := finCongr (circleLengthEq k d n)
  unfold cyclicEnergy
  rw [← Equiv.sum_comp e _]
  apply Finset.sum_congr rfl
  intro i _
  unfold liftBlock prefixBlock cyclicWindow
  apply congrArg f
  funext j
  apply congrArg u
  apply Fin.ext
  dsimp [e,circleLengthEq]
  congr 1
  omega

theorem periodicLogPartition_liftBlock {k : ℕ} (d n : ℕ) (f : Block k→ℝ) :
    periodicLogPartition (liftBlock (show k≤k+d by omega) f) n =
      periodicLogPartition f (n+d) := by
  let e := finCongr (circleLengthEq k d n)
  let eq : (Fin (n+(k+d)+1)→Bool) ≃ (Fin ((n+d)+k+1)→Bool) :=
    Equiv.arrowCongr e (Equiv.refl _)
  unfold periodicLogPartition
  congr 1
  exact Fintype.sum_equiv eq _ _ (fun u => congrArg (fun a => Real.exp (-a)) (cyclicEnergy_liftBlock d n f u))

theorem exact_objective_liftBlock {k : ℕ} (d : ℕ) (f : Block k→ℝ)
    (ν : Measure Configuration) [IsProbabilityMeasure ν] (hν : MeasurePreserving shift ν ν) :
    exactBinaryObjective (cylinderMass ν) (cylinderMass_is_flow ν hν)
        (liftBlock (show k≤k+d by omega) f) =
      exactBinaryObjective (cylinderMass ν) (cylinderMass_is_flow ν hν) f := by
  let g := liftBlock (show k≤k+d by omega) f
  have Hbig := periodic_pressure_matches_actual_free _ (cylinderMass_is_flow ν hν) g
  have Hsmall := (periodic_pressure_matches_actual_free _ (cylinderMass_is_flow ν hν) f).comp
    (tendsto_add_atTop_nat d)
  apply tendsto_nhds_unique Hbig
  apply Tendsto.congr' _ Hsmall
  refine Eventually.of_forall (fun n => ?_)
  change periodicLogPartition f (n+d) / (((n+d)+k+1:ℕ):ℝ)-Real.log 2+mean (cylinderMass ν) f =
    periodicLogPartition g n / ((n+(k+d)+1:ℕ):ℝ)-Real.log 2+mean (cylinderMass ν) g
  rw [show g = liftBlock (show k≤k+d by omega) f by rfl, periodicLogPartition_liftBlock, liftBlock_mean]
  rw [circleLengthEq]
#print axioms exact_objective_liftBlock
end GibbsFit.Binary
