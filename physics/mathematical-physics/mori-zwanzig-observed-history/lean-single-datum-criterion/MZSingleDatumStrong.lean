import MZSingleDatumCommutation
import MZFilteredGeneratorGraphDraft

open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace MZResidue
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (U : ℝ → H →L[ℂ] H)
variable (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
variable (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
variable (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
variable (h0 : ∀ v,U 0 v=v)

include hU hc hu h0

def generatorLaplaceOne : H →L[ℂ] H := by
  let F := fun v : H => semigroupLaplace U 1 v
  have hI := laplace_integrable U hU hc (1:ℂ) (by norm_num)
  let L : H →ₗ[ℂ] H :=
    { toFun := F
      map_add' := fun x y => by
        dsimp [F,semigroupLaplace]
        simp only [map_add,smul_add]
        exact integral_add (hI x) (hI y)
      map_smul' := fun c v => by
        dsimp [F,semigroupLaplace]
        simp only [map_smul]
        simp_rw [smul_comm (Complex.exp _) c]
        exact integral_smul c _ }
  apply L.mkContinuous 1
  intro v
  change ‖F v‖ ≤ _
  have hh := semigroupLaplace_positive_energy U hU hc hu h0 (1:ℂ) (by norm_num) v
  have hN := (Complex.re_le_norm (inner ℂ (F v) v)).trans (norm_inner_le_norm (F v) v)
  simp only [Complex.one_re, one_mul] at hh ⊢
  change ‖F v‖ ^ 2 ≤ (inner ℂ (F v) v).re at hh
  by_contra! hr
  exact (not_lt_of_ge (hh.trans hN)) (by
    rw [pow_two]
    exact mul_lt_mul_of_pos_left hr ((norm_nonneg v).trans_lt hr))

theorem generatorLaplaceOne_apply (v : H) :
    generatorLaplaceOne U hU hc hu h0 v = semigroupLaplace U 1 v := rfl

theorem generatorLaplaceOne_injective :
    Function.Injective (generatorLaplaceOne U hU hc hu h0) := by
  intro x y hxy
  let v := x-y
  suffices v=0 by exact sub_eq_zero.mp this
  have hm : generatorLaplaceOne U hU hc hu h0 v = 0 := by
    dsimp only [v]
    rw [map_sub,hxy,sub_self]
  have hz : semigroupLaplace U 1 v=0 := hm
  have hd := actual_laplace_generator_pair U hU hc hu h0 (1:ℂ) (by norm_num) v
  rw [hz] at hd
  have hD : HasDerivWithinAt (fun _ : ℝ => (0:H)) (-v) (Ici 0) 0 := by
    simpa [InGeneratorGraph] using hd
  have hdif := uniqueDiffOn_Ici (0:ℝ) 0 (mem_Ici.mpr le_rfl)
  have he := hD.derivWithin hdif
  have hcst := (hasDerivWithinAt_const (0:ℝ) (Ici (0:ℝ)) (0:H)).derivWithin hdif
  exact neg_eq_zero.mp (he.symm.trans hcst)

#print axioms generatorLaplaceOne_injective
end MZResidue
