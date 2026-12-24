import EHZOriginalConvexBodyMinkowskiGauge
import EHZLagrangianGaugeReconstruction
import EHZGenuineLagrangianReductionPolarCommutes

/-!
The complete two literal Lagrangian-reduction identities of the
original EHZ proof, from the actual centrally symmetric convex body
and its actual Minkowski gauge. This does not claim the capacity
monotonicity or the planar area-product theorem.
-/

noncomputable section
open Set
open LinearMap (BilinForm)
open scoped Pointwise

namespace EHZQuarterTurn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The positive dilates of the actual reduced set are detected by genuine
fiber lifts of the ambient gauge. Both the base vector and the lift scale
in their own submodules. No quotient minimizer is assumed. -/
private theorem mem_pos_smul_lagrangianReducedBody_iff
    (g : E → ℝ) (X : Set E)
    (hUnit : {x : E | g x ≤ 1} = X)
    (hHom : ∀ (r : ℝ) (x : E), g (r • x) = |r| * g x)
    (W F : Submodule ℝ E) (V : Submodule ℝ F)
    (w : W) (a : ℝ) (ha : 0 < a) :
    w ∈ a • lagrangianReducedBody W V X ↔
      ∃ v : V, g ((w : E) + (((v : F) : E))) ≤ a := by
  rw [mem_smul_set_iff_inv_smul_mem₀ ha.ne']
  change (∃ v : V, ((a⁻¹ • w : W) : E) + (((v : F) : E)) ∈ X) ↔
    ∃ v : V, g ((w : E) + (((v : F) : E))) ≤ a
  constructor
  · rintro ⟨v, hv⟩
    have hX : a⁻¹ • (w : E) + (((v : F) : E)) ∈ X := hv
    have hMem : a⁻¹ • (w : E) + (((v : F) : E)) ∈ {x : E | g x ≤ 1} := by
      rw [hUnit]
      exact hX
    have hLow : g (a⁻¹ • (w : E) + (((v : F) : E))) ≤ 1 := hMem
    refine ⟨a • v, ?_⟩
    change g ((w : E) + a • (((v : F) : E))) ≤ a
    have hScale : a • (a⁻¹ • (w : E) + (((v : F) : E))) =
        (w : E) + a • (((v : F) : E)) := by
      rw [smul_add, smul_inv_smul₀ ha.ne']
    rw [← hScale, hHom, abs_of_pos ha]
    exact mul_le_of_le_one_right ha.le hLow
  · rintro ⟨v, hv⟩
    refine ⟨a⁻¹ • v, ?_⟩
    change a⁻¹ • (w : E) + a⁻¹ • (((v : F) : E)) ∈ X
    rw [← smul_add, ← hUnit]
    change g (a⁻¹ • ((w : E) + (((v : F) : E)))) ≤ 1
    rw [hHom, abs_of_pos (inv_pos.mpr ha)]
    calc
      a⁻¹ * g ((w : E) + (((v : F) : E))) ≤ a⁻¹ * a :=
        mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr ha.le)
      _ = 1 := inv_mul_cancel₀ ha.ne'

/-- The literal Mathlib Minkowski gauge of the genuine reduced set equals
the infimum of the ambient fiber gauges. The positive-radius infimum
can be approximated by adding ε to each nonnegative fiber value,
so this step does not require an infimum over lifts to be attained. -/
private theorem gauge_lagrangianReducedBody_eq_infimal
    (g : E → ℝ) (X : Set E)
    (hUnit : {x : E | g x ≤ 1} = X)
    (hNN : ∀ x : E, 0 ≤ g x)
    (hHom : ∀ (r : ℝ) (x : E), g (r • x) = |r| * g x)
    (W F : Submodule ℝ E) (V : Submodule ℝ F) (w : W) :
    gauge (lagrangianReducedBody W V X) w = lagrangianReducedGauge g V (w : E) := by
  let f (v : V) : ℝ := g ((w : E) + (((v : F) : E)))
  let T : Set ℝ := Set.range f
  let A : Set ℝ := {a : ℝ | 0 < a ∧ w ∈ a • lagrangianReducedBody W V X}
  change sInf A = sInf T
  have hTest (a : ℝ) (ha : 0 < a) :
      w ∈ a • lagrangianReducedBody W V X ↔ ∃ v : V, f v ≤ a :=
    mem_pos_smul_lagrangianReducedBody_iff g X hUnit hHom W F V w a ha
  have hTne : T.Nonempty := ⟨f 0, 0, rfl⟩
  have hTb : BddBelow T := by
    refine ⟨0, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact hNN _
  have hAb : BddBelow A := by
    refine ⟨0, ?_⟩
    intro a ha
    change 0 < a ∧ w ∈ a • lagrangianReducedBody W V X at ha
    exact ha.1.le
  have hRad (v : V) (ε : ℝ) (hε : 0 < ε) : f v + ε ∈ A := by
    have hpos : 0 < f v + ε := add_pos_of_nonneg_of_pos (hNN _) hε
    exact ⟨hpos, (hTest _ hpos).mpr ⟨v, le_add_of_nonneg_right hε.le⟩⟩
  have hAne : A.Nonempty := ⟨_, hRad (0 : V) 1 zero_lt_one⟩
  apply le_antisymm
  · refine le_csInf hTne ?_
    rintro _ ⟨v, rfl⟩
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    exact csInf_le hAb (hRad v ε hε)
  · refine le_csInf hAne ?_
    intro a ha
    change 0 < a ∧ w ∈ a • lagrangianReducedBody W V X at ha
    obtain ⟨v, hv⟩ := (hTest a ha.1).mp ha.2
    have hvT : f v ∈ T := ⟨v, rfl⟩
    exact (csInf_le hTb hvT).trans hv


/-- Equation (2.1) is the literal set-level polarity identity. Equation
(2.2) recovers the actual ambient Minkowski gauge as the supremum of the
literal Minkowski gauges of the genuine reduced sets. The supremum
over Lagrangian choices for each base point is attained. -/
theorem actualConvexBody_lagrangian_reduction_polarity_and_reconstruction
    (K : ConvexBody E) (hZero : (0 : E) ∈ interior (K : Set E))
    (hSym : ∀ x : E, x ∈ (K : Set E) → -x ∈ (K : Set E))
    (B : BilinForm ℝ E) (hAlt : B.IsAlt) (hB : B.Nondegenerate) (W : Submodule ℝ E)
    (hF : (B.restrict (B.orthogonal W)).Nondegenerate) :
    (∀ V : Submodule ℝ (B.orthogonal W),
      V = (B.restrict (B.orthogonal W)).orthogonal V →
      lagrangianReducedBody W V (gaugeSymplecticPolar B (K : Set E)) =
        gaugeSymplecticPolar (B.restrict W) (lagrangianReducedBody W V (K : Set E))) ∧
    (∀ w : W,
      let values : Set ℝ :=
        {z : ℝ | ∃ V : Submodule ℝ (B.orthogonal W),
          V = (B.restrict (B.orthogonal W)).orthogonal V ∧
          z = gauge (lagrangianReducedBody W V (K : Set E)) w}
      gauge (K : Set E) (w : E) = sSup values ∧
        IsGreatest values (gauge (K : Set E) (w : E))) := by
  obtain ⟨hCont, hNN, hDef, hHom, hSub, hUnit⟩ :=
    actualConvexBody_minkowskiGauge_and_unit_set K hZero hSym
  constructor
  · intro V hV
    rw [← hUnit]
    exact symplectic_polar_reduction_commutes_of_gauge_unit_body B hAlt hB
      (gauge (K : Set E)) hNN hDef hHom hSub W V hV
  · intro w
    let values : Set ℝ :=
      {z : ℝ | ∃ V : Submodule ℝ (B.orthogonal W),
        V = (B.restrict (B.orthogonal W)).orthogonal V ∧
        z = gauge (lagrangianReducedBody W V (K : Set E)) w}
    change gauge (K : Set E) (w : E) = sSup values ∧
      IsGreatest values (gauge (K : Set E) (w : E))
    have hGauge (V : Submodule ℝ (B.orthogonal W)) :
        gauge (lagrangianReducedBody W V (K : Set E)) w =
          lagrangianReducedGauge (gauge (K : Set E)) V (w : E) :=
      gauge_lagrangianReducedBody_eq_infimal (gauge (K : Set E)) (K : Set E)
        hUnit hNN hHom W (B.orthogonal W) V w
    have hMax : IsGreatest values (gauge (K : Set E) (w : E)) := by
      unfold values
      simp_rw [hGauge]
      exact gauge_reconstruction_over_lagrangian_reductions B hAlt
        (B.orthogonal W) hF (gauge (K : Set E)) hNN hHom hSub (w : E)
    exact ⟨hMax.csSup_eq.symm, hMax⟩

end EHZQuarterTurn

#print axioms EHZQuarterTurn.actualConvexBody_lagrangian_reduction_polarity_and_reconstruction
