import NativeFockR95

/-! Smooth compact replacement for an exterior Coulomb field on a
collision-free core. On other particles' short balls the replacement
and its active electronic derivative are exactly the bare Coulomb
field times the state mass. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {ι:Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

def regularizedExteriorCoulomb (δ:ℝ)(z:PhysSpace):ℝ :=
  coulombPrefactor*(1-actualUnitCutoff (‖z‖^2/δ^2))*(‖z‖^2)⁻¹

theorem exterior_coulomb_C1 (δ:ℝ)(hδ:0<δ):ContDiff ℝ 1 (regularizedExteriorCoulomb δ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz:z=0
  · subst z
    have hEq:regularizedExteriorCoulomb δ =ᶠ[𝓝 (0:PhysSpace)] (fun _=>0) := by
      have hcont:Continuous (fun z:PhysSpace=>‖z‖^2/δ^2):=by fun_prop
      have hsmall:∀ᶠ z:PhysSpace in 𝓝 0,‖z‖^2/δ^2<cutoffA:=by
        exact hcont.continuousAt (gt_mem_nhds (by simp [cutoffA]))
      filter_upwards [hsmall] with z hz
      simp [regularizedExteriorCoulomb,actual_unit_cutoff_left _ hz.le]
    exact contDiffAt_const.congr_of_eventuallyEq hEq
  · unfold regularizedExteriorCoulomb
    have hN:ContDiffAt ℝ 1 (fun q:PhysSpace=>‖q‖^2) z:=(contDiff_norm_sq ℝ).contDiffAt
    have hχ:ContDiffAt ℝ 1 (fun q:PhysSpace=>actualUnitCutoff (‖q‖^2/δ^2)) z:=
      actual_unit_cutoff_contDiff.contDiffAt.comp z (hN.div_const _)
    exact (contDiffAt_const.mul (contDiffAt_const.sub hχ)).mul (hN.inv (pow_ne_zero _ (norm_ne_zero_iff.mpr hz)))

theorem exterior_coulomb_equals_bare (δ:ℝ)(hδ:0<δ)(z:PhysSpace)(hz:δ≤‖z‖):
    regularizedExteriorCoulomb δ z=physicalCoulombField 0 z := by
  have h:1≤‖z‖^2/δ^2:=(le_div_iff₀ (pow_pos hδ _)).2 (by simpa using pow_le_pow_left₀ hδ.le hz 2)
  unfold regularizedExteriorCoulomb physicalCoulombField
  rw [actual_unit_cutoff_right _ (by norm_num [cutoffB] at *;linarith)]
  simp [coulombPrefactor]

def fieldWindow (S:ℝ)(y:PhysSpace):ℝ := actualUnitCutoff (‖y‖^2/S^2)

theorem fieldWindow_C1 (S:ℝ):ContDiff ℝ 1 (fieldWindow S) :=
  actual_unit_cutoff_contDiff.comp ((contDiff_norm_sq ℝ).div_const _)

theorem fieldWindow_compact (S:ℝ)(hS:0<S):HasCompactSupport (fieldWindow S) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:PhysSpace) S)
  intro y hy
  by_contra hh
  have h:S<‖y‖:=lt_of_not_ge (show ¬‖y‖≤S from by simpa [mem_closedBall,dist_zero_right] using hh)
  have h':1≤‖y‖^2/S^2:=(le_div_iff₀ (pow_pos hS _)).2 (by simpa using pow_le_pow_left₀ hS.le h.le 2)
  exact hy (actual_unit_cutoff_right _ (by norm_num [cutoffB] at *;linarith))

theorem fieldWindow_one (S:ℝ)(hS:0<S)(y:PhysSpace)(hy:‖y‖≤S/4):
    fieldWindow S y=1 := by
  apply actual_unit_cutoff_left
  apply (div_le_iff₀ (pow_pos hS _)).2
  have h:=pow_le_pow_left₀ (norm_nonneg _) hy 2
  norm_num [cutoffA] at *
  nlinarith only [h]

def crossScalarTest (P:(ι→PhysSpace)→ℝ)(δ S:ℝ)(j:ι)(q:(ι→PhysSpace)×PhysSpace):ℝ :=
  P q.1*regularizedExteriorCoulomb δ (q.2-q.1 j)*fieldWindow S q.2

theorem cross_scalar_test_C1 (P:(ι→PhysSpace)→ℝ)(hP:ContDiff ℝ 1 P)
    (δ S:ℝ)(hδ:0<δ)(j:ι):ContDiff ℝ 1 (crossScalarTest P δ S j) := by
  unfold crossScalarTest
  exact ((hP.comp contDiff_fst).mul ((exterior_coulomb_C1 δ hδ).comp (by fun_prop))).mul ((fieldWindow_C1 S).comp contDiff_snd)

theorem cross_scalar_test_compact (P:(ι→PhysSpace)→ℝ)(hc:HasCompactSupport P)
    (δ S:ℝ)(hS:0<S)(j:ι):HasCompactSupport (crossScalarTest P δ S j) := by
  apply HasCompactSupport.of_support_subset_isCompact (hc.prod (fieldWindow_compact S hS))
  intro q hq
  constructor
  · apply subset_tsupport
    by_contra h
    have hz:P q.1=0:=by simpa [Function.mem_support] using h
    exact hq (by simp [crossScalarTest,hz])
  · apply subset_tsupport
    by_contra h
    have hz:fieldWindow S q.2=0:=by simpa [Function.mem_support] using h
    exact hq (by simp [crossScalarTest,hz])

theorem cross_scalar_test_electronic_derivative (P:(ι→PhysSpace)→ℝ)(hP:ContDiff ℝ 1 P)
    (δ S:ℝ)(hδ:0<δ)(i j:ι)(hij:i≠j)(X:ι→PhysSpace)(v y:PhysSpace):
    fderiv ℝ (crossScalarTest P δ S j) (X,y) (electronicDirection i v,0)=
      fderiv ℝ P X (electronicDirection i v)*regularizedExteriorCoulomb δ (y-X j)*fieldWindow S y := by
  let w:=electronicDirection i v
  have hw : w j=0:=by simp [w,electronicDirection,Function.update_of_ne hij.symm]
  have hd:HasDerivAt (fun t:ℝ=>(X+t•w,y)) (w,(0:PhysSpace)) 0:=by
    convert (((hasDerivAt_id (0:ℝ)).smul_const (w,(0:PhysSpace))).const_add (X,y)) using 1
    all_goals first | (funext t; simp) | simp
  have hF:HasFDerivAt (crossScalarTest P δ S j) (fderiv ℝ (crossScalarTest P δ S j) (X,y))
      (X+(0:ℝ)•w,y):=by
    simpa using ((cross_scalar_test_C1 P hP δ S hδ j).differentiable le_rfl (X,y)).hasFDerivAt
  have h1:=hF.comp_hasDerivAt 0 hd
  have hdP:HasDerivAt (fun t:ℝ=>X+t•w) w 0:=by simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add X
  have hFP:HasFDerivAt P (fderiv ℝ P X) (X+(0:ℝ)•w):=by simpa using (hP.differentiable le_rfl X).hasFDerivAt
  have h2:=((hFP.comp_hasDerivAt 0 hdP).mul_const (regularizedExteriorCoulomb δ (y-X j))).mul_const (fieldWindow S y)
  have he:(crossScalarTest P δ S j ∘ fun t:ℝ=>(X+t•w,y))=
      (fun t:ℝ=>(P ∘ fun t:ℝ=>X+t•w) t*regularizedExteriorCoulomb δ (y-X j)*fieldWindow S y):=by
    funext t
    simp [crossScalarTest,hw]
  rw [he] at h1
  exact h1.deriv.symm.trans h2.deriv

end NeutralFrohlichFock
