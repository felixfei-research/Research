import NativeFockR110

/-! Symmetric smooth cutoff removing every electronic collision.
The construction uses the actual already checked radial cutoff and
preserves both spatial-spin antisymmetry and phonon symmetry. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nontrivial ι]

def collisionFactor (δ:ℝ)(i j:ι)(X:ι→PhysSpace):ℝ :=
  if i=j then 1 else 1-actualUnitCutoff (‖X i-X j‖^2/δ^2)

def collisionCutoff (δ:ℝ)(X:ι→PhysSpace):ℝ :=
  ∏ i:ι,∏ j:ι,collisionFactor δ i j X

theorem collision_factor_C1 (δ:ℝ)(i j:ι):
    ContDiff ℝ 1 (collisionFactor δ i j) := by
  unfold collisionFactor
  split_ifs
  · exact contDiff_const
  · have h:ContDiff ℝ 1 (fun X:ι→PhysSpace=>X i-X j):=
      (contDiff_apply ℝ PhysSpace i).sub (contDiff_apply ℝ PhysSpace j)
    exact contDiff_const.sub (actual_unit_cutoff_contDiff.comp (((contDiff_norm_sq ℝ).comp h).div_const _))

theorem collision_cutoff_C1 (δ:ℝ):
    ContDiff ℝ 1 (collisionCutoff (ι:=ι) δ) := by
  unfold collisionCutoff
  exact contDiff_prod (fun i _=>contDiff_prod (fun j _=>collision_factor_C1 δ i j))

theorem collision_factor_bounds (δ:ℝ)(i j:ι)(X:ι→PhysSpace):
    0≤collisionFactor δ i j X∧collisionFactor δ i j X≤1 := by
  unfold collisionFactor
  split_ifs
  · norm_num
  · obtain ⟨h0,h1⟩:=actual_unit_cutoff_between (‖X i-X j‖^2/δ^2)
    constructor <;> linarith

theorem collision_cutoff_bounds (δ:ℝ)(X:ι→PhysSpace):
    0≤collisionCutoff δ X∧collisionCutoff δ X≤1 := by
  unfold collisionCutoff
  constructor
  · exact Finset.prod_nonneg (fun i _=>Finset.prod_nonneg (fun j _=>(collision_factor_bounds δ i j X).1))
  · exact Finset.prod_le_one (fun i _=>Finset.prod_nonneg (fun j _=>(collision_factor_bounds δ i j X).1))
      (fun i _=>Finset.prod_le_one (fun j _=>(collision_factor_bounds δ i j X).1)
        (fun j _=>(collision_factor_bounds δ i j X).2))

theorem collision_cutoff_zero (δ:ℝ)(X:ι→PhysSpace)(i j:ι)(hij:i≠j)
    (h:‖X i-X j‖^2/δ^2≤cutoffA):
    collisionCutoff δ X=0 := by
  unfold collisionCutoff
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simp [collisionFactor,hij,actual_unit_cutoff_left _ h]

theorem collision_cutoff_one (δ:ℝ)(X:ι→PhysSpace)
    (h:∀ i j:ι,i≠j→cutoffB≤‖X i-X j‖^2/δ^2):
    collisionCutoff δ X=1 := by
  unfold collisionCutoff
  refine Finset.prod_eq_one (fun i _=>Finset.prod_eq_one (fun j _=>?_))
  by_cases hEq:i=j
  · simp [collisionFactor,hEq]
  · simp [collisionFactor,hEq,actual_unit_cutoff_right _ (h i j hEq)]

theorem collision_cutoff_perm (δ:ℝ)(X:ι→PhysSpace)(e:Equiv.Perm ι):
    collisionCutoff δ (X∘e)=collisionCutoff δ X := by
  have h(i j:ι):collisionFactor δ i j (X∘e)=collisionFactor δ (e i) (e j) X:=by
    simp [collisionFactor,Function.comp_apply]
  unfold collisionCutoff
  simp_rw [h]
  calc
    _=∏ i:ι,∏ j:ι,collisionFactor δ (e i) j X:=by
      apply Finset.prod_congr rfl;intro i _
      exact Fintype.prod_equiv e (fun j=>collisionFactor δ (e i) (e j) X)
        (fun j=>collisionFactor δ (e i) j X) (fun _=>rfl)
    _=_:=Fintype.prod_equiv e _ _ (fun _=>rfl)

theorem collision_cutoff_near_noninjective (δ:ℝ)(hδ:0<δ)(X:ι→PhysSpace)
    (hx:¬Function.Injective X):
    ∀ᶠ Y in 𝓝 X,collisionCutoff δ Y=0 := by
  unfold Function.Injective at hx
  push_neg at hx
  obtain ⟨i,j,hij,hne⟩:=hx
  have hcont:Continuous (fun Y:ι→PhysSpace=>‖Y i-Y j‖^2/δ^2):=
    (((continuous_apply i).sub (continuous_apply j)).norm.pow 2).div_const _
  have hn:‖X i-X j‖^2/δ^2<cutoffA:=by rw [hij];norm_num [cutoffA]
  filter_upwards [hcont.continuousAt (gt_mem_nhds hn)] with Y hy
  exact collision_cutoff_zero δ Y i j hne hy.le

theorem collision_cutoff_eventually_one (X:ι→PhysSpace)(hx:Function.Injective X)
    (δ:ℕ→ℝ)(hδ:∀ n,0<δ n)(hlim:Tendsto δ atTop (𝓝 0)):
    ∀ᶠ n in atTop,collisionCutoff (δ n) X=1 := by
  have hpair(i j:ι):∀ᶠ n in atTop,i≠j→cutoffB<‖X i-X j‖^2/(δ n)^2:=by
    by_cases hij:i=j
    · simp [hij]
    have hR:0<‖X i-X j‖:=norm_pos_iff.mpr (sub_ne_zero.mpr (hx.ne hij))
    have hB:cutoffB≤1:=by norm_num [cutoffB]
    filter_upwards [hlim (gt_mem_nhds hR)] with n hn
    change δ n < ‖X i-X j‖ at hn
    intro _
    apply hB.trans_lt
    exact (lt_div_iff₀ (sq_pos_of_pos (hδ n))).mpr (by simpa using pow_lt_pow_left₀ hn (hδ n).le (by norm_num : (2:ℕ) ≠ 0))
  have hf:∀ᶠ n in atTop,∀ i j:ι,i≠j→cutoffB<‖X i-X j‖^2/(δ n)^2:=
    eventually_all.mpr (fun i=>eventually_all.mpr (fun j=>hpair i j))
  filter_upwards [hf] with n hn
  exact collision_cutoff_one _ X (fun i j hij=>(hn i j hij).le)

variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

def collisionCutSector {n:ℕ}(δ:ℝ)(F:(ι→PhysSpace)×Sector n→E)(p:(ι→PhysSpace)×Sector n):E :=
  collisionCutoff δ p.1•F p

theorem collision_cut_sector_C1 {n:ℕ}(δ:ℝ)(F:(ι→PhysSpace)×Sector n→E)
    (hF:ContDiff ℝ 1 F):ContDiff ℝ 1 (collisionCutSector δ F) :=
  ((collision_cutoff_C1 δ).comp contDiff_fst).smul hF

theorem collision_cut_sector_compact {n:ℕ}(δ:ℝ)(F:(ι→PhysSpace)×Sector n→E)
    (hc:HasCompactSupport F):HasCompactSupport (collisionCutSector δ F) := by
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro p hp
  by_contra H
  have h0:F p=0:=by by_contra hn;exact H (subset_tsupport _ hn)
  exact hp (by simp [collisionCutSector,h0])

theorem collision_cut_sector_bosonic {n:ℕ}(δ:ℝ)(F:(ι→PhysSpace)×Sector n→E)
    (hB:∀ X,Bosonic (fun z=>F (X,z)))(X:ι→PhysSpace):
    Bosonic (fun z=>collisionCutSector δ F (X,z)) := by
  intro z e
  unfold collisionCutSector
  simp only
  exact congrArg (fun v=>collisionCutoff δ X•v) (hB X z e)

theorem collision_cut_fock_collisionfree (δ:ℝ)(hδ:0<δ)(K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E):
    ∀ X∈tsupport (jointFockMass K (fun n=>collisionCutSector δ (ψ n))),Function.Injective X := by
  intro X hX
  by_contra hx
  have hN:=collision_cutoff_near_noninjective δ hδ X hx
  have hZ:∀ᶠ Y in 𝓝 X,jointFockMass K (fun n=>collisionCutSector δ (ψ n)) Y=0:=by
    filter_upwards [hN] with Y hY
    simp [jointFockMass,finiteFockEnergy,sectorEnergy,collisionCutSector,hY]
  exact (notMem_tsupport_iff_eventuallyEq.mpr hZ) hX

end NeutralFrohlichFock
