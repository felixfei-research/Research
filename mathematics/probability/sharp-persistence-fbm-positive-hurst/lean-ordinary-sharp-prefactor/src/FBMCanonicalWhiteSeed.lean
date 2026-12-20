import FBMNormalSeries
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
Canonical probability space and countable Hilbert basis for the
actual ordinary-fBM white channels. This discharges the generic
NormalSeed, HilbertBasis, and countably generated directed-limit
parameters at the final reference-process theorem.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Topology BigOperators

namespace PositiveHurstFBM

private instance whiteTime_separable : SeparableSpace WhiteTime := by
  change SeparableSpace (Lp ℝ 2 (volume : Measure ℝ))
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : SecondCountableTopology (Lp ℝ 2 (volume : Measure ℝ)) :=
    MeasureTheory.Lp.SecondCountableTopology
  exact TopologicalSpace.SecondCountableTopology.to_separableSpace

private def whiteDenseAtom (kn : Channel × ℕ) : WhiteChannels :=
  lp.single 2 kn.1 (denseSeq WhiteTime kn.2)

private def whiteDenseSums : AddSubmonoid WhiteChannels where
  carrier := Set.range (fun l : List (Channel × ℕ) ↦ (l.map whiteDenseAtom).sum)
  zero_mem' := ⟨[],rfl⟩
  add_mem' := by
    rintro x y ⟨a,rfl⟩ ⟨b,rfl⟩
    refine ⟨a++b,?_⟩
    change ((a++b).map whiteDenseAtom).sum = (a.map whiteDenseAtom).sum + (b.map whiteDenseAtom).sum
    rw [List.map_append,List.sum_append]

theorem whiteChannels_separable : SeparableSpace WhiteChannels := by
  let A := whiteDenseSums
  let B := A.topologicalClosure
  have hA : (A : Set WhiteChannels).Countable := countable_range _
  refine ⟨(A : Set WhiteChannels),hA,?_⟩
  have hSingle (i : Channel) (x : WhiteTime) : lp.single 2 i x ∈ B := by
    let F : WhiteTime → WhiteChannels := lp.single (E := fun _ : Channel ↦ WhiteTime) 2 i
    have hC : IsClosed (F ⁻¹' closure (A : Set WhiteChannels)) :=
      isClosed_closure.preimage (lp.isometry_single (p := 2) (E := fun _ : Channel ↦ WhiteTime) i).continuous
    have hAtom (n : ℕ) : F (denseSeq WhiteTime n) ∈ closure (A : Set WhiteChannels) := by
      apply subset_closure
      refine ⟨[(i,n)],?_⟩
      change ([whiteDenseAtom (i,n)] : List WhiteChannels).sum = F (denseSeq WhiteTime n)
      simp [whiteDenseAtom,F]
    exact isClosed_property (denseRange_denseSeq WhiteTime) hC hAtom x
  intro x
  have hLim : Tendsto (fun s : Finset Channel ↦ ∑ i ∈ s, lp.single 2 i (x i))
      atTop (𝓝 x) := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x
  exact isClosed_closure.mem_of_tendsto hLim
    (Eventually.of_forall fun s ↦ B.sum_mem fun i _ ↦ hSingle i (x i))

private theorem countable_orthonormal_white {J : Type*} (u : J → WhiteChannels)
    (hu : Orthonormal ℝ u) : Countable J := by
  classical
  letI : SeparableSpace WhiteChannels := whiteChannels_separable
  have hNear (i : J) : ∃ n : ℕ, dist (u i) (denseSeq WhiteChannels n) < 1/2 := by
    have hMem : u i ∈ closure (Set.range (denseSeq WhiteChannels)) :=
      denseRange_denseSeq WhiteChannels (u i)
    obtain ⟨_,⟨n,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp hMem (1/2) (by norm_num)
    exact ⟨n,hd⟩
  choose f hf using hNear
  apply Function.Injective.countable (f := f)
  intro i j hij
  by_contra hne
  have hUpper : dist (u i) (u j) < 1 := by
    have hji : dist (denseSeq WhiteChannels (f i)) (u j) < 1/2 := by
      rw [hij,dist_comm]
      exact hf j
    exact (dist_triangle (u i) (denseSeq WhiteChannels (f i)) (u j)).trans_lt
      (by linarith [hf i,hji])
  have hGram := (orthonormal_iff_ite.mp hu) i j
  rw [if_neg hne] at hGram
  have hGram' : ⟪u i,-u j⟫_ℝ = 0 := by rw [inner_neg_right,hGram,neg_zero]
  have hSq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (u i) (-u j) hGram'
  rw [norm_neg,hu.norm_eq_one i,hu.norm_eq_one j,← sub_eq_add_neg,← dist_eq_norm] at hSq
  have hLt := (sq_lt_sq₀ (dist_nonneg : 0 ≤ dist (u i) (u j)) (zero_le_one : (0 : ℝ) ≤ 1)).2 hUpper
  linarith

def canonicalWhiteIndex : Set WhiteChannels :=
  Classical.choose (exists_hilbertBasis ℝ WhiteChannels)

def canonicalWhiteBasis : HilbertBasis canonicalWhiteIndex ℝ WhiteChannels :=
  Classical.choose (Classical.choose_spec (exists_hilbertBasis ℝ WhiteChannels))

instance canonicalWhiteIndex_countable : Countable canonicalWhiteIndex :=
  countable_orthonormal_white canonicalWhiteBasis canonicalWhiteBasis.orthonormal

def canonicalWhiteMeasure : Measure (canonicalWhiteIndex → ℝ) :=
  Measure.infinitePi (fun _ : canonicalWhiteIndex ↦ gaussianReal 0 1)

instance canonicalWhiteMeasure_probability : IsProbabilityMeasure canonicalWhiteMeasure := by
  unfold canonicalWhiteMeasure
  infer_instance

def canonicalWhiteSeed : NormalSeed (I := canonicalWhiteIndex) canonicalWhiteMeasure where
  Z i := Function.eval i
  measurable_Z i := measurable_pi_apply i
  indep_Z := by
    change iIndepFun (fun (i : canonicalWhiteIndex) (ω : canonicalWhiteIndex → ℝ) ↦ id (ω i))
      (Measure.infinitePi (fun _ : canonicalWhiteIndex ↦ gaussianReal 0 1))
    exact iIndepFun_infinitePi (fun _ ↦ measurable_id)
  law_Z i := (measurePreserving_eval_infinitePi (fun _ : canonicalWhiteIndex ↦ gaussianReal 0 1) i).map_eq

#print axioms whiteChannels_separable
#print axioms canonicalWhiteIndex_countable
#print axioms canonicalWhiteSeed

end PositiveHurstFBM
