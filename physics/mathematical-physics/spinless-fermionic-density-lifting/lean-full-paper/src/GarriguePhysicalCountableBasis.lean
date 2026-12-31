import Mathlib.MeasureTheory.Measure.SeparableMeasure
import GarrigueCanonicalColumnsCompactness
import GarrigueEuclideanGraphMap

noncomputable section
open scoped InnerProductSpace ENNReal
open MeasureTheory Set
namespace GarrigueFull
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
variable {ι:Type*}

theorem orthonormal_countable (b:ι→H) (hb:Orthonormal ℂ b) : Countable ι := by
  let S (i:ι) := Metric.ball (b i) (1/2:ℝ)
  have hD : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    have hi' : dist x (b i)<1/2 := hi
    have hj' : dist x (b j)<1/2 := hj
    have hL : dist (b i) (b j)<1 := by
      linarith [dist_triangle (b i) x (b j),dist_comm (b i) x]
    have hN : (dist (b i) (b j))^2=2 := by
      rw [dist_eq_norm,norm_sub_sq (𝕜:=ℂ),hb.norm_eq_one,hb.norm_eq_one,hb.inner_eq_zero hij]
      norm_num
    nlinarith only [hL,hN,dist_nonneg (x:=b i) (y:=b j),sq_nonneg (dist (b i) (b j)-1)]
  exact hD.countable_of_isOpen_disjoint (fun _=>Metric.isOpen_ball)
    (fun i=>⟨b i,Metric.mem_ball_self (by norm_num)⟩)

theorem physical_euclidean_L2_countableBasis (N d:ℕ) :
    ∃ s:Set (Lp ℂ 2 (volume:Measure (FermionicCompactness.PhysicalConfig d N))),
      ∃ b:HilbertBasis s ℂ (Lp ℂ 2 (volume:Measure (FermionicCompactness.PhysicalConfig d N))), Countable s := by
  letI : Fact ((2:ℝ≥0∞)≠⊤) := ⟨by norm_num⟩
  let L := Lp ℂ 2 (volume:Measure (FermionicCompactness.PhysicalConfig d N))
  letI : SecondCountableTopology L := MeasureTheory.Lp.SecondCountableTopology
  obtain ⟨s,b,_⟩:=exists_hilbertBasis ℂ L
  exact ⟨s,b,orthonormal_countable b b.orthonormal⟩

#print axioms orthonormal_countable
#print axioms physical_euclidean_L2_countableBasis
end GarrigueFull
