import GarrigueComplexAlternatingGraph
import GarrigueOriginalRealPotential

set_option maxHeartbeats 2000000
noncomputable section
open scoped ENNReal BigOperators
open MeasureTheory Filter Set Topology
namespace GarrigueFull
open LiebFiniteSpinSewing
variable {N d:ℕ}
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "I" => (Fin (N+1)×Fin (d+1))
local notation "L" => Lp ℂ 2 (volume:Measure X)
local notation "W" => WithLp 2 (L × PiLp 2 (fun _:I=>L))

def complexFermionClass {Ω:Set X} (z:complexFermionGraph Ω) : ActualH1Ambient N d ℂ :=
  complexGraphClass z.val

def complexFermionJetMap (Ω:Set X) (i:I) : complexFermionGraph Ω→L[ℂ] L :=
  (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℂ L (I→L)).comp
    (complexGraphHilbertEquiv.toContinuousLinearMap.comp
      ((complexH1HilbertSubspace Ω).subtypeL.comp (complexFermionGraph Ω).subtypeL)))

theorem complexFermionClass_H1 {Ω:Set X} (z:complexFermionGraph Ω) :
    complexFermionClass z∈actualH1ZeroSet Ω := complexGraphClass_mem z.val

theorem complexFermionGraph_norm_square {Ω:Set X} (z:complexFermionGraph Ω) :
    ‖z‖^2=‖complexFermionValueMap Ω z‖^2+∑ i:I,‖complexFermionJetMap Ω i z‖^2 := by
  change ‖(z.val.val:W)‖^2=‖(z.val.val:W).1‖^2+∑ i:I,‖(z.val.val:W).2 i‖^2
  have h := WithLp.prod_norm_eq_of_L2 (z.val.val:W)
  rw [h,Real.sq_sqrt (by positivity),PiLp.norm_sq_eq_of_L2]

theorem complexFermionGraph_norm_square_integral {Ω:Set X} (z:complexFermionGraph Ω) :
    ‖z‖^2=(∫ x,‖complexFermionValueMap Ω z x‖^2)+
      ∑ i:I,∫ x,‖complexFermionJetMap Ω i z x‖^2 := by
  rw [complexFermionGraph_norm_square (N:=N) (d:=d) z]
  rw [actual_complex_L2_norm_square_integral (N:=N) (d:=d) (K:=ℂ) (complexFermionValueMap Ω z)]
  congr 1
  exact Finset.sum_congr rfl fun i _=>actual_complex_L2_norm_square_integral (N:=N) (d:=d) (K:=ℂ) (complexFermionJetMap Ω i z)

theorem complexFermionGraph_weighted_bound {Ω:Set X} (z:complexFermionGraph Ω)
    {D:ℝ≥0∞} (hD:D≠⊤) :
    graphSquaredBound D (complexFermionClass z)≤(1+D)*‖z‖ₑ^(2:ℝ) := by
  have hT : ‖z‖ₑ^(2:ℝ)=‖complexFermionValueMap Ω z‖ₑ^(2:ℝ)+
      ∑ i:I,‖complexFermionJetMap Ω i z‖ₑ^(2:ℝ) := by
    have h := congrArg ENNReal.ofReal (complexFermionGraph_norm_square (N:=N) (d:=d) z)
    rw [ENNReal.ofReal_add (sq_nonneg _) (Finset.sum_nonneg fun _ _=>sq_nonneg _),
      ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)] at h
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm] at h
    simpa only [ENNReal.rpow_ofNat] using h
  change ‖complexFermionValueMap Ω z‖ₑ^(2:ℝ)+D*(∑ i:I,‖complexFermionJetMap Ω i z‖ₑ^(2:ℝ))≤_
  rw [hT]
  calc
    _ ≤ (‖complexFermionValueMap Ω z‖ₑ^(2:ℝ)+D*(∑ i:I,‖complexFermionJetMap Ω i z‖ₑ^(2:ℝ)))+
        (∑ i:I,‖complexFermionJetMap Ω i z‖ₑ^(2:ℝ))+D*‖complexFermionValueMap Ω z‖ₑ^(2:ℝ) :=
      le_self_add.trans le_self_add
    _ = _ := by ring

#print axioms complexFermionClass_H1
#print axioms complexFermionGraph_norm_square
#print axioms complexFermionGraph_norm_square_integral
#print axioms complexFermionGraph_weighted_bound
end GarrigueFull
