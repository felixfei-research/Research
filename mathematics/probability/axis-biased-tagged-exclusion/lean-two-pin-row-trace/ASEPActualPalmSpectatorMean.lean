import ASEPActualPalmPuncturedDivergence
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualBernoulliProductBasisMean {ι:Type*} [Fintype ι] (ρ s:ℝ)
    (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (m:ι→Bool):
    (∑a:ι→Bool,actualBernoulliProductWeight ρ a*actualBernoulliProductBasis ρ s m a)=
      if m=(fun _=>false) then 1 else 0:=by
  have h:=actualBernoulliProductBasis_orthonormal ρ s hs hχ m (fun _=>false)
  simpa [actualBernoulliProductBasis,actualBernoulliFactor] using h

theorem actualBernoulliSpectatorCoefficientMean {ι:Type*} [Fintype ι] (ρ s:ℝ)
    (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (c:(ι→Bool)→ℂ):
    (∑a:ι→Bool,(actualBernoulliProductWeight ρ a:ℂ)*
      (∑m:ι→Bool,c m*(actualBernoulliProductBasis ρ s m a:ℂ)))=c (fun _=>false):=by
  calc
    _=∑m:ι→Bool,c m*(∑a:ι→Bool,(actualBernoulliProductWeight ρ a:ℂ)*(actualBernoulliProductBasis ρ s m a:ℂ)):=by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro a _
      ring
    _=∑m:ι→Bool,c m*(if m=(fun _=>false) then 1 else 0):=by
      apply Finset.sum_congr rfl
      intro m _
      congr 1
      have h:=actualBernoulliProductBasisMean ρ s hs hχ m
      by_cases hm:m=(fun _=>false)
      · rw [if_pos hm] at h ⊢
        exact_mod_cast h
      · rw [if_neg hm] at h ⊢
        exact_mod_cast h
    _=_:=by simp

def actualBulkSpectatorDirectedMean {ι:Type*} [Fintype ι] (ρ s:ℝ) (c:(ι→Bool)→Fin 4→ℂ):ℂ:=
  ∑a:ι→Bool,(actualBernoulliProductWeight ρ a:ℂ)*
      actualBulkLocalDirectedMean ρ (actualBulkComplexBasisExpansion ρ s (actualSpectatorSlice ρ s c a))

theorem actualBulkSpectatorDirectedMeanExact {ι:Type*} [Fintype ι] (ρ s:ℝ)
    (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (c:(ι→Bool)→Fin 4→ℂ):
    actualBulkSpectatorDirectedMean ρ s c=(s:ℂ)*(c (fun _=>false) 2-c (fun _=>false) 1):=by
  unfold actualBulkSpectatorDirectedMean
  simp_rw [actualBulkLocalDirectedMeanExact ρ s hs hχ]
  calc
    _=(s:ℂ)*((∑a:ι→Bool,(actualBernoulliProductWeight ρ a:ℂ)*actualSpectatorSlice ρ s c a 2)-
      (∑a:ι→Bool,(actualBernoulliProductWeight ρ a:ℂ)*actualSpectatorSlice ρ s c a 1)):=by
      rw [←Finset.sum_sub_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl;intro a _;ring
    _=_:=by
      unfold actualSpectatorSlice
      rw [actualBernoulliSpectatorCoefficientMean ρ s hs hχ (fun m=>c m 2),
        actualBernoulliSpectatorCoefficientMean ρ s hs hχ (fun m=>c m 1)]

#print axioms actualBernoulliSpectatorCoefficientMean
#print axioms actualBulkSpectatorDirectedMeanExact
end
end ASEPTwoPin
