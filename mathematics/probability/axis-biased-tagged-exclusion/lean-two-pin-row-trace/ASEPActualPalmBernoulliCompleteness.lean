import ASEPActualPalmCylinderStationarity
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualBernoulliFactorComplete (ρ s:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ))
    (a b:Bool): (∑m:Bool,actualBulkBernoulliWeight ρ a*actualBernoulliFactor ρ s m a*
      actualBernoulliFactor ρ s m b)=if a=b then 1 else 0:=by
  cases a <;> cases b <;> simp [actualBulkBernoulliWeight,actualBernoulliFactor,actualBulkCentered,actualBulkOccupancy] <;>
    field_simp <;> rw [hχ] <;> ring

theorem actualBernoulliProductBasisComplete {ι:Type*} [Fintype ι] (ρ s:ℝ)
    (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (a b:ι→Bool):
    (∑m:ι→Bool,actualBernoulliProductWeight ρ a*actualBernoulliProductBasis ρ s m a*
      actualBernoulliProductBasis ρ s m b)=if a=b then 1 else 0:=by
  unfold actualBernoulliProductWeight actualBernoulliProductBasis
  simp_rw [←Finset.prod_mul_distrib]
  rw [←Fintype.prod_sum (f:=fun i:ι=>fun m:Bool=>actualBulkBernoulliWeight ρ (a i)*actualBernoulliFactor ρ s m (a i)*actualBernoulliFactor ρ s m (b i))]
  simp_rw [actualBernoulliFactorComplete ρ s hs hχ]
  by_cases h:a=b
  · subst b;simp
  · rw [if_neg h]
    have hz:∃i,a i≠b i:=by
      by_contra! hh;exact h (funext hh)
    obtain ⟨i,hi⟩:=hz
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

def actualBernoulliCoefficient {ι:Type*} [Fintype ι] (ρ s:ℝ) (f:(ι→Bool)→ℂ) (m:ι→Bool):ℂ:=
  ∑a:ι→Bool,f a*(actualBernoulliProductWeight ρ a:ℂ)*(actualBernoulliProductBasis ρ s m a:ℂ)

theorem actualBernoulliBasisReconstruct {ι:Type*} [Fintype ι] (ρ s:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ))
    (f:(ι→Bool)→ℂ) (b:ι→Bool):
    (∑m:ι→Bool,actualBernoulliCoefficient ρ s f m*(actualBernoulliProductBasis ρ s m b:ℂ))=f b:=by
  unfold actualBernoulliCoefficient
  calc
    _=∑a:ι→Bool,f a*(∑m:ι→Bool,(actualBernoulliProductWeight ρ a:ℂ)*(actualBernoulliProductBasis ρ s m a:ℂ)*(actualBernoulliProductBasis ρ s m b:ℂ)):=by
      simp_rw [Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl;intro a _
      apply Finset.sum_congr rfl;intro m _;ring
    _=∑a:ι→Bool,f a*(if a=b then 1 else 0):=by
      apply Finset.sum_congr rfl;intro a _
      congr 1
      have h:=actualBernoulliProductBasisComplete ρ s hs hχ a b
      by_cases hab:a=b
      · rw [if_pos hab] at h ⊢
        exact_mod_cast h
      · rw [if_neg hab] at h ⊢
        exact_mod_cast h
    _=_:=by simp

#print axioms actualBernoulliProductBasisComplete
#print axioms actualBernoulliBasisReconstruct
end
end ASEPTwoPin
