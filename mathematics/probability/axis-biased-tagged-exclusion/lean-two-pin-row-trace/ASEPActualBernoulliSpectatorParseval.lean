import ASEPActualBulkLocalSymmetricEnergy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 2000000

def actualBernoulliFactor (ρ s:ℝ) (m a:Bool):ℝ:=if m then actualBulkCentered ρ s a else 1

theorem actualBernoulliFactor_orthonormal (ρ s:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (m k:Bool):
    (∑a:Bool,actualBulkBernoulliWeight ρ a*actualBernoulliFactor ρ s m a*actualBernoulliFactor ρ s k a)=
      if m=k then 1 else 0:=by
  cases m <;> cases k <;>
    simp [actualBernoulliFactor,actualBulkCentered,actualBulkOccupancy,actualBulkBernoulliWeight] <;>
    field_simp <;> nlinarith

def actualBernoulliProductWeight {ι:Type*} [Fintype ι] (ρ:ℝ) (a:ι→Bool):ℝ:=
  ∏i,actualBulkBernoulliWeight ρ (a i)

def actualBernoulliProductBasis {ι:Type*} [Fintype ι] (ρ s:ℝ) (m a:ι→Bool):ℝ:=
  ∏i,actualBernoulliFactor ρ s (m i) (a i)

theorem actualBernoulliProductBasis_orthonormal {ι:Type*} [Fintype ι] (ρ s:ℝ)
    (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (m k:ι→Bool):
    (∑a:ι→Bool,actualBernoulliProductWeight ρ a*actualBernoulliProductBasis ρ s m a*
      actualBernoulliProductBasis ρ s k a)=if m=k then 1 else 0:=by
  unfold actualBernoulliProductWeight actualBernoulliProductBasis
  simp_rw [←Finset.prod_mul_distrib]
  rw [←Fintype.prod_sum (f:=fun i:ι=>fun a:Bool=>actualBulkBernoulliWeight ρ a*actualBernoulliFactor ρ s (m i) a*actualBernoulliFactor ρ s (k i) a)]
  simp_rw [actualBernoulliFactor_orthonormal ρ s hs hχ]
  by_cases h:m=k
  · subst k;simp
  · rw [if_neg h]
    have hz:∃i,m i≠k i:=by
      by_contra! hh;exact h (funext hh)
    obtain ⟨i,hi⟩:=hz
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem actualBernoulliRealParseval {ι:Type*} [Fintype ι] (ρ s:ℝ)
    (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (c:(ι→Bool)→ℝ):
    (∑a:ι→Bool,actualBernoulliProductWeight ρ a*
      (∑m:ι→Bool,c m*actualBernoulliProductBasis ρ s m a)^2)=∑m:ι→Bool,(c m)^2:=by
  calc
    _=∑ a:ι→Bool,∑m:ι→Bool,∑k:ι→Bool,
      c m*c k*(actualBernoulliProductWeight ρ a*actualBernoulliProductBasis ρ s m a*actualBernoulliProductBasis ρ s k a):=by
        apply Finset.sum_congr rfl;intro a _
        rw [pow_two,Finset.sum_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl;intro m _
        rw [Finset.mul_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl;intro k _
        ring
    _=∑ m:ι→Bool,∑k:ι→Bool,c m*c k*(∑a:ι→Bool,
      actualBernoulliProductWeight ρ a*actualBernoulliProductBasis ρ s m a*actualBernoulliProductBasis ρ s k a):=by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl;intro m _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl;intro k _
        rw [Finset.mul_sum]
    _=_:=by
      simp_rw [actualBernoulliProductBasis_orthonormal ρ s hs hχ]
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.sum_eq_single m]
      · simp [pow_two]
      · intro k _ hk;simp [Ne.symm hk]
      · simp

theorem actualBernoulliComplexParseval {ι:Type*} [Fintype ι] (ρ s:ℝ)
    (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (c:(ι→Bool)→ℂ):
    (∑a:ι→Bool,actualBernoulliProductWeight ρ a*
      ‖∑m:ι→Bool,c m*(actualBernoulliProductBasis ρ s m a:ℂ)‖^2)=∑m:ι→Bool,‖c m‖^2:=by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,zero_add,add_zero,←pow_two,mul_add,Finset.sum_add_distrib]
  rw [actualBernoulliRealParseval ρ s hs hχ,actualBernoulliRealParseval ρ s hs hχ]

#print axioms actualBernoulliProductBasis_orthonormal
#print axioms actualBernoulliComplexParseval
end
end ASEPTwoPin
