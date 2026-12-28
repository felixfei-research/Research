import ASEPActualBernoulliSpectatorParseval
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualSpectatorSlice {ι:Type*} [Fintype ι] (ρ s:ℝ) (c:(ι→Bool)→Fin 4→ℂ) (a:ι→Bool) (i:Fin 4):ℂ:=
  ∑m:ι→Bool,c m i*(actualBernoulliProductBasis ρ s m a:ℂ)

def actualBulkSpectatorForm {ι:Type*} [Fintype ι] (ρ s p q:ℝ) (c:(ι→Bool)→Fin 4→ℂ):ℝ:=
  ∑ a:ι→Bool,actualBernoulliProductWeight ρ a*((1/2:ℝ)*
    actualBulkLocalDirectedSquare ρ p q (actualBulkComplexBasisExpansion ρ s (actualSpectatorSlice ρ s c a)))

theorem actualBulkSpectatorFormExact {ι:Type*} [Fintype ι] (ρ s p q:ℝ)
    (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (c:(ι→Bool)→Fin 4→ℂ):
    actualBulkSpectatorForm ρ s p q c=(p+q)/4*(∑m:ι→Bool,2*‖c m 1-c m 2‖^2):=by
  unfold actualBulkSpectatorForm
  simp_rw [actualBulkLocalSymmetricCoefficientExact ρ s p q hs hχ]
  have hd (a:ι→Bool):actualSpectatorSlice ρ s c a 1-actualSpectatorSlice ρ s c a 2=
      ∑m:ι→Bool,(c m 1-c m 2)*(actualBernoulliProductBasis ρ s m a:ℂ):=by
    unfold actualSpectatorSlice
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl;intro m _;ring
  simp_rw [hd]
  calc
    _=((p+q)/4)*2*(∑a:ι→Bool,actualBernoulliProductWeight ρ a*
      ‖∑m:ι→Bool,(c m 1-c m 2)*(actualBernoulliProductBasis ρ s m a:ℂ)‖^2):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl;intro a _;ring
    _=_:=by
      rw [actualBernoulliComplexParseval ρ s hs hχ]
      rw [←Finset.mul_sum]
      ring

#print axioms actualBulkSpectatorFormExact
end
end ASEPTwoPin
