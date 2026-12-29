import ASEPActualPalmBallisticDriftFiberRealization
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualReferenceDriftSpeedBound (ρ:ℝ) (v:Fin 2→ℝ) (z:UnitTorus2):
    |actualReferenceFiberDrift ρ v z|≤driftSpeed ρ v:=by
  unfold actualReferenceFiberDrift driftSpeed
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum;intro j hj
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩)

def actualBallisticDriftBound (ρ:ℝ) (v:Fin 2→ℝ):ℝ:=max 1 (driftSpeed ρ v)
def actualBallisticTestSymbol (ρ α:ℝ) (v:Fin 2→ℝ) (z:UnitTorus2):ℝ:=
  (|actualReferenceFiberDrift ρ v z|/actualBallisticDriftBound ρ v)^(2*α)

theorem actualBallisticTestSymbol_measurable (ρ α:ℝ) (v:Fin 2→ℝ):
    Measurable (actualBallisticTestSymbol ρ α v):=by
  unfold actualBallisticTestSymbol
  exact ((actualReferenceFiberDrift_continuous ρ v).abs.measurable.div_const _).pow_const _

theorem actualBallisticTestSymbol_bound (ρ α:ℝ) (hα:0≤α) (v:Fin 2→ℝ) (z:UnitTorus2):
    0≤actualBallisticTestSymbol ρ α v z∧actualBallisticTestSymbol ρ α v z≤1:=by
  let s:=actualBallisticDriftBound ρ v
  have hs:0<s:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h:|actualReferenceFiberDrift ρ v z|≤s:=(actualReferenceDriftSpeedBound ρ v z).trans (le_max_right _ _)
  unfold actualBallisticTestSymbol
  exact ⟨Real.rpow_nonneg (by positivity) _,Real.rpow_le_one (by positivity) ((div_le_one hs).2 h) (by positivity)⟩

def actualBallisticTestCloud (n:ℕ) (hn:0<n) (lam t w α ρ:ℝ) (hlam:0<lam) (ht:1≤t) (hα:0≤α)
    (v:Fin 2→ℝ) (u:GlobalCloudL2):GlobalCloudL2:=
  let inv:=actualReferenceResolventInverse n lam (t/2) hlam (by positivity) u
  let p:=actualBallisticTestSymbol ρ α v
  let hp:=actualBallisticTestSymbol_measurable ρ α v
  let hb:=actualBallisticTestSymbol_bound ρ α hα v
  ((-(w^2*(actualBallisticDriftBound ρ v)^(2*α)):ℝ):ℂ) •
    actualPalmMergedOrdinaryDriftCloud ρ v (actualFixedCutoffLp n hn p hp hb inv)

theorem actualBallisticTestCloudFiber (n:ℕ) (hn:0<n) (lam t w α ρ:ℝ) (hlam:0<lam) (ht:1≤t) (hα:0≤α)
    (v:Fin 2→ℝ) (u:GlobalCloudL2):
    let inv:=actualReferenceResolventInverse n lam (t/2) hlam (by positivity) u
    let g:=fun z=>actualReferenceFiberOfSpectrum n hn inv (actualReferenceVecL2 inv) z
    let d:=actualReferenceFiberDrift ρ v
    let Ψ:=fun z=>w*|d z|^α
    ∀ᵐ z:UnitTorus2 ∂volume,∀ B:Finset Site,
      actualReferenceFiberOfSpectrum n hn (actualBallisticTestCloud n hn lam t w α ρ hlam ht hα v u) (actualReferenceVecL2 _) z B=
        -Complex.I*((d z*(Ψ z)^2:ℝ):ℂ)*g z B:=by
  intro inv g d Ψ
  let p:=actualBallisticTestSymbol ρ α v
  let hp:=actualBallisticTestSymbol_measurable ρ α v
  let hb:=actualBallisticTestSymbol_bound ρ α hα v
  let D:=actualBallisticDriftBound ρ v
  have hD:0<D:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let F:=actualFixedCutoffLp n hn p hp hb inv
  unfold actualBallisticTestCloud
  filter_upwards [actualReferenceFiberScale n hn ((-(w^2*D^(2*α)):ℝ):ℂ) (actualPalmMergedOrdinaryDriftCloud ρ v F),
    actualReferenceFiberMergedDrift n hn ρ v F,actualReferenceFiberBoundedMultiplier n hn p hp hb inv] with z hz1 hz2 hz3 B
  change actualReferenceFiberOfSpectrum n hn (↑((((-(w^2*D^(2*α)):ℝ):ℂ) • actualPalmMergedOrdinaryDriftCloud ρ v F):GlobalCloudL2):Finset Site→ℂ) _ z B=_
  rw [hz1 B,hz2 B,hz3 B]
  have hh:w^2*D^(2*α)*p z=(Ψ z)^2:=by
    unfold p actualBallisticTestSymbol Ψ
    change w^2*D^(2*α)*(|d z|/D)^(2*α)=(w*|d z|^α)^2
    rw [Real.div_rpow (abs_nonneg _) hD.le,mul_pow]
    have hpow:(|d z|^α)^2=|d z|^(2*α):=by
      rw [←Real.rpow_natCast,←Real.rpow_mul (abs_nonneg _)];congr 1;ring
    rw [hpow]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hD (2*α))]
  have hhc:=congrArg (fun x:ℝ=>(x:ℂ)) hh
  push_cast at hhc ⊢
  change -(↑w ^ 2 * ↑(D ^ (2 * α))) * (Complex.I * (d z:ℂ) * ((p z:ℂ) * g z B))=
    -Complex.I * ((d z:ℂ) * (Ψ z:ℂ)^2) * g z B
  linear_combination (-Complex.I*(d z:ℂ)*g z B)*hhc

#print axioms actualBallisticTestSymbol_measurable
#print axioms actualBallisticTestSymbol_bound
#print axioms actualBallisticTestCloudFiber
end
end ASEPTwoPin
