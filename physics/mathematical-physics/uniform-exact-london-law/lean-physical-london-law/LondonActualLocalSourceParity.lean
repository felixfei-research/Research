import LondonActualNeutralPairLocalC6
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 12000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- Rotation invariance gives genuine even parity of the physical local
L² ground state. -/
lemma london_atomic_rotation_even (u:LondonAtomicH1Graph μ)
    (hU:∀A:E≃ₗᵢ[ℝ] E,londonAtomicRotateGraph μ A u=u):
    ∀ᵐx:E ∂μ,u.1 (-x)=u.1 x:=by
  let A:E≃ₗᵢ[ℝ] E:=LinearIsometryEquiv.neg ℝ
  have H:=(london_atomic_rotate_graph_ae μ A u).1
  rw [hU A] at H
  filter_upwards [H] with x hx
  exact hx.symm

/-- The genuine localized dipole source belongs to the exact odd-odd
physical L² subspace, not just its projected response. -/
theorem actual_london_local_pair_source_odd (e:E)(u v:LondonAtomicH1Graph μ)
    (hU:∀A:E≃ₗᵢ[ℝ] E,londonAtomicRotateGraph μ A u=u)
    (hV:∀A:E≃ₗᵢ[ℝ] E,londonAtomicRotateGraph μ A v=v)
    (hD:MemLp (londonLocalPairDipoleSource μ e u v) 2 (μ.prod μ)):
    londonL2IsOddPair μ (hD.toLp (londonLocalPairDipoleSource μ e u v)):=by
  let F:=londonLocalPairDipoleSource μ e u v
  have hUF:∀ᵐp:E×E ∂μ.prod μ,u.1 (-p.1)=u.1 p.1:=
    (Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ)).ae (london_atomic_rotation_even μ u hU)
  have hVF:∀ᵐp:E×E ∂μ.prod μ,v.1 (-p.2)=v.1 p.2:=
    (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)).ae (london_atomic_rotation_even μ v hV)
  intro side
  rw [london_l2_flip_toLp]
  apply Lp.ext
  filter_upwards [(hD.comp_measurePreserving (london_pair_flip_preserving μ side)).coeFn_toLp,
    hD.coeFn_toLp,Lp.coeFn_neg (hD.toLp F),hUF,hVF] with p hp hq hN h1 h2
  rw [hp,hN,Pi.neg_apply,hq]
  cases side
  · change londonDipoleAngular e p.1 (-p.2)*u.1 p.1*v.1 (-p.2)= - (londonDipoleAngular e p.1 p.2*u.1 p.1*v.1 p.2)
    unfold londonDipoleAngular
    rw [inner_neg_right,inner_neg_right,h2]
    ring
  · change londonDipoleAngular e (-p.1) p.2*u.1 (-p.1)*v.1 p.2= - (londonDipoleAngular e p.1 p.2*u.1 p.1*v.1 p.2)
    unfold londonDipoleAngular
    rw [inner_neg_left,inner_neg_right,h1]
    ring

#print axioms actual_london_local_pair_source_odd
end
end LondonLower
