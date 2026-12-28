import ASEPActualCutoffReferenceConvergence
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 800000

theorem actualCutoffFiniteGapSupport (χ1 χ2:ℝ→ℝ) (A:ℝ) (_hA:0<A)
    (hstop:∀t≥A,χ2 t=0) (γ c C R:ℝ) (hγ:0<γ) (hc:0<c) (hC:0<C) (hR:0<R):
    ∃N:ℕ,∃δ:ℝ,0<δ∧∀ n:ℕ,∀ z:UnitTorus2,0<n→
      actualCutoffTorusSymbol χ1 χ2 γ c C R n z≠0→n<N∧δ<physicalMomentumRadius z:=by
  obtain ⟨N,hN⟩:=exists_nat_gt ((Real.exp (A*R))^(1/γ))
  let δ:=C*Real.exp (-c*Real.exp (A*R))
  refine ⟨N,δ,mul_pos hC (Real.exp_pos _),?_⟩
  intro n z hn hnz
  have hz:physicalMomentumRadius z≠0:=by
    intro hz;exact hnz (by simp [actualCutoffTorusSymbol,hn.ne',hz])
  have hzpos:0<physicalMomentumRadius z:=lt_of_le_of_ne (by unfold physicalMomentumRadius; positivity) (Ne.symm hz)
  let b:=actualCutoffDegreeScale γ (Real.log (C/physicalMomentumRadius z)/c) n
  have hb0:0<b:=(Real.rpow_pos_of_pos (by positivity) γ).trans_le (le_max_left _ _)
  have h2:χ2 (Real.log (1+b)/R)≠0:=by
    intro h
    apply hnz
    simp [actualCutoffTorusSymbol,hn.ne',hz,actualDoubleLogCutoff,actualCutoffSecondArgument,←show b=actualCutoffDegreeScale γ (Real.log (C/physicalMomentumRadius z)/c) n by rfl,h]
  have hlt:Real.log (1+b)/R<A:=lt_of_not_ge (fun h=>h2 (hstop _ h))
  have hlog:Real.log (1+b)<A*R:=(div_lt_iff₀ hR).mp hlt
  have hexp:1+b<Real.exp (A*R):=(Real.log_lt_iff_lt_exp (by positivity)).mp hlog
  have hbexp:b<Real.exp (A*R):=by linarith
  have hnexp:((n:ℝ)+1)^γ<Real.exp (A*R):=(le_max_left _ _).trans_lt hbexp
  have hroot:((n:ℝ)+1)<(Real.exp (A*R))^(1/γ):=by
    have h:=Real.rpow_lt_rpow (by positivity : 0≤((n:ℝ)+1)^γ) hnexp (by positivity:0<1/γ)
    rw [←Real.rpow_mul (by positivity:0≤(n:ℝ)+1),mul_one_div_cancel hγ.ne',Real.rpow_one] at h
    exact h
  have hnN:(n:ℝ)<N:=by linarith
  have hL:Real.log (C/physicalMomentumRadius z)/c<Real.exp (A*R):=(le_max_right _ _).trans_lt hbexp
  have hl:Real.log (C/physicalMomentumRadius z)<c*Real.exp (A*R):=by
    simpa [mul_comm] using (div_lt_iff₀ hc).mp hL
  have hq:C/physicalMomentumRadius z<Real.exp (c*Real.exp (A*R)):=(Real.log_lt_iff_lt_exp (div_pos hC hzpos)).mp hl
  have hq':C<Real.exp (c*Real.exp (A*R))*physicalMomentumRadius z:=(div_lt_iff₀ hzpos).mp hq
  refine ⟨by exact_mod_cast hnN,?_⟩
  unfold δ
  rw [show -c*Real.exp (A*R)=-(c*Real.exp (A*R)) by ring,Real.exp_neg]
  calc
    _=C/Real.exp (c*Real.exp (A*R)):=by rw [div_eq_mul_inv]
    _<physicalMomentumRadius z:=(div_lt_iff₀ (Real.exp_pos _)).2 (by simpa [mul_comm] using hq')

#print axioms actualCutoffFiniteGapSupport
end
end ASEPTwoPin
