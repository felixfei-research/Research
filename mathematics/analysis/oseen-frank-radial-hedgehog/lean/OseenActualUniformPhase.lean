import OseenActualUniformRecovery

open Real Set
noncomputable section
namespace OseenRecovery

def shiftPhase (p : Params) (n : ℤ) : Params := { p with ξ := p.ξ-(n:ℝ)*(2*Real.pi) }

theorem shiftedTrig (p : Params) (n : ℤ) :
    Real.sin (shiftPhase p n).ξ = Real.sin p.ξ ∧
    Real.cos (shiftPhase p n).ξ = Real.cos p.ξ ∧
    Real.sin (2*(shiftPhase p n).ξ)=Real.sin (2*p.ξ) ∧
    Real.cos (2*(shiftPhase p n).ξ)=Real.cos (2*p.ξ) := by
  have h : 2*(p.ξ-(n:ℝ)*(2*Real.pi))=2*p.ξ-((2*n:ℤ):ℝ)*(2*Real.pi) := by push_cast; ring
  change Real.sin (p.ξ-(n:ℝ)*(2*Real.pi)) = _ ∧ Real.cos (p.ξ-(n:ℝ)*(2*Real.pi)) = _ ∧
    Real.sin (2*(p.ξ-(n:ℝ)*(2*Real.pi))) = _ ∧ Real.cos (2*(p.ξ-(n:ℝ)*(2*Real.pi))) = _
  rw [h,Real.sin_sub_int_mul_two_pi,Real.cos_sub_int_mul_two_pi,Real.sin_sub_int_mul_two_pi,Real.cos_sub_int_mul_two_pi]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem shiftedExcess (p : Params) (ε : ℝ) (n : ℤ) :
    excess (shiftPhase p n) ε = excess p ε ∧
    flatExcess (shiftPhase p n) = flatExcess p ∧
    curvature (shiftPhase p n) = curvature p := by
  have hs2 : Real.sin (2*p.ξ-2*((n:ℝ)*(2*Real.pi)))=Real.sin (2*p.ξ) := by
    convert Real.sin_sub_int_mul_two_pi (2*p.ξ) (2*n) using 2
    push_cast; ring
  have hc2 : Real.cos (2*p.ξ-2*((n:ℝ)*(2*Real.pi)))=Real.cos (2*p.ξ) := by
    convert Real.cos_sub_int_mul_two_pi (2*p.ξ) (2*n) using 2
    push_cast; ring
  simp [excess,flatExcess,curvature,splay,bendR,bendθ,bendφ,At,Ct,BAθ,BCθ,Rt,BRθ,Bθ,Bαθ,B,Bt,
    R,A,C,radialAmp,radialComp,azimuthComp,leadingS,G,α,αt,D,Dt,hs2,hc2,shiftPhase,
    Real.sin_sub_int_mul_two_pi, Real.cos_sub_int_mul_two_pi, mul_sub]

theorem phaseRepresentative (p : Params) :
    ∃ n : ℤ, 0 ≤ (shiftPhase p n).ξ ∧ (shiftPhase p n).ξ < 2*Real.pi := by
  let n := ⌊p.ξ/(2*Real.pi)⌋
  refine ⟨n,?_⟩
  have hpi : 0 < 2*Real.pi := by positivity
  have h1 := (le_div_iff₀ hpi).mp (Int.floor_le (p.ξ/(2*Real.pi)))
  have h2 := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one (p.ξ/(2*Real.pi)))
  change 0 ≤ p.ξ-(n:ℝ)*(2*Real.pi) ∧ p.ξ-(n:ℝ)*(2*Real.pi)<2*Real.pi
  dsimp [n]
  constructor
  · linarith
  · nlinarith only [h2]

def toVec (p : Params) (ε : ℝ) : ParamVec := ![ε,p.h,p.hp,p.a,p.ap,p.b,p.bp,p.ξ,p.cotθ]

theorem from_toVec (p : Params) (ε : ℝ) : fromVec (toVec p ε) = p := by
  cases p; rfl

theorem toVec_mem_box (p : Params) (ε K : ℝ) (he : |ε|≤1/2)
    (hh : |p.h|≤1) (hb : |p.b|≤5/8) (hhp : |p.hp|≤K)
    (ha : |p.a|≤K) (hap : |p.ap|≤K) (hbp : |p.bp|≤K)
    (hξ : |p.ξ|≤K) (hcot : |p.cotθ|≤K) : toVec p ε ∈ box K := by
  have h : ∀ i : Fin 9, |toVec p ε i| ≤ cap K i := by
    intro i
    fin_cases i <;> simp [toVec, cap, one_div] <;> first | assumption | simpa [one_div] using he
  exact ⟨fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i)).2⟩

-- All angles, not only bounded phase representatives: actual high frequency.
theorem uniformAllPhase (K η : ℝ) (hK : 2*Real.pi ≤ K) (hη : 0 < η) :
    ∃ δ>0, ∀ (p : Params) (ε : ℝ), |ε|≤1/2 → |ε|<δ →
      |p.h|≤1 → |p.b|≤5/8 → |p.hp|≤K → |p.a|≤K → |p.ap|≤K →
      |p.bp|≤K → |p.cotθ|≤K →
      |excess p ε - (flatExcess p+curvature p)| < η := by
  obtain ⟨δ,hδ,h⟩ := uniformSphericalExcess K η hη
  refine ⟨δ,hδ,?_⟩
  intro p ε he heδ hh hb hhp ha hap hbp hcot
  obtain ⟨n,hlo,hhi⟩ := phaseRepresentative p
  let q := shiftPhase p n
  have hqξ : |q.ξ| ≤ K := by
    rw [abs_of_nonneg hlo]; exact hhi.le.trans hK
  have hbox : toVec q ε ∈ box K := toVec_mem_box q ε K he hh hb hhp ha hap hbp hqξ hcot
  have hz := h (toVec q ε) hbox heδ
  have hh2 : (toVec q ε) 0 = ε := rfl
  rw [from_toVec,hh2] at hz
  obtain ⟨h1,h2,h3⟩ := shiftedExcess p ε n
  simpa only [q,h1,h2,h3] using hz

#print axioms uniformAllPhase
end OseenRecovery
