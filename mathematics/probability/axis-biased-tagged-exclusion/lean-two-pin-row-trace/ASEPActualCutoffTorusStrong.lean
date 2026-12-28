import ASEPActualCutoffTorusMultiplier
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualBoundedTorusMultiplier (p:UnitTorus2→ℝ) (hp:Measurable p) (hbound:∀z,0≤p z∧p z≤1) (u:TorusL2):TorusL2:=
  (show MemLp (fun z=>(p z:ℂ)*u z) 2 volume from by
    apply (Lp.memLp u).mono
    · exact (Complex.continuous_ofReal.measurable.comp hp).aestronglyMeasurable.mul (Lp.memLp u).aestronglyMeasurable
    · apply Eventually.of_forall
      intro z
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hbound z).1]
      calc
        _≤1*‖u z‖:=mul_le_mul_of_nonneg_right (hbound z).2 (norm_nonneg _)
        _=_:=one_mul _).toLp _

theorem actualBoundedTorusMultiplier_ae (p:UnitTorus2→ℝ) (hp:Measurable p) (hbound:∀z,0≤p z∧p z≤1) (u:TorusL2):
    (actualBoundedTorusMultiplier p hp hbound u:UnitTorus2→ℂ)=ᵐ[volume] fun z=>(p z:ℂ)*u z:=by
  unfold actualBoundedTorusMultiplier
  exact MemLp.coeFn_toLp _

theorem actualTorusL2NormSquare (u:TorusL2):
    ‖u‖^2=∫ z:UnitTorus2,‖u z‖^2:=by
  have h:=jointSpectrumParseval (jointSpectrumToOrbit u)
  rw [jointMomentumSpectrum_inverse] at h
  rw [h,←(show ‖jointSpectrumToOrbit u‖^2=∑' p:Fin 2→ℤ,‖jointSpectrumToOrbit u p‖^2 by
    simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) (jointSpectrumToOrbit u))]
  unfold jointSpectrumToOrbit
  rw [LinearIsometryEquiv.norm_map]

theorem actualBoundedTorusMultiplierStrong (p:ℕ→UnitTorus2→ℝ) (hp:∀i,Measurable (p i))
    (hbound:∀i z,0≤p i z∧p i z≤1)
    (hlim:∀ᵐ z:UnitTorus2 ∂volume,Tendsto (fun i=>p i z) atTop (𝓝 1)) (u:TorusL2):
    Tendsto (fun i=>actualBoundedTorusMultiplier (p i) (hp i) (hbound i) u) atTop (𝓝 u):=by
  let P:=fun i=>actualBoundedTorusMultiplier (p i) (hp i) (hbound i) u
  have hF:∀ i,AEStronglyMeasurable (fun z:UnitTorus2=>‖(p i z:ℂ)*u z-u z‖^2) volume:=by
    intro i
    exact (((Complex.continuous_ofReal.measurable.comp (hp i)).aestronglyMeasurable.mul (Lp.memLp u).aestronglyMeasurable).sub (Lp.memLp u).aestronglyMeasurable).norm.pow _
  have hmajor:Integrable (fun z:UnitTorus2=>‖u z‖^2) volume:=by
    simpa using (Lp.memLp u).integrable_norm_rpow (by norm_num) (by norm_num)
  have hbound':∀ i,∀ᵐ z:UnitTorus2 ∂volume,‖‖(p i z:ℂ)*u z-u z‖^2‖≤‖u z‖^2:=by
    intro i
    apply Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sub_one_mul,norm_mul,mul_pow,←Complex.ofReal_one,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    have h:|p i z-1|≤1:=abs_le.mpr ⟨by linarith [(hbound i z).1],by linarith [(hbound i z).2]⟩
    have h2:|p i z-1|^2≤1:=(sq_le_sq₀ (abs_nonneg _) (by norm_num)).2 h |>.trans_eq (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖u z‖)]
  have ht:∀ᵐ z:UnitTorus2 ∂volume,Tendsto (fun i=>‖(p i z:ℂ)*u z-u z‖^2) atTop (𝓝 (0:ℝ)):=by
    filter_upwards [hlim] with z hz
    have hh: Tendsto (fun i=>(p i z:ℂ)) atTop (𝓝 (1:ℂ)):=by
      simpa using Complex.continuous_ofReal.continuousAt.tendsto.comp hz
    simpa using ((hh.mul (tendsto_const_nhds (x:=u z))).sub (tendsto_const_nhds (x:=u z))).norm.pow 2
  have H:=tendsto_integral_of_dominated_convergence (f:=fun _=>0) (fun z:UnitTorus2=>‖u z‖^2) hF hmajor hbound' ht
  have hh:Tendsto (fun i=>‖P i-u‖^2) atTop (𝓝 0):=by
    simpa using (H.congr' (Eventually.of_forall (fun i=>by
      symm
      rw [actualTorusL2NormSquare]
      apply integral_congr_ae
      filter_upwards [actualBoundedTorusMultiplier_ae (p i) (hp i) (hbound i) u,Lp.coeFn_sub (P i) u] with z hz hsub
      rw [hsub,Pi.sub_apply]
      change ‖P i z-u z‖^2=_
      rw [hz])))
  rw [Metric.tendsto_atTop]
  rw [Metric.tendsto_atTop] at hh
  intro ε hε
  obtain ⟨N,hN⟩:=hh (ε^2) (sq_pos_of_pos hε)
  refine ⟨N,?_⟩
  intro i hi
  rw [dist_eq_norm]
  have h:=hN i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (sq_nonneg _)] at h
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).1 h

#print axioms actualBoundedTorusMultiplierStrong
end
end ASEPTwoPin
