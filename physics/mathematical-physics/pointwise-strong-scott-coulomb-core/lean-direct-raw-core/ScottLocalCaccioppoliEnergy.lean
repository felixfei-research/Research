import ScottCutoffGraphCaccioppoli

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators NNReal

variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

def tagLocalMass (U:Space→V):ℝ:=∫ x in ball (0:Space) 4, ‖U x‖^2

structure TagCutoff (a:Space→ℝ) (D:ℝ) : Prop where
  smooth:ContDiff ℝ 2 a
  nonnegBound:0≤D
  valueBound:∀ x,|a x|≤1
  slopeBound:∀ x,cutoffSlope a x≤D
  valueSupport:∀ x,x∉ball (0:Space) 4→a x=0
  slopeSupport:∀ x,x∉ball (0:Space) 4→cutoffSlope a x=0

theorem tagLocalMass_nonneg (U:Space→V):0≤tagLocalMass U:=
  integral_nonneg fun _=>sq_nonneg _

theorem weighted_tag_local_mass (U:Space→V)(hU:MemLp U 2 volume)
    (w:Space→ℝ)(hw:AEStronglyMeasurable w volume){C:ℝ}(hC:0≤C)
    (hb:∀ᵐ x ∂volume,|w x|≤C)(ho:∀ᵐ x ∂volume,x∉ball (0:Space) 4→w x=0):
    MemLp (fun x=>w x • U x) 2 volume ∧
      (∫ x:Space,‖w x • U x‖^2)≤C^2*tagLocalMass U :=by
  have hm:=bounded_real_weight_memLp w hw hC hb _ hU
  refine ⟨hm,?_⟩
  unfold tagLocalMass
  rw [←integral_indicator measurableSet_ball,←integral_const_mul]
  have hi0:Integrable (fun x:Space=>‖U x‖^2):=
    (memLp_two_iff_integrable_sq_norm hU.1).mp hU
  apply integral_mono_ae ((memLp_two_iff_integrable_sq_norm hm.1).mp hm)
    ((hi0.indicator measurableSet_ball).const_mul _)
  filter_upwards [hb,ho] with x hx hy
  by_cases hxball:x∈ball (0:Space) 4
  · rw [Set.indicator_of_mem hxball,norm_smul,Real.norm_eq_abs,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 2) (sq_nonneg _)
  · rw [Set.indicator_of_notMem hxball,hy hxball]
    simp

theorem cutoff_mass_bound (U:Space→V)(hU:MemLp U 2 volume)
    (a:Space→ℝ){D:ℝ}(hA:TagCutoff a D):
    (∫ x:Space,‖a x • U x‖^2)≤tagLocalMass U :=by
  simpa using (weighted_tag_local_mass U hU a hA.smooth.continuous.aestronglyMeasurable
    zero_le_one (ae_of_all _ hA.valueBound) (ae_of_all _ hA.valueSupport)).2

theorem cutoff_slope_mass_bound (U:Space→V)(hU:MemLp U 2 volume)
    (a:Space→ℝ){D:ℝ}(hA:TagCutoff a D):
    (∫ x:Space,realGradientSq a x*‖U x‖^2)≤D^2*tagLocalMass U :=by
  have hh:∀ x:Space,‖cutoffSlope a x • U x‖^2=realGradientSq a x*‖U x‖^2:=by
    intro x
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,cutoffSlope_sq]
  simp_rw [←hh]
  exact (weighted_tag_local_mass U hU _ (cutoffSlope_continuous a hA.smooth).aestronglyMeasurable
    hA.nonnegBound (ae_of_all _ (fun x=>by rw [abs_of_nonneg (cutoffSlope_nonneg a x)];exact hA.slopeBound x)) (ae_of_all _ hA.slopeSupport)).2

def tagCaccEnergyCoeff (C D:ℝ):ℝ:=2*D^2+4*C^2+C

theorem actual_tag_l2_pair_bound (F G:Space→V)(hF:MemLp F 2 volume)(hG:MemLp G 2 volume):
    (∫ x:Space,⟪F x,G x⟫_ℝ)≤Real.sqrt (∫ x:Space,‖F x‖^2)*Real.sqrt (∫ x:Space,‖G x‖^2) :=by
  rw [←real_l2_inner_physical F G hF hG,←real_l2_norm_sq_physical F hF,←real_l2_norm_sq_physical G hG,
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)

theorem nuclear_local_bounded_mul (U:Space→V)(a:Space→ℝ){D:ℝ}(hA:TagCutoff a D)
    (hU:MemLp U 2 volume)(N:Space→ℝ)(hN:Measurable N)
    {C:ℝ}(hC:0≤C)(hb:∀ x∈ball (0:Space) 4, |N x|≤C):
    MemLp (fun x=>N x • (a x • U x)) 2 volume ∧
    (∫ x:Space,‖N x • (a x • U x)‖^2)≤C^2*tagLocalMass U :=by
  let w:=fun x=>N x*a x
  have hw:AEStronglyMeasurable w volume:=(hN.mul hA.smooth.continuous.measurable).aestronglyMeasurable
  have hwb:∀ x:Space,|w x|≤C:=by
    intro x
    by_cases hx:x∈ball (0:Space) 4
    · dsimp [w];rw [abs_mul]
      exact (mul_le_mul (hb x hx) (hA.valueBound x) (abs_nonneg _) hC).trans (by ring_nf;exact le_refl _)
    · simp [w,hA.valueSupport x hx,hC]
  have hwo:∀ x,x∉ball (0:Space) 4→w x=0:=by intro x hx;simp [w,hA.valueSupport x hx]
  simpa only [w,smul_smul] using weighted_tag_local_mass U hU w hw hC (ae_of_all _ hwb) (ae_of_all _ hwo)

theorem actual_tag_nuclearPotential_measurable {ι:Type*} [Fintype ι](z:ι→ℝ)(c:ι→Space):
    Measurable (tagNuclearPotential z c) :=by
  unfold tagNuclearPotential
  exact Finset.measurable_sum _ (fun j _=>measurable_const.mul (tagHardyWeight_measurable 0 (c j)))

set_option maxHeartbeats 1000000 in
/-- Actual tested cutoff equation with positive spectator and repulsive
potential terms, then the uniform absorption of the attractive nuclear
term by the derived finite weighted Hardy inequality. Positive physical
operators/pointwise multiplication and compatible domain graphs remain
explicit; no local gradient energy inequality is an input. -/
theorem actual_cutoff_uniform_energy {ι:Type*} [Fintype ι]
    (U T Tc A W:Space→V)(seq:ℕ→Space→V)
    (a:Space→ℝ){D C:ℝ}(ha:TagCutoff a D)(hC:0≤C)
    (h:TagGraphApprox U T seq)
    (hc:TagGraphApprox (fun x=>a x • U x) Tc (fun n x=>a x • seq n x))
    (z:ι→ℝ)(c:ι→Space)(hz:∀ j,0≤z j)
    (hEq:∀ᵐ x ∂volume,T x+A x+W x=tagNuclearPotential z c x • U x)
    (hApos:∀ᵐ x ∂volume,0≤⟪U x,A x⟫_ℝ)
    (hWpos:∀ᵐ x ∂volume,0≤⟪U x,W x⟫_ℝ)
    (hCoulomb:(∑ j,z j)≤C ∨ ∀ x∈ball (0:Space) 4, |tagNuclearPotential z c x|≤C) :
    (∫ x:Space,⟪a x • U x,Tc x⟫_ℝ)≤tagCaccEnergyCoeff C D*tagLocalMass U :=by
  let f:=fun x=>a x • U x
  let N:=tagNuclearPotential z c
  let E:=∫ x:Space,⟪f x,Tc x⟫_ℝ
  let M:=tagLocalMass U
  have hE:0≤E:=actual_tag_graph_energy_nonneg f Tc (fun n x=>a x • seq n x) hc
  have hM:0≤M:=tagLocalMass_nonneg U
  have hN := (actual_tag_nuclear_memLp_bound U T seq h.hU h.hT h.smooth h.mem h.memT h.err h.errT z c hz).1
  have hNf := (actual_tag_nuclear_memLp_bound f Tc (fun n x=>a x • seq n x) hc.hU hc.hT hc.smooth hc.mem hc.memT hc.err hc.errT z c hz)
  have hMass:(∫ x:Space,‖f x‖^2)≤M:=cutoff_mass_bound U h.hU a ha
  have hSlope:=cutoff_slope_mass_bound U h.hU a ha
  have hidentity:=actual_cutoff_graph_caccioppoli U T Tc seq a ha.smooth ha.valueBound ha.nonnegBound ha.slopeBound h hc
  let a2:=fun x=>a x*a x
  have ha2:AEStronglyMeasurable a2 volume:=(ha.smooth.continuous.mul ha.smooth.continuous).aestronglyMeasurable
  have ha2b:∀ᵐ x ∂volume,|a2 x|≤1:=ae_of_all _ (fun x=>by
    dsimp [a2];rw [abs_mul]
    exact (mul_le_mul (ha.valueBound x) (ha.valueBound x) (abs_nonneg _) zero_le_one).trans (by norm_num))
  have hwa:=bounded_real_weight_memLp a2 ha2 zero_le_one ha2b U h.hU
  have hTle:(∫ x:Space,⟪a2 x • U x,T x⟫_ℝ)≤∫ x:Space,⟪a2 x • U x,N x • U x⟫_ℝ:=by
    apply integral_mono_ae (actual_l2_real_pair_integrable hwa h.hT) (actual_l2_real_pair_integrable hwa hN)
    filter_upwards [hEq,hApos,hWpos] with x hx ha' hw'
    rw [real_inner_smul_left,real_inner_smul_left,←hx,inner_add_right,inner_add_right]
    dsimp [a2]
    have h0:0≤a x*a x:=mul_self_nonneg _
    exact mul_le_mul_of_nonneg_left (by linarith) h0
  have hEqPair:(∫ x:Space,⟪a2 x • U x,N x • U x⟫_ℝ)=∫ x:Space,⟪f x,N x • f x⟫_ℝ:=by
    apply integral_congr_ae
    apply ae_of_all
    intro x
    dsimp [a2,f]
    simp only [real_inner_smul_left,real_inner_smul_right,smul_smul]
    ring
  have hbasic:E≤D^2*M+∫ x:Space,⟪f x,N x • f x⟫_ℝ:=by
    dsimp [E,M,f] at ⊢
    rw [hidentity]
    exact (add_le_add hTle hSlope).trans (by rw [hEqPair,add_comm])
  have hPair:=actual_tag_l2_pair_bound f (fun x=>N x • f x) hc.hU hNf.1
  have hsM:=Real.sqrt_le_sqrt hMass
  have hD0:0≤D^2*M:=mul_nonneg (sq_nonneg _) hM
  rcases hCoulomb with hCharge|hBound
  · have hCharge0:0≤∑ j,z j:=Finset.sum_nonneg (fun i _=>hz i)
    have hP:(∫ x:Space,‖N x • f x‖^2)≤4*C^2*E:=
      hNf.2.trans (by gcongr)
    have hS:=Real.sqrt_le_sqrt hP
    rw [Real.sqrt_mul (by positivity :0≤4*C^2),Real.sqrt_mul (by norm_num : (0:ℝ)≤4),
      Real.sqrt_sq hC] at hS
    have h4 : Real.sqrt (4:ℝ) = 2:=by rw [show (4:ℝ)=2^2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4] at hS
    have hq:(∫ x:Space,⟪f x,N x • f x⟫_ℝ)≤2*C*Real.sqrt M*Real.sqrt E:=by
      refine hPair.trans ?_
      calc
        _≤Real.sqrt M*(2*C*Real.sqrt E):=mul_le_mul hsM hS (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _=_:=by ring
    have hYoung:2*C*Real.sqrt M*Real.sqrt E≤E/2+2*C^2*M:=by
      nlinarith [sq_nonneg (Real.sqrt E-2*C*Real.sqrt M),Real.sq_sqrt hE,Real.sq_sqrt hM]
    change E≤tagCaccEnergyCoeff C D*M
    unfold tagCaccEnergyCoeff
    nlinarith [hbasic,hq,hYoung,mul_nonneg hC hM]
  · have hP:= (nuclear_local_bounded_mul U a ha h.hU N (actual_tag_nuclearPotential_measurable z c) hC hBound).2
    have hS:=Real.sqrt_le_sqrt hP
    rw [Real.sqrt_mul (sq_nonneg C),Real.sqrt_sq hC] at hS
    have hq:(∫ x:Space,⟪f x,N x • f x⟫_ℝ)≤C*M:=by
      refine hPair.trans ?_
      calc
        _≤Real.sqrt M*(C*Real.sqrt M):=mul_le_mul hsM hS (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _=C*M:=by rw [mul_comm C,←mul_assoc,←pow_two,Real.sq_sqrt hM];ring
    change E≤tagCaccEnergyCoeff C D*M
    unfold tagCaccEnergyCoeff
    nlinarith [hbasic,hq,hD0,mul_nonneg (sq_nonneg C) hM]

end
end ScottFourier
#print axioms ScottFourier.actual_cutoff_uniform_energy
