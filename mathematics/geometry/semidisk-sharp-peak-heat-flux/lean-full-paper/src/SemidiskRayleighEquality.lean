import SemidiskGroundAbsolute
import SemidiskGlobalLipschitz
noncomputable section
open Set Filter MeasureTheory Metric EndoConnected EndoJordan
open scoped NNReal ENNReal Topology ContDiff InnerProductSpace
namespace SemidiskPhysical
set_option maxHeartbeats 1400000

theorem rayleigh_equality_weak {Ω:Set Point} (ho:IsOpen Ω) (hN:Ω.Nonempty)
    (u:H10 Ω) (hm:‖mass Ω u‖=1) (hg:‖grad Ω u‖^2=firstLambda Ω):
    ∀ v:H10 Ω,⟪grad Ω v,grad Ω u⟫_ℝ=firstLambda Ω*⟪mass Ω v,mass Ω u⟫_ℝ := by
  have hp:=mass_pos_norm ho hN
  have hNorm:‖u‖^2=‖mass Ω‖⁻¹^2:=by
    rw [graph_norm,hm,hg,one_pow]
    unfold firstLambda
    rw [inv_pow]
    ring
  have hU:‖u‖=‖mass Ω‖⁻¹:=(sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.mpr hp.le)).mp hNorm
  let w:H10 Ω:=‖mass Ω‖•u
  have hw:‖w‖=1:=by
    change ‖‖mass Ω‖•u‖=1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp,hU,mul_inv_cancel₀ hp.ne']
  have hmw:‖mass Ω w‖=‖mass Ω‖:=by dsimp [w];rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hp,hm,mul_one]
  have hEig:=endo_gram_max_vector (mass Ω) hw hmw
  intro v
  have H:=endo_gram_inner (mass Ω) v w
  rw [hEig,real_inner_smul_right,graph_inner] at H
  dsimp [w] at H
  rw [map_smul,map_smul,real_inner_smul_right,real_inner_smul_right] at H
  have H':‖mass Ω‖*(‖mass Ω‖^2*(⟪mass Ω v,mass Ω u⟫_ℝ+⟪grad Ω v,grad Ω u⟫_ℝ))=
    ‖mass Ω‖*⟪mass Ω v,mass Ω u⟫_ℝ:=by linear_combination H
  have H0:=mul_left_cancel₀ hp.ne' H'
  unfold firstLambda
  field_simp [hp.ne']
  nlinarith only [H0]

theorem weakGround_unique {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hN:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u v:H10 Ω) (hu:WeakGround u) (hv:WeakGround v):u=v := by
  obtain ⟨p,hp⟩:=hN
  have hN:Ω.Nonempty:=⟨p,hp⟩
  let U:=interiorRep u
  let V:=interiorRep v
  have hU:=interiorRep_continuous ho hb hN hconv u hu
  have hV:=interiorRep_continuous ho hb hN hconv v hv
  have hUp:0<U p:=(interiorRep_positive_iff ho hb hN hconv u hu p).2 hp
  have hVp:0<V p:=(interiorRep_positive_iff ho hb hN hconv v hv p).2 hp
  let c:=U p/V p
  have hc:0<c:=div_pos hUp hVp
  let w:=u-c•v
  have hwEq(q:H10 Ω):⟪grad Ω q,grad Ω w⟫_ℝ=firstLambda Ω*⟪mass Ω q,mass Ω w⟫_ℝ:=by
    dsimp [w];rw [map_sub,map_smul,map_sub,map_smul,inner_sub_right,real_inner_smul_right,inner_sub_right,real_inner_smul_right,hu.2.2 q,hv.2.2 q];ring
  have hw0:w=0:=by
    by_contra H
    have hmass:0<‖mass Ω w‖:=norm_pos_iff.mpr (fun h=>H (mass_injective Ω (by rw [h,map_zero])))
    obtain ⟨a,ha,hae⟩:=actual_graph_abs_mass w
    have ham:‖mass Ω a‖=‖mass Ω w‖:=by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [endo_Lp_norm_sq,endo_Lp_norm_sq]
      apply integral_congr_ae
      filter_upwards [hae] with q hq
      rw [hq,sq_abs]
    let b:=‖mass Ω w‖⁻¹•a
    have hbm:‖mass Ω b‖=1:=by dsimp [b];rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hmass),ham,inv_mul_cancel₀ hmass.ne']
    have hwg:=hwEq w
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hwg
    have hag:‖grad Ω a‖^2≤‖grad Ω w‖^2:=by
      have H:=pow_le_pow_left₀ (norm_nonneg _) ha 2
      rw [graph_norm,graph_norm,ham] at H
      linarith
    have hbg:‖grad Ω b‖^2=firstLambda Ω:=by
      apply le_antisymm _ (by simpa [hbm] using first_rayleigh ho hN b)
      dsimp [b];rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hmass),mul_pow]
      calc
        _≤‖mass Ω w‖⁻¹^2*‖grad Ω w‖^2:=mul_le_mul_of_nonneg_left hag (sq_nonneg _)
        _=_:=by rw [hwg];field_simp [hmass.ne']
    have hbp:∀ᵐ q ∂volume,0≤mass Ω b q:=by
      filter_upwards [hae,Lp.coeFn_smul (‖mass Ω w‖⁻¹) (mass Ω a)] with q hq hr
      change 0≤mass Ω (‖mass Ω w‖⁻¹•a) q
      rw [map_smul,hr]
      change 0≤‖mass Ω w‖⁻¹*mass Ω a q
      rw [hq]
      exact mul_nonneg (inv_nonneg.mpr hmass.le) (abs_nonneg _)
    have hbG:WeakGround b:=⟨hbm,hbp,rayleigh_equality_weak ho hN b hbm hbg⟩
    have hB:=interiorRep_continuous ho hb hN hconv b hbG
    have hEq:interiorRep b=(fun q=>‖mass Ω w‖⁻¹*|U q-c*V q|):=by
      apply (Continuous.ae_eq_iff_eq volume hB (continuous_const.mul (hU.sub (continuous_const.mul hV)).abs)).mp
      filter_upwards [interiorRep_ae ho hb hN b hbG,hae,Lp.coeFn_smul (‖mass Ω w‖⁻¹) (mass Ω a),
        Lp.coeFn_sub (mass Ω u) (c•mass Ω v),Lp.coeFn_smul c (mass Ω v),
        interiorRep_ae ho hb hN u hu,interiorRep_ae ho hb hN v hv] with q hq ha' hs hsub hsc hUa hVa
      rw [hq]
      change mass Ω (‖mass Ω w‖⁻¹•a) q=_
      rw [map_smul,hs]
      change ‖mass Ω w‖⁻¹*mass Ω a q=_
      rw [ha']
      change ‖mass Ω w‖⁻¹*|mass Ω (u-c•v) q|=_
      rw [map_sub,map_smul,hsub]
      change ‖mass Ω w‖⁻¹*|mass Ω u q-(c•mass Ω v) q|=_
      rw [hsc]
      change ‖mass Ω w‖⁻¹*|mass Ω u q-c*mass Ω v q|=_
      rw [←hUa,←hVa]
      rfl
    have Hpos:0 < interiorRep b p:=(interiorRep_positive_iff ho hb hN hconv b hbG p).2 hp
    rw [hEq] at Hpos
    dsimp [c] at Hpos
    rw [div_mul_cancel₀ _ hVp.ne',sub_self,abs_zero,mul_zero] at Hpos
    exact (lt_irrefl _ Hpos)
  have he:u=c•v:=sub_eq_zero.mp hw0
  have H:=hu.1
  rw [he,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hc,hv.1,mul_one] at H
  rw [he,H,one_smul]

#print axioms rayleigh_equality_weak
#print axioms weakGround_unique
end SemidiskPhysical
