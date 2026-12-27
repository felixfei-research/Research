import ScottEscapingOrbitalEnergy

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
local notation "L" => Lp ℂ 2 (volume:Measure (Space 3))
local notation "A" => actualFreeKinetic (H:=ℂ) (d:=3)
local notation "∞s" => ((⊤:ℕ∞):WithTop ℕ∞)
set_option maxHeartbeats 2000000

def orbitalBase (x:Space 3):ℂ:=fixedBump 3 x

theorem orbital_base_smooth:ContDiff ℝ ∞s orbitalBase:=
  Complex.ofRealCLM.contDiff.comp (fixedBump 3).contDiff

theorem orbital_base_compact:HasCompactSupport orbitalBase:=
  (fixedBump 3).hasCompactSupport.comp_left (g:=Complex.ofReal) (by simp)

theorem orbital_base_nonzero:
    (compactFreeDom orbitalBase ((contDiff_infty.mp orbital_base_smooth) 2) orbital_base_compact:L)≠0:=by
  intro hz
  have he:(orbitalBase:Space 3→ℂ)=ᵐ[volume] (fun _=>0):=by
    have h:((compactFreeDom orbitalBase ((contDiff_infty.mp orbital_base_smooth) 2) orbital_base_compact:L):Space 3→ℂ)=ᵐ[volume] orbitalBase:=MemLp.coeFn_toLp (orbital_base_smooth.continuous.memLp_of_hasCompactSupport orbital_base_compact)
    rw [hz] at h
    exact h.symm.trans (Lp.coeFn_zero ℂ 2 volume)
  have h0:orbitalBase=(fun _=>0):=(orbital_base_smooth.continuous.ae_eq_iff_eq volume continuous_const).mp he
  have hh:=congrFun h0 0
  have hb:(fixedBump 3) (0:Space 3)=1:=(fixedBump 3).one_of_mem_closedBall (by simp [fixedBump])
  simp [orbitalBase,hb] at hh

/-- An actual smooth compact normalized orbital can be placed entirely
outside any centered bounded region with arbitrarily small true kinetic
energy. Its field is an explicit translated and dilated fixed bump. -/
theorem exists_escaping_orbital (D δ:ℝ)(hδ:0<δ):
    ∃ f:Space 3→ℂ,∃ hf:ContDiff ℝ ∞s f,∃ hs:HasCompactSupport f,
      let v:=compactFreeDom f ((contDiff_infty.mp hf) 2) hs
      ‖(v:L)‖=1 ∧ (⟪(v:L),A v⟫_ℂ).re<δ ∧ ∀ x,‖x‖≤D→f x=0:=by
  let u:=compactFreeDom orbitalBase ((contDiff_infty.mp orbital_base_smooth) 2) orbital_base_compact
  let c:ℝ:=‖(u:L)‖^2
  have hc:0<c:=sq_pos_of_pos (norm_pos_iff.mpr orbital_base_nonzero)
  let E:ℝ:=(⟪(u:L),A u⟫_ℂ).re/c
  have hE:0≤E:=div_nonneg (actual_free_kinetic_nonnegative u) hc.le
  let a:ℝ:=δ/(δ+E+1)
  have ha:0<a:=div_pos hδ (by linarith)
  have ha1:a<1:=(div_lt_one (by linarith)).mpr (by linarith)
  have haE:a*E<δ:=by
    dsimp [a]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by linarith)]
    nlinarith
  have ha2E:a^2*E<δ:=by
    calc a^2*E≤a*E:=mul_le_mul_of_nonneg_right (by nlinarith) hE
         _<δ:=haE
  obtain ⟨R,hR⟩:∃ R,tsupport orbitalBase⊆closedBall 0 R:=orbital_base_compact.isBounded.subset_closedBall 0
  let b:Space 3:=(|D|+|R|/a+1) • kineticBasis (0:Fin 3)
  have hb:‖b‖=|D|+|R|/a+1:=by
    simp [b,norm_smul,kineticBasis,abs_of_nonneg (by positivity:0≤|D|+|R|/a+1)]
  let g:=affineScaledField orbitalBase a b
  have hg:=affine_scaled_smooth orbitalBase orbital_base_smooth a b
  have hs:=affine_scaled_compact orbitalBase orbital_base_compact ha b
  let v:=compactFreeDom g ((contDiff_infty.mp hg) 2) hs
  have hv:‖(v:L)‖^2=(a^3)⁻¹*c:=affine_scaled_norm_sq orbitalBase orbital_base_smooth orbital_base_compact ha b
  have hvpos:0<‖(v:L)‖:=by
    have h:(0:ℝ)<‖(v:L)‖^2:=by rw [hv];positivity
    exact lt_of_le_of_ne (norm_nonneg _) (by intro hh;rw [←hh] at h;norm_num at h)
  have hkin:(⟪(v:L),A v⟫_ℂ).re=a^2*(a^3)⁻¹*(⟪(u:L),A u⟫_ℂ).re:=
    affine_scaled_energy orbitalBase orbital_base_smooth orbital_base_compact ha b
  let k:ℂ:=(‖(v:L)‖:ℂ)⁻¹
  let f:=fun x=>k • g x
  have hf:ContDiff ℝ ∞s f:=hg.const_smul k
  have hfS:HasCompactSupport f:=hs.mono' (fun y hy=>subset_tsupport _ (fun zh=>hy (by change g y=0 at zh; simp [f,zh])))
  let w:=compactFreeDom f ((contDiff_infty.mp hf) 2) hfS
  have hw:w=k • v:=by
    apply Subtype.ext
    apply Lp.ext
    have h1:((w:L):Space 3→ℂ)=ᵐ[volume] f:=MemLp.coeFn_toLp (hf.continuous.memLp_of_hasCompactSupport hfS)
    have h2:((v:L):Space 3→ℂ)=ᵐ[volume] g:=MemLp.coeFn_toLp (hg.continuous.memLp_of_hasCompactSupport hs)
    filter_upwards [h1,h2,Lp.coeFn_smul k (v:L)] with x h1 h2 h3
    change (w:L) x=(k • (v:L)) x
    rw [h1,h3,Pi.smul_apply,h2]
  have hk:‖k‖=‖(v:L)‖⁻¹:=by simp [k]
  refine ⟨f,hf,hfS,?_⟩
  change ‖(w:L)‖=1 ∧ (⟪(w:L),A w⟫_ℂ).re<δ ∧ _
  refine ⟨?_,?_,?_⟩
  · rw [hw,Submodule.coe_smul,norm_smul,hk,inv_mul_cancel₀ hvpos.ne']
  · rw [hw,Submodule.coe_smul]
    change (⟪k • (v:L),(A).toFun (k • v)⟫_ℂ).re<δ
    rw [map_smul,inner_smul_left,inner_smul_right]
    have hkreal:k=(‖(v:L)‖⁻¹:ℝ):=by simp [k]
    rw [hkreal,Complex.conj_ofReal,←mul_assoc,←Complex.ofReal_mul,Complex.re_ofReal_mul]
    have he:‖(v:L)‖⁻¹*‖(v:L)‖⁻¹=(‖(v:L)‖^2)⁻¹:=by ring
    change (‖(v:L)‖⁻¹*‖(v:L)‖⁻¹)*(⟪(v:L),A v⟫_ℂ).re<δ
    rw [he,hv,hkin]
    have hz:(a^3)≠0:=pow_ne_zero _ ha.ne'
    have hc':c≠0:=hc.ne'
    have heq:((a^3)⁻¹*c)⁻¹*(a^2*(a^3)⁻¹*(⟪(u:L),A u⟫_ℂ).re)=a^2*E:=by dsimp [E];field_simp [hz,hc']
    rw [heq]
    exact ha2E
  · intro x hx
    suffices hg0:g x=0 by simp [f,hg0]
    by_contra hne
    have hh:a • (x-b) ∈ tsupport orbitalBase:=subset_tsupport _ hne
    have hn:‖a • (x-b)‖≤R:=by simpa [mem_closedBall,dist_zero_right] using hR hh
    rw [norm_smul,Real.norm_of_nonneg ha.le] at hn
    have hn':‖x-b‖≤R/a:=(le_div_iff₀ ha).mpr (by linarith)
    have htri:‖b‖≤‖x-b‖+‖x‖:=by
      have h:=norm_sub_le x (x-b)
      simpa [sub_sub_cancel_left,add_comm] using h
    have hRabs:R/a≤|R|/a:=div_le_div_of_nonneg_right (le_abs_self _) ha.le
    rw [hb] at htri
    linarith [le_abs_self D,hRabs]

end
end ScottKinetic
#print axioms ScottKinetic.orbital_base_nonzero
#print axioms ScottKinetic.exists_escaping_orbital
