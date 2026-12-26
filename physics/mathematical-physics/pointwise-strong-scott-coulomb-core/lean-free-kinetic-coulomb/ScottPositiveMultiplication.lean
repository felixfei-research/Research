import ScottKatoRellichGraph
import ScottSpectatorGraphL2
import ScottRepulsiveStrongLimit

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace Topology LinearPMap
variable {X H:Type*} [MeasurableSpace X] (μ:Measure X)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "L" => Lp H 2 μ
local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

def multiplierDomain (w:X→ℝ) : Submodule ℂ L where
  carrier:={u|MemLp (fun x=>w x • u x) 2 μ}
  zero_mem':=MemLp.zero.ae_eq (by filter_upwards [Lp.coeFn_zero H 2 μ] with x hx; change (0:H)=w x • ((0:L) x); rw [hx];simp)
  add_mem':=by
    intro u v hu hv
    change MemLp (fun x=>w x • u x) 2 μ at hu
    change MemLp (fun x=>w x • v x) 2 μ at hv
    apply (hu.add hv).ae_eq
    filter_upwards [Lp.coeFn_add u v] with x hx
    change w x • u x+w x • v x = w x • (u+v) x
    rw [hx,Pi.add_apply,smul_add]
  smul_mem':=by
    intro c u hu
    change MemLp (fun x=>w x • u x) 2 μ at hu
    apply (hu.const_smul c).ae_eq
    filter_upwards [Lp.coeFn_smul c u] with x hx
    change c • (w x • u x)=w x • (c • u) x
    rw [hx,Pi.smul_apply,smul_comm]

def actualMultiplier (w:X→ℝ):L→ₗ.[ℂ] L where
  domain:=multiplierDomain μ w
  toFun:={
    toFun:=fun u=>u.prop.toLp (fun x=>w x • (u:L) x)
    map_add':=by
      intro u v
      rw [←MemLp.toLp_add]
      apply MemLp.toLp_congr
      filter_upwards [Lp.coeFn_add (u:L) (v:L)] with x hx
      change w x • ((u:L)+(v:L)) x=w x • (u:L) x+w x • (v:L) x
      rw [hx,Pi.add_apply,smul_add]
    map_smul':=by
      intro c u
      rw [←MemLp.toLp_const_smul]
      apply MemLp.toLp_congr
      filter_upwards [Lp.coeFn_smul c (u:L)] with x hx
      change w x • (c • (u:L)) x=c • (w x • (u:L) x)
      rw [hx,Pi.smul_apply,smul_comm] }

theorem multiplier_symmetric (w:X→ℝ):(actualMultiplier (H:=H) μ w).IsFormalAdjoint (actualMultiplier (H:=H) μ w):=by
  intro u v
  have hu:MemLp (fun x=>w x • (u:L) x) 2 μ:=u.prop
  have hv:MemLp (fun x=>w x • (v:L) x) 2 μ:=v.prop
  change ⟪hu.toLp _,(v:L)⟫_ℂ=⟪(u:L),hv.toLp _⟫_ℂ
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp,hv.coeFn_toLp] with x hx hy
  rw [hx,hy]
  change ⟪(w x:ℂ) • (u:L) x,(v:L) x⟫_ℂ=⟪(u:L) x,(w x:ℂ) • (v:L) x⟫_ℂ
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal]

theorem multiplier_nonnegative (w:X→ℝ)(hw:∀ x,0≤w x)
    (u:(actualMultiplier (H:=H) μ w).domain):0≤(⟪(u:L),actualMultiplier (H:=H) μ w u⟫_ℂ).re:=by
  have hu:MemLp (fun x=>w x • (u:L) x) 2 μ:=u.prop
  change 0≤(⟪(u:L),hu.toLp _⟫_ℂ).re
  rw [L2.inner_def]
  change 0≤Complex.reCLM (∫ x:X,⟪(u:L) x,hu.toLp _ x⟫_ℂ ∂μ)
  rw [←Complex.reCLM.integral_comp_comm (L2.integrable_inner (u:L) (hu.toLp _))]
  apply integral_nonneg_of_ae
  filter_upwards [hu.coeFn_toLp] with x hx
  change 0≤(⟪(u:L) x,hu.toLp _ x⟫_ℂ).re
  rw [hx]
  change 0≤(⟪(u:L) x,(w x:ℂ) • (u:L) x⟫_ℂ).re
  rw [inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_nonneg (hw x) (inner_self_nonneg (𝕜:=ℂ))

def multiplierInvWeight (w:X→ℝ)(t:ℝ):X→ℝ:=fun x=>(1+t*w x)⁻¹

theorem multiplier_inv_weight_range (w:X→ℝ)(hw:∀ x,0≤w x){t:ℝ}(ht:0<t)(x:X):
    0≤multiplierInvWeight w t x ∧ multiplierInvWeight w t x≤1:=by
  unfold multiplierInvWeight
  constructor
  · exact inv_nonneg.mpr (by linarith [mul_nonneg ht.le (hw x)])
  · apply inv_le_one_of_one_le₀
    linarith [mul_nonneg ht.le (hw x)]

def multiplierInvLp (w:X→ℝ)(hw:∀ x,0≤w x)(hm:Measurable w)
    {t:ℝ}(ht:0<t)(u:L):L :=
  (ScottFourier.bounded_real_weight_memLp (multiplierInvWeight w t)
    (by apply Measurable.aestronglyMeasurable;unfold multiplierInvWeight;fun_prop)
    zero_le_one (ae_of_all _ (fun x=>by
      rw [abs_of_nonneg (multiplier_inv_weight_range w hw ht x).1]
      exact (multiplier_inv_weight_range w hw ht x).2)) u (Lp.memLp u)).toLp _

lemma multiplier_inv_lp_ae (w:X→ℝ)(hw:∀ x,0≤w x)(hm:Measurable w)
    {t:ℝ}(ht:0<t)(u:L):
    multiplierInvLp μ w hw hm ht u=ᵐ[μ](fun x=>multiplierInvWeight w t x • u x):=
  MemLp.coeFn_toLp _

theorem multiplier_inv_in_domain (w:X→ℝ)(hw:∀ x,0≤w x)(hm:Measurable w)
    {t:ℝ}(ht:0<t)(u:L):
    multiplierInvLp μ w hw hm ht u∈(actualMultiplier (H:=H) μ w).domain:=by
  have hB:∀ x, |w x*multiplierInvWeight w t x|≤t⁻¹:=by
    intro x
    have hP:0<1+t*w x:=by linarith [mul_nonneg ht.le (hw x)]
    rw [abs_of_nonneg (mul_nonneg (hw x) (multiplier_inv_weight_range w hw ht x).1)]
    unfold multiplierInvWeight
    rw [←div_eq_mul_inv]
    apply (div_le_iff₀ hP).mpr
    rw [mul_add, mul_one,←mul_assoc,inv_mul_cancel₀ ht.ne',one_mul]
    linarith [inv_pos.mpr ht]
  have hh:=ScottFourier.bounded_real_weight_memLp (fun x=>w x*multiplierInvWeight w t x)
    (by apply Measurable.aestronglyMeasurable;unfold multiplierInvWeight;fun_prop)
    (inv_nonneg.mpr ht.le) (ae_of_all _ hB) u (Lp.memLp u)
  change MemLp (fun x=>w x • multiplierInvLp μ w hw hm ht u x) 2 μ
  apply hh.ae_eq
  filter_upwards [multiplier_inv_lp_ae μ w hw hm ht u] with x hx
  rw [hx,smul_smul]

theorem multiplier_shift_surjective (w:X→ℝ)(hw:∀ x,0≤w x)(hm:Measurable w)
    {t:ℝ}(ht:0<t):Function.Surjective (ScottFourier.spectatorShift (actualMultiplier (H:=H) μ w) t):=by
  intro u
  let v:L:=multiplierInvLp μ w hw hm ht u
  let vD:(actualMultiplier (H:=H) μ w).domain:=⟨v,multiplier_inv_in_domain μ w hw hm ht u⟩
  refine ⟨vD,?_⟩
  rw [ScottFourier.spectator_shift_apply]
  apply Lp.ext
  let hv:MemLp (fun x=>w x • v x) 2 μ:=vD.prop
  change (v+(t:ℂ) • hv.toLp _)=ᵐ[μ] u
  filter_upwards [Lp.coeFn_add v ((t:ℂ) • hv.toLp _),Lp.coeFn_smul (t:ℂ) (hv.toLp _),
    hv.coeFn_toLp,multiplier_inv_lp_ae μ w hw hm ht u] with x h1 h2 h3 h4
  rw [h1,Pi.add_apply,h2,Pi.smul_apply,h3]
  change multiplierInvLp μ w hw hm ht u x+(t:ℂ) • (w x • multiplierInvLp μ w hw hm ht u x)=u x
  rw [h4]
  change (multiplierInvWeight w t x:ℂ) • u x+(t:ℂ) • ((w x:ℂ) • (multiplierInvWeight w t x:ℂ) • u x)=u x
  rw [smul_smul,smul_smul,←add_smul]
  have hP:0<1+t*w x:=by linarith [mul_nonneg ht.le (hw x)]
  have he:((multiplierInvWeight w t x:ℝ):ℂ)+(t:ℂ)*((w x:ℂ)*(multiplierInvWeight w t x:ℂ))=1:=by
    unfold multiplierInvWeight
    push_cast
    have hP':(1:ℂ)+(t:ℂ)*(w x:ℂ)≠0:=by exact_mod_cast hP.ne'
    field_simp [hP']
  rw [mul_assoc,he,one_smul]

set_option maxHeartbeats 1000000 in
theorem multiplier_dense (w:X→ℝ)(hw:∀ x,0≤w x)(hm:Measurable w):
    Dense ((actualMultiplier (H:=H) μ w).domain:Set L):=by
  intro u
  let t:=ScottFourier.spectatorStep
  let s:ℕ→L:=fun n=>multiplierInvLp μ w hw hm (ScottFourier.spectator_step_pos n) u
  have hsdom:∀ n,s n∈(actualMultiplier μ w).domain:=fun n=>multiplier_inv_in_domain μ w hw hm _ _
  apply mem_closure_of_tendsto (f:=s) (b:=atTop) ?_ (Eventually.of_forall hsdom)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let f:=fun n (x:X)=>multiplierInvWeight w (t n) x • u x-u x
  have hsEq (n:ℕ): (s n-u: L)=ᵐ[μ] f n:=by
    filter_upwards [Lp.coeFn_sub (s n) u,multiplier_inv_lp_ae μ w hw hm (ScottFourier.spectator_step_pos n) u] with x hx hy
    rw [hx,Pi.sub_apply]
    exact congrArg (fun z:H=>z-u x) hy
  have hf (n:ℕ):MemLp (f n) 2 μ:=(Lp.memLp (s n-u)).ae_eq (hsEq n)
  have hSq (n:ℕ):‖s n-u‖^2=∫ x:X,‖f n x‖^2 ∂μ:=by
    have he: (hf n).toLp _=s n-u:=Lp.ext ((hf n).coeFn_toLp.trans (hsEq n).symm)
    rw [←he,ScottFourier.real_l2_norm_sq_physical]
  have hI:Integrable (fun x:X=>4*‖u x‖^2) μ:=
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp u).1).mp (Lp.memLp u)).const_mul 4
  have hB (n:ℕ):∀ᵐ x ∂μ,‖‖f n x‖^2‖≤4*‖u x‖^2:=by
    filter_upwards [] with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1:=multiplier_inv_weight_range w hw (ScottFourier.spectator_step_pos n) x
    have hb:‖f n x‖≤2*‖u x‖:=by
      unfold f
      calc
        _≤‖multiplierInvWeight w (t n) x • u x‖+‖u x‖:=norm_sub_le _ _
        _=multiplierInvWeight w (t n) x*‖u x‖+‖u x‖:=by rw [norm_smul,Real.norm_of_nonneg h1.1]
        _≤_:=by nlinarith [mul_le_mul_of_nonneg_right h1.2 (norm_nonneg (u x))]
    nlinarith [norm_nonneg (f n x),norm_nonneg (u x)]
  have hL:∀ᵐ x ∂μ,Tendsto (fun n=>‖f n x‖^2) atTop (𝓝 (0:ℝ)):=by
    filter_upwards [] with x
    have ht:Tendsto (fun n=>1+t n*w x) atTop (𝓝 1):=by
      simpa using tendsto_const_nhds.add (ScottFourier.spectator_step_zero.mul_const (w x))
    have ht':Tendsto (fun n=>multiplierInvWeight w (t n) x) atTop (𝓝 1):=by
      simpa [multiplierInvWeight] using ht.inv₀ (by norm_num)
    have hzero:Tendsto (fun n=>f n x) atTop (𝓝 (0:H)):=by
      simpa [f] using (ht'.smul (tendsto_const_nhds (x:=u x))).sub (tendsto_const_nhds (x:=u x))
    simpa using hzero.norm.pow 2
  have hD:=tendsto_integral_of_dominated_convergence (fun x:X=>4*‖u x‖^2)
    (fun n=>(hf n).1.norm.pow 2) hI hB hL
  simp only [integral_zero] at hD
  have hD':Tendsto (fun n=>‖s n-u‖^2) atTop (𝓝 0):=hD.congr (fun n=>(hSq n).symm)
  have hR:=Real.continuous_sqrt.continuousAt.tendsto.comp hD'
  simpa [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] using hR

theorem actual_multiplier_selfadjoint (w:X→ℝ)(hw:∀ x,0≤w x)(hm:Measurable w):
    IsSelfAdjoint (actualMultiplier (H:=H) μ w):=
  ScottFourier.symmetric_surjective_shift_selfadjoint _ (multiplier_dense μ w hw hm)
    (multiplier_symmetric μ w) (t:=1) zero_lt_one (multiplier_shift_surjective μ w hw hm zero_lt_one)

end
end ScottKinetic
#print axioms ScottKinetic.multiplier_nonnegative
#print axioms ScottKinetic.multiplier_shift_surjective
#print axioms ScottKinetic.actual_multiplier_selfadjoint
