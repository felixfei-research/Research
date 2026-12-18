import BGKDensity
import BGKSmallOscillation
import BGKClassicalRegularity
import BGKFiniteEnergy

noncomputable section
namespace BGKEnergyOrbit
open MeasureTheory
open scoped SchwartzMap

def ClassicalWave (F : ℝ → ℝ → ℝ) (E : ℝ → ℝ) (T : ℝ) : Prop :=
  (∀ x v, 0<F x v) ∧
  (∀ x, Integrable (F x)) ∧
  (∀ x v, DifferentiableAt ℝ (fun t => F t v) x ∧ DifferentiableAt ℝ (F x) v ∧
    v*deriv (fun t => F t v) x - E x*deriv (F x) v=0) ∧
  (∀ x, HasDerivAt E (1-∫ v, F x v) x) ∧
  Function.Periodic F T ∧ Function.Periodic E T ∧ (∃ x, E x≠0) ∧
  (∀ p>0, Function.Periodic E p → T≤p) ∧
  ContDiff ℝ 1 (fun z : ℝ×ℝ => F z.1 z.2) ∧ ContDiff ℝ 1 E ∧
  (∫ x in (0:ℝ)..T, E x)=0 ∧
  (∀ x, Integrable (fun v => (1+v^2)*F x v))

theorem actual_unscaled (g : 𝓢(ℝ,ℝ)) {q k : ℝ} (hq : 0<q) (hk : 0<k)
    (hf : ∀ v, |v|<q → g v=g 0) (hp : ∀ v, 0<g v)
    (hm : (∫ v, g v)=1) (hLam : dielectric g=k^2) :
    ∃ F E, ∃ P>0, ClassicalWave F E P := by
  obtain ⟨h0,hder⟩ := dielectric_response g hq hf hm
  rw [hLam] at hder
  have Hc : Continuous (response g) := continuous_iff_continuousAt.mpr
    (fun y => (response_deriv g hq hf y).2.continuousAt)
  obtain ⟨φ,E,P,hP,hb,hφ,hE,hperφ,hperE,hne,hmin⟩ :=
    small_actual_oscillation hk (by positivity : 0<q^2/4) Hc h0 hder
  let F := fun x => signedBranch g (φ x)
  refine ⟨F,E,P,hP,?_ ,?_ ,?_ ,?_ ,?_ ,hperE,hne,hmin,?_ ,?_ ,?_ ,?_⟩
  · intro x v
    exact hp _
  · exact fun x => (response_deriv g hq hf (φ x)).1
  · intro x v
    exact ⟨((signed_y_deriv hq hf g.differentiable (φ x) v).comp x (hφ x)).differentiableAt,
      (signed_velocity_deriv hq hf g.differentiable _ _ (hb x)).differentiableAt,
      actual_Vlasov hq hf g.differentiable hφ hb x v⟩
  · intro x
    simpa only [F,response,neg_sub] using hE x
  · intro x
    simp only [F,hperφ x]
  · apply actual_joint_C1 g hq hf _ hb
    refine contDiff_one_iff_deriv.2 ⟨fun x => (hφ x).differentiableAt,?_⟩
    rw [show deriv φ = (fun x => -E x) from funext (fun x => (hφ x).deriv)]
    exact (continuous_iff_continuousAt.mpr fun x => (hE x).continuousAt).neg
  · refine contDiff_one_iff_deriv.2 ⟨fun x => (hE x).differentiableAt,?_⟩
    rw [show deriv E = (fun x => -response g (φ x)) from funext (fun x => (hE x).deriv)]
    exact (Hc.comp (continuous_iff_continuousAt.mpr fun x => (hφ x).continuousAt)).neg
  · have Econt : Continuous E := continuous_iff_continuousAt.mpr fun x => (hE x).continuousAt
    have D := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (show HasDerivAt (fun x => -φ x) (E x) x by simpa only [neg_neg] using (hφ x).neg)) (Econt.intervalIntegrable 0 P)
    rw [show φ P=φ 0 by simpa using hperφ 0,sub_self] at D
    exact D
  · exact fun x => actual_finite_velocity_energy g (φ x)

theorem rescale_prescribed {F : ℝ → ℝ → ℝ} {E : ℝ → ℝ} {P T : ℝ}
    (hP : 0<P) (hT : 0<T) (hw : ClassicalWave F E P) :
    let b := P/T
    ClassicalWave (fun x v => b*F (b*x) (b*v)) (fun x => b⁻¹*E (b*x)) T := by
  obtain ⟨hp,hi,hd,hE,hperF,hperE,hne,hmin,hCF,hCE,hmean,henergy⟩ := hw
  let b := P/T
  have hb : 0<b := div_pos hP hT
  have hbt : b*T=P := div_mul_cancel₀ _ hT.ne'
  have hρ (x : ℝ) : (∫ v, b*F (b*x) (b*v)) = ∫ v, F (b*x) v := by
    rw [integral_const_mul,Measure.integral_comp_mul_left,abs_inv,abs_of_pos hb,smul_eq_mul]
    simp [hb.ne']
  refine ⟨fun x v => mul_pos hb (hp _ _),?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
  · intro x
    exact ((hi (b*x)).comp_mul_left' hb.ne').const_mul b
  · intro x v
    obtain ⟨hx,hv,H⟩ := hd (b*x) (b*v)
    have X : HasDerivAt (fun t => b*F (b*t) (b*v))
        (b*(deriv (fun t => F t (b*v)) (b*x)*b)) x :=
      by simpa only [mul_one,Function.comp_def,id_eq] using (hx.hasDerivAt.comp x ((hasDerivAt_id x).const_mul b)).const_mul b
    have V : HasDerivAt (fun t => b*F (b*x) (b*t))
        (b*(deriv (F (b*x)) (b*v)*b)) v :=
      by simpa only [mul_one,Function.comp_def,id_eq] using (hv.hasDerivAt.comp v ((hasDerivAt_id v).const_mul b)).const_mul b
    refine ⟨X.differentiableAt,V.differentiableAt,?_⟩
    rw [X.deriv,V.deriv]
    change v*(b*(deriv (fun t => F t (b*v)) (b*x)*b)) -
      b⁻¹*E (b*x)*(b*(deriv (F (b*x)) (b*v)*b))=0
    have K : b⁻¹*E (b*x)*(b*(deriv (F (b*x)) (b*v)*b)) =
        b*(E (b*x)*deriv (F (b*x)) (b*v)) := by
      calc
        _ = (b⁻¹*b)*(b*(E (b*x)*deriv (F (b*x)) (b*v))) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hb.ne',one_mul]
    rw [K]
    linear_combination b*H
  · intro x
    rw [hρ]
    convert ((hE (b*x)).comp x ((hasDerivAt_id x).const_mul b)).const_mul b⁻¹ using 1
    field_simp
  · intro x
    funext v
    change b*F (b*(x+T)) (b*v)=b*F (b*x) (b*v)
    rw [mul_add,hbt,hperF]
  · intro x
    change b⁻¹*E (b*(x+T))=b⁻¹*E (b*x)
    rw [mul_add,hbt,hperE]
  · obtain ⟨x,hx⟩ := hne
    refine ⟨x/b,?_⟩
    change b⁻¹*E (b*(x/b)) ≠ 0
    rw [mul_div_cancel₀ _ hb.ne']
    exact mul_ne_zero (inv_ne_zero hb.ne') hx
  · intro p hp H
    have H' : Function.Periodic E (b*p) := by
      intro z
      have Q := H (z/b)
      change b⁻¹*E (b*(z/b+p)) = b⁻¹*E (b*(z/b)) at Q
      rw [mul_add,mul_div_cancel₀ _ hb.ne'] at Q
      exact mul_left_cancel₀ (inv_ne_zero hb.ne') Q
    have L := hmin _ (mul_pos hb hp) H'
    exact le_of_mul_le_mul_left (hbt.symm ▸ L) hb
  · have H : ContDiff ℝ 1 (fun z : ℝ×ℝ => (b*z.1,b*z.2)) := by fun_prop
    exact contDiff_const.mul (hCF.comp H)
  · have H : ContDiff ℝ 1 (fun x : ℝ => b*x) := by fun_prop
    exact contDiff_const.mul (hCE.comp H)
  · change (∫ x in (0:ℝ)..T, b⁻¹*E (b*x))=0
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left E hb.ne']
    simp [hbt,hmean]
  · intro x
    change Integrable (fun v => (1+v^2)*(b*F (b*x) (b*v)))
    have I := ((henergy (b*x)).comp_mul_left' hb.ne').const_mul ((1+b⁻¹^2)*b)
    apply I.mono'
    · have H := hCF.continuous.comp (show Continuous (fun v : ℝ => (b*x,b*v)) by fun_prop)
      exact ((continuous_const.add (continuous_id.pow 2)).mul (continuous_const.mul H)).aestronglyMeasurable
    · refine .of_forall fun v => ?_
      rw [Real.norm_of_nonneg (by exact mul_nonneg (by positivity) (mul_nonneg hb.le (hp _ _).le))]
      have X : 1+v^2 ≤ (1+b⁻¹^2)*(1+(b*v)^2) := by
        have Q : b⁻¹*(b*v)=v := by rw [←mul_assoc,inv_mul_cancel₀ hb.ne',one_mul]
        have R := congrArg (fun t : ℝ => t^2) Q
        simp only [mul_pow] at R
        nlinarith [sq_nonneg (b⁻¹),sq_nonneg (b*v)]
      nlinarith [mul_le_mul_of_nonneg_right X (mul_nonneg hb.le (hp (b*x) (b*v)).le)]

theorem exact_prescribed_period (g : 𝓢(ℝ,ℝ)) {q : ℝ} (hq : 0<q)
    (hf : ∀ v, |v|<q → g v=g 0) (hp : ∀ v, 0<g v)
    (hm : (∫ v, g v)=1) (hLam : 0<dielectric g) (T : ℝ) (hT : 0<T) :
    ∃ F E, ClassicalWave F E T := by
  let k := Real.sqrt (dielectric g)
  have hk : 0<k := Real.sqrt_pos.2 hLam
  obtain ⟨F,E,P,hP,hw⟩ := actual_unscaled g hq hk hf hp hm (Real.sq_sqrt hLam.le).symm
  exact ⟨_,_,rescale_prescribed hP hT hw⟩

end BGKEnergyOrbit
