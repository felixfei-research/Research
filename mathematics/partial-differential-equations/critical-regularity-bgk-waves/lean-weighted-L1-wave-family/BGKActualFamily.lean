import BGKRealization
import BGKControlledOrbit
import BGKProfileConvergence

noncomputable section
namespace BGKEnergyOrbit
open MeasureTheory Set Filter
open scoped Topology SchwartzMap

theorem wave_from_actual_oscillator (g : 𝓢(ℝ,ℝ)) {q : ℝ} (hq : 0<q)
    (hf : ∀ v, |v|<q → g v=g 0) (hp : ∀ v, 0<g v)
    {φ E : ℝ → ℝ} {P : ℝ} (hb : ∀ x, |φ x|<q^2/4)
    (hφ : ∀ x, HasDerivAt φ (-E x) x)
    (hE : ∀ x, HasDerivAt E (-response g (φ x)) x)
    (hperφ : Function.Periodic φ P) (hperE : Function.Periodic E P)
    (hne : ∃ x, E x≠0) (hmin : ∀ p>0, Function.Periodic E p → P≤p) :
    ClassicalWave (fun x => signedBranch g (φ x)) E P := by
  have Hc : Continuous (response g) := continuous_iff_continuousAt.mpr
    (fun y => (response_deriv g hq hf y).2.continuousAt)
  let F := fun x => signedBranch g (φ x)
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,hperE,hne,hmin,?_ ,?_ ,?_ ,?_⟩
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


theorem actual_weighted_L1_wave_family (g : 𝓢(ℝ,ℝ)) {q : ℝ}
    (hq : 0<q) (hf : ∀ v, |v|<q → g v=g 0) (hp : ∀ v, 0<g v)
    (hm : (∫ v, g v)=1) (hLam : 0<dielectric g) :
    let T := 2*Real.pi/Real.sqrt (dielectric g)
    ∃ a₀>0, ∃ F : ℝ → ℝ → ℝ → ℝ, ∃ E : ℝ → ℝ → ℝ, ∃ P : ℝ → ℝ,
    ∃ F₀ : ℝ → ℝ → ℝ → ℝ, ∃ E₀ : ℝ → ℝ → ℝ,
      Tendsto P (𝓝 0) (𝓝 T) ∧
      (∀ a ∈ Ioo 0 a₀, 0<P a ∧ ClassicalWave (F₀ a) (E₀ a) (P a) ∧
        ClassicalWave (F a) (E a) T ∧
        (∀ x v, F a x v=(P a/T) * F₀ a ((P a/T)*x) ((P a/T)*v)) ∧
        (∀ x, E a x=(P a/T)⁻¹ * E₀ a ((P a/T)*x))) ∧
      (∀ ε>0, ∀ᶠ a in 𝓝[>] (0:ℝ),
        ∀ x, (∫ v, (1+v^2)*|F a x v-g v|) < ε ∧ |E a x|<ε) := by
  let k := Real.sqrt (dielectric g)
  let T := 2*Real.pi/k
  have hk : 0<k := Real.sqrt_pos.2 hLam
  have hT : 0<T := div_pos (mul_pos (by norm_num) Real.pi_pos) hk
  obtain ⟨h0,hd⟩ := dielectric_response g hq hf hm
  have hkk : k^2=dielectric g := Real.sq_sqrt hLam.le
  rw [←hkk] at hd
  have hc : Continuous (response g) := continuous_iff_continuousAt.mpr
    (fun y => (response_deriv g hq hf y).2.continuousAt)
  obtain ⟨r,hr,hrr,e,he0,he,J,hJ,hJp,hJd,hrel⟩ :=
    well_chart_core hk (by positivity : 0<q^2/4) hc h0 hd
  have hJ0 := clockJ_zero hk hr hc h0 hd e he0 he J hJd
  have hsymm0 : e.symm 0=0 := by simpa only [he0] using e.symm_apply_apply (0:ℝ)
  let P := phasePeriod J k
  have hPlim : Tendsto P (𝓝 0) (𝓝 T) := phasePeriod_tendsto hk hJ hJ0
  have erp : 0<e r := he0 ▸ e.strictMono hr
  have ern : e (-r)<0 := he0 ▸ e.strictMono (neg_lt_zero.mpr hr)
  let a₀ := min (-e (-r)) (e r)/2
  have ha₀ : 0<a₀ := div_pos (lt_min (neg_pos.mpr ern) erp) (by norm_num)
  have W (a : Ioo (0:ℝ) a₀) :
      ∃ φ U : ℝ → ℝ, 0<P a ∧
        (∀ x, |U x|≤a.1*k) ∧ (∀ x, φ x ∈ e.symm '' Icc (-a.1) a.1) ∧
        ClassicalWave (fun x => signedBranch g (φ x)) U (P a) := by
    have hImg (z : ℝ) (hz : z ∈ Icc (-a.1) a.1) : e.symm z ∈ Icc (-r) r := by
      have hA := a.2.2
      dsimp [a₀] at hA
      refine ⟨e.le_symm_apply.mpr ?_,e.symm_apply_le.mpr ?_⟩
      · linarith [min_le_left (-e (-r)) (e r),hz.1]
      · linarith [min_le_right (-e (-r)) (e r),hz.2]
    obtain ⟨z₀,hz₀,hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.2 (by linarith [a.2.1] : -a.1≤a.1)) hJ.continuousOn
    obtain ⟨φ,U,p,hp₀,hpP,hU,hrange,hφ,hE,hperφ,hperE,hne,hminP⟩ :=
      controlled_conjugate_oscillator a.2.1 hk (hJp z₀) hJ hmin (fun z _ => hJd z)
        (e.symm.strictMono.strictMonoOn _) (fun z hz => hrel z (hImg z hz))
    have hb (x) : |φ x|<q^2/4 := by
      obtain ⟨z,hz,hez⟩ := hrange x
      rw [←hez]
      exact (abs_le.mpr (hImg z hz)).trans_lt hrr
    dsimp only [P]
    rw [←hpP]
    exact ⟨φ,U,hp₀,hU,hrange,wave_from_actual_oscillator g hq hf hp hb
      hφ hE hperφ hperE hne hminP⟩
  choose φ U hP hU hrange hW using W
  let b := fun a => P a/T
  let F := fun a x v => if h : a∈Ioo 0 a₀ then
    b a * signedBranch g (φ ⟨a,h⟩ (b a*x)) (b a*v) else g v
  let E := fun a x => if h : a∈Ioo 0 a₀ then (b a)⁻¹ * U ⟨a,h⟩ (b a*x) else 0
  let F₀ := fun a x v => if h : a∈Ioo 0 a₀ then signedBranch g (φ ⟨a,h⟩ x) v else g v
  let E₀ := fun a x => if h : a∈Ioo 0 a₀ then U ⟨a,h⟩ x else 0
  refine ⟨a₀,ha₀,F,E,P,F₀,E₀,hPlim,?_ ,?_⟩
  · intro a ha
    refine ⟨hP ⟨a,ha⟩,?_ ,?_ ,?_ ,?_⟩
    · simpa only [F₀,E₀,dif_pos ha] using hW ⟨a,ha⟩
    · simpa only [F,E,dif_pos ha,b] using rescale_prescribed (hP ⟨a,ha⟩) hT (hW ⟨a,ha⟩)
    · intro x v
      simp only [F,F₀,dif_pos ha,b]
      rfl
    · intro x
      simp only [E,E₀,dif_pos ha,b]
      rfl
  · intro ε hε
    have hbLim : Tendsto b (𝓝 (0:ℝ)) (𝓝 1) := by
      simpa [b,hT.ne'] using hPlim.div_const T
    obtain ⟨ρ,hρ,hGap⟩ := Metric.mem_nhds_iff.mp
      ((weighted_gap_tendsto g).eventually (Iio_mem_nhds hε))
    obtain ⟨η,hη,hPhi⟩ := Metric.continuousAt_iff.mp
      (e.symm.continuous.continuousAt (x:=(0:ℝ))) ρ hρ
    have hsmall : ∀ᶠ a : ℝ in 𝓝[>] 0,
        0<a ∧ a<a₀ ∧ a<η ∧ |b a-1|<ρ ∧ 1/2<b a ∧ a<ε/(2*k) := by
      have L (s : ℝ) (hs : 0<s) : ∀ᶠ a : ℝ in 𝓝[>] 0, a<s :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs)
      have H : ∀ᶠ a : ℝ in 𝓝[>] 0, |b a-1|<ρ := by
        exact (hbLim.mono_left nhdsWithin_le_nhds).eventually
          ((show IsOpen {x : ℝ | |x-1|<ρ} from isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa))
      have H' : ∀ᶠ a : ℝ in 𝓝[>] 0, (1/2:ℝ)<b a :=
        (hbLim.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds (by norm_num))
      exact (show ∀ᶠ a : ℝ in 𝓝[>] 0, 0<a from self_mem_nhdsWithin).and ((L a₀ ha₀).and ((L η hη).and (H.and (H'.and
        (L _ (div_pos hε (by positivity)))))))
    filter_upwards [hsmall] with a ha
    intro x
    have h : a∈Ioo 0 a₀ := ⟨ha.1,ha.2.1⟩
    let y := φ ⟨a,h⟩ (b a*x)
    have hy : |y|<ρ := by
      obtain ⟨z,hz,heq⟩ := hrange ⟨a,h⟩ (b a*x)
      have H := hPhi (x:=z) (by
        rw [Real.dist_eq,sub_zero]
        exact (abs_le.2 hz).trans_lt ha.2.2.1)
      rwa [heq,hsymm0,Real.dist_eq,sub_zero] at H
    constructor
    · change (∫ v, (1+v^2)*|F a x v-g v|)<ε
      have H := hGap (show (y,b a)∈ Metric.ball ((0,1):ℝ×ℝ) ρ by
        rw [Metric.mem_ball,Prod.dist_eq, max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero]
        exact ⟨hy,ha.2.2.2.1⟩)
      change weightedGap g (y,b a)<ε at H
      simpa only [weightedGap,F,dif_pos h,y] using H
    · rw [show E a x=(b a)⁻¹ * U ⟨a,h⟩ (b a*x) by simp only [E,dif_pos h],abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (by linarith [ha.2.2.2.2.1] : 0≤b a))]
      have HU := hU ⟨a,h⟩ (b a*x)
      have hInv : (b a)⁻¹≤2 := by
        rw [inv_eq_one_div,div_le_iff₀ (by linarith [ha.2.2.2.2.1] : 0<b a)]
        linarith [ha.2.2.2.2.1]
      have hε' := (lt_div_iff₀ (by positivity : 0<2*k)).mp ha.2.2.2.2.2
      exact (mul_le_mul hInv HU (abs_nonneg _) (by norm_num)).trans_lt (by linarith)

end BGKEnergyOrbit
