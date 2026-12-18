import VirasoroDistanceInfima

noncomputable section
namespace VirasoroDistance
open Set Filter Function MeasureTheory
open scoped ENNReal Topology
open VirasoroCollapse

def waveLift {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0<n) (θ : ℝ) : SmoothLift where
  f := legPhi d n θ
  inv := (refinedLift hd hn θ).symm
  leftInv := (refinedLift hd hn θ).symm_apply_apply
  rightInv := (refinedLift hd hn θ).apply_symm_apply
  smooth := (legPhi_smooth d n θ).of_le le_top
  smoothInv := (legPhi_smooth_inverse hd hn θ).of_le le_top
  jacPos := legPhi_positive hd hn θ
  equivariant := legPhi_periodic d n θ

theorem waveLift_ell {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0<n) (θ x : ℝ) :
    (waveLift hd hn θ).ell x = angularLog d n θ x := by
  unfold SmoothLift.ell waveLift angularLog
  rw [(phi_space_deriv d hn θ x).deriv]

structure WaveSchedule where
  duration : ℝ
  duration_pos : 0<duration
  a : ℝ → ℝ
  θ : ℝ → ℝ
  aT : ℝ → ℝ
  θT : ℝ → ℝ
  aGood : ∀ t, a t ∈ good
  aCont : Continuous a
  θCont : Continuous θ
  aTCont : Continuous aT
  θTCont : Continuous θT
  aDeriv : ∀ t ∈ Ioo 0 duration, HasDerivAt a (aT t) t
  θDeriv : ∀ t ∈ Ioo 0 duration, HasDerivAt θ (θT t) t

def WaveSchedule.phase (p : WaveSchedule) (n : ℕ) (t x : ℝ) := (n:ℝ)*x - p.θ t

def WaveSchedule.waveJac (p : WaveSchedule) (n : ℕ) (t x : ℝ) :=
  1 - p.a t*Real.sin (p.phase n t x)

theorem WaveSchedule.pos (p : WaveSchedule) (n : ℕ) (t x : ℝ) :
    0 < p.waveJac n t x :=
  (by have h := denom_bounds (p.aGood t) (p.phase n t x); unfold waveJac; linarith [h.1])

def WaveSchedule.phiT (p : WaveSchedule) (n : ℕ) (t x : ℝ) :=
  p.aT t/(n:ℝ)*Real.cos (p.phase n t x) +
    p.a t/(n:ℝ)*(Real.sin (p.phase n t x)*p.θT t)

def WaveSchedule.logT (p : WaveSchedule) (n : ℕ) (t x : ℝ) :=
  (-p.aT t*Real.sin (p.phase n t x) + p.a t*(Real.cos (p.phase n t x)*p.θT t)) /
    p.waveJac n t x

def WaveSchedule.logX (p : WaveSchedule) (n : ℕ) (t x : ℝ) :=
  (-p.a t*(n:ℝ)*Real.cos (p.phase n t x))/p.waveJac n t x

theorem WaveSchedule.phase_cont (p : WaveSchedule) (n : ℕ) :
    Continuous (fun q : ℝ × ℝ => p.phase n q.1 q.2) := by
  unfold phase
  exact (continuous_const.mul continuous_snd).sub (p.θCont.comp continuous_fst)

theorem WaveSchedule.jac_cont (p : WaveSchedule) (n : ℕ) :
    Continuous (fun q : ℝ × ℝ => p.waveJac n q.1 q.2) := by
  unfold waveJac
  exact continuous_const.sub ((p.aCont.comp continuous_fst).mul (Real.continuous_sin.comp (p.phase_cont n)))

theorem WaveSchedule.logT_cont (p : WaveSchedule) (n : ℕ) :
    Continuous (fun q : ℝ × ℝ => p.logT n q.1 q.2) := by
  unfold logT
  apply Continuous.div _ (p.jac_cont n) (fun q => (p.pos n q.1 q.2).ne')
  exact (((p.aTCont.comp continuous_fst).neg).mul (Real.continuous_sin.comp (p.phase_cont n))).add
    ((p.aCont.comp continuous_fst).mul ((Real.continuous_cos.comp (p.phase_cont n)).mul (p.θTCont.comp continuous_fst)))

theorem WaveSchedule.logX_cont (p : WaveSchedule) (n : ℕ) :
    Continuous (fun q : ℝ × ℝ => p.logX n q.1 q.2) := by
  unfold logX
  apply Continuous.div _ (p.jac_cont n) (fun q => (p.pos n q.1 q.2).ne')
  exact (((p.aCont.comp continuous_fst).neg).mul continuous_const).mul (Real.continuous_cos.comp (p.phase_cont n))

theorem WaveSchedule.logT_periodic (p : WaveSchedule) (n : ℕ) (t : ℝ) :
    Periodic (p.logT n t) turn := by
  intro x
  have E : p.phase n t (x+turn) = p.phase n t x + (n:ℝ)*(2*Real.pi) := by
    unfold phase turn
    ring
  have S := Real.sin_add_nat_mul_two_pi (p.phase n t x) n
  have C := Real.cos_add_nat_mul_two_pi (p.phase n t x) n
  simp only [logT,waveJac,E,S,C]

theorem WaveSchedule.phiT_exact (p : WaveSchedule) {n : ℕ} (hn : 0<n)
    {t : ℝ} (ht : t ∈ Ioo 0 p.duration) (x : ℝ) :
    HasDerivAt (fun r => legPhi (p.a r) n (p.θ r) x) (p.phiT n t x) t := by
  have H := (p.θDeriv t ht).const_sub ((n:ℝ)*x)
  have G := ((p.aDeriv t ht).div_const (n:ℝ)).mul H.cos
  have E := G.const_add x
  convert E using 1
  unfold phiT phase
  ring

theorem WaveSchedule.logT_exact (p : WaveSchedule) (n : ℕ)
    {t : ℝ} (ht : t ∈ Ioo 0 p.duration) (x : ℝ) :
    HasDerivAt (fun r => angularLog (p.a r) n (p.θ r) x) (p.logT n t x) t := by
  have H := (p.θDeriv t ht).const_sub ((n:ℝ)*x)
  have G := ((p.aDeriv t ht).mul H.sin).const_sub (1:ℝ)
  have E := G.log (p.pos n t x).ne'
  convert E using 1
  unfold logT waveJac phase
  dsimp
  ring

def WaveSchedule.leg (p : WaveSchedule) {n : ℕ} (hn : 0<n) : BaseLeg where
  duration := p.duration
  duration_pos := p.duration_pos
  lift t := waveLift (p.aGood t) hn (p.θ t)
  phiT := p.phiT n
  ellT := p.logT n
  ellX := p.logX n
  phi_cont := by
    apply Continuous.continuousOn
    change Continuous (fun q : ℝ × ℝ => legPhi (p.a q.1) n (p.θ q.1) q.2)
    unfold legPhi
    exact continuous_snd.add (((p.aCont.comp continuous_fst).div_const _).mul (Real.continuous_cos.comp (p.phase_cont n)))
  ell_cont := by
    simp_rw [waveLift_ell]
    exact ((p.jac_cont n).log (fun q => (p.pos n q.1 q.2).ne')).continuousOn
  phiT_cont := by
    apply Continuous.continuousOn
    unfold WaveSchedule.phiT
    exact (((p.aTCont.comp continuous_fst).div_const _).mul (Real.continuous_cos.comp (p.phase_cont n))).add
      (((p.aCont.comp continuous_fst).div_const _).mul
        ((Real.continuous_sin.comp (p.phase_cont n)).mul (p.θTCont.comp continuous_fst)))
  ellT_cont := (p.logT_cont n).continuousOn
  ellX_cont := (p.logX_cont n).continuousOn
  ellT_periodic t _ := p.logT_periodic n t
  ellX_exact t _ x := by
    have H := log_space_deriv (p.aGood t) n (p.θ t) x
    change HasDerivAt (fun y => (waveLift (p.aGood t) hn (p.θ t)).ell y) _ x
    simp_rw [waveLift_ell]
    convert H using 1
    unfold logX waveJac phase shapeDerivative
    ring
  phiT_exact _ ht x := p.phiT_exact hn ht x
  ellT_exact _ ht x := by
    change HasDerivAt (fun r => (waveLift (p.aGood r) hn (p.θ r)).ell x) _ _
    simp_rw [waveLift_ell]
    exact p.logT_exact n ht x

#print axioms WaveSchedule.leg
end VirasoroDistance
end

noncomputable section
namespace VirasoroDistance
open Set Filter Function MeasureTheory
open scoped ENNReal Topology
open VirasoroCollapse

def upSchedule {d : ℝ} (hd : d ∈ good) : WaveSchedule where
  duration := 1
  duration_pos := by norm_num
  a t := d*clip t
  θ _ := 0
  aT _ := d
  θT _ := 0
  aGood t := amp_mem hd (clip_range t).1 (clip_range t).2
  aCont := continuous_const.mul (continuous_const.max (continuous_const.min continuous_id))
  θCont := continuous_const
  aTCont := continuous_const
  θTCont := continuous_const
  aDeriv t ht := by
    have E : (fun r => d*clip r) =ᶠ[𝓝 t] (fun r => d*r) :=
      Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) (fun r hr => by change d*clip r = d*r; rw [clip_of_mem hr])
    exact (((hasDerivAt_id t).const_mul d).congr_deriv (by simp)).congr_of_eventuallyEq E
  θDeriv t _ := hasDerivAt_const t 0

def angularSchedule {d : ℝ} (hd : d ∈ good) : WaveSchedule where
  duration := turn
  duration_pos := by unfold turn; positivity
  a _ := d
  θ t := t
  aT _ := 0
  θT _ := 1
  aGood _ := hd
  aCont := continuous_const
  θCont := continuous_id
  aTCont := continuous_const
  θTCont := continuous_const
  aDeriv t _ := hasDerivAt_const t d
  θDeriv t _ := hasDerivAt_id t

def upLeg {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0<n) : BaseLeg := (upSchedule hd).leg hn
def angularLeg {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0<n) : BaseLeg := (angularSchedule hd).leg hn

theorem upLeg_endpoint {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0<n)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    ((upLeg hd hn).lift t).f = upPhi d n t := by
  change legPhi (d*clip t) n 0 = _
  rw [clip_of_mem ht]
  rfl

theorem upLeg_drift {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0<n)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (upLeg hd hn).drift t = radialVelocity d n t := by
  rw [radialVelocity_actual hd ht]
  unfold BaseLeg.drift centerDrift
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  congr 1
  · rw [(upLog_time_deriv hd ht n x).deriv]
    simp [upLeg,WaveSchedule.leg,WaveSchedule.logT,WaveSchedule.waveJac,WaveSchedule.phase,
      upSchedule,clip_of_mem ht]
  · have H := log_space_deriv (amp_mem hd ht.1 ht.2) n 0 x
    change (upSchedule hd).logX n t x = deriv (upLog d n t) x
    change (upSchedule hd).logX n t x = deriv (angularLog (d*t) n 0) x
    rw [H.deriv]
    unfold WaveSchedule.logX WaveSchedule.waveJac WaveSchedule.phase shapeDerivative
    simp [upSchedule,clip_of_mem ht]
    ring

theorem angularLeg_drift {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0<n) (t : ℝ) :
    (angularLeg hd hn).drift t = angularVelocity d n t := by
  rw [angularVelocity_actual hd n t]
  unfold BaseLeg.drift centerDrift
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [(log_angle_deriv hd n t x).deriv,(log_space_deriv hd n t x).deriv]
  unfold angularLeg WaveSchedule.leg WaveSchedule.logT WaveSchedule.logX
    WaveSchedule.waveJac WaveSchedule.phase shapeDerivative angularSchedule
  dsimp only
  ring

theorem upLeg_euler {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0<n)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (upLeg hd hn).euler t = radFun hd n t := by
  let p := upLeg hd hn
  funext y
  obtain ⟨x,rfl⟩ := (p.lift t).rightInv.surjective y
  change ((p.phiT t ((p.lift t).inv ((p.lift t).f x)) : ℝ) : ℂ) =
    radFun hd n t ((p.lift t).f x)
  rw [(p.lift t).leftInv x]
  have hP : (p.lift t).f = upPhi d n t := upLeg_endpoint hd hn ht
  rw [hP]
  have H := up_eulerian hd hn ht x
  have J : HasDerivAt (fun z => upPhi d n z x) (p.phiT t x) t := by
    have D := ((((hasDerivAt_id t).const_mul d).div_const (n:ℝ)).mul_const
      (Real.cos ((n:ℝ)*x))).const_add x
    simpa [upPhi,legPhi,p,upLeg,WaveSchedule.leg,WaveSchedule.phiT,WaveSchedule.phase,upSchedule] using D
  apply Complex.ext
  · simpa using J.unique H
  · simp [radFun,faster,p₁,← Complex.ofReal_mul]

theorem angularLeg_euler {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0<n) (t : ℝ) :
    (angularLeg hd hn).euler t = angFun hd n t := by
  let p := angularLeg hd hn
  funext y
  obtain ⟨x,rfl⟩ := (p.lift t).rightInv.surjective y
  change ((p.phiT t ((p.lift t).inv ((p.lift t).f x)) : ℝ) : ℂ) =
    angFun hd n t ((p.lift t).f x)
  rw [(p.lift t).leftInv x]
  change (((angularSchedule hd).phiT n t x : ℝ) : ℂ) = angFun hd n t (legPhi d n t x)
  unfold angFun faster p₂
  dsimp only
  rw [euler_phase hd hn]
  simp [WaveSchedule.phiT,WaveSchedule.phase,angularSchedule,Complex.ofReal_mul]

lemma faster_finite {f : ℝ → ℂ} (hf : Continuous f) (hp : Periodic f period)
    {n : ℕ} (hn : 0<n) (θ s : ℝ) (h₀ : 0≤s) (hs : s<3/2)
    (hc : ∀ k : ℤ, ‖coeff f k‖ ≤ 24/(1+(k:ℝ)^2)) :
    normSq s (faster f n θ) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (summable_weight s h₀ hs).tsum_ofReal_ne_top)
    (faster_normSq_bound hf hp hn θ s 24 h₀ hs (by norm_num) hc)

theorem radFun_finite {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0<n) (t s : ℝ)
    (h₀ : 0≤s) (hs : s<3/2) : normSq s (radFun hd n t) ≠ ∞ := by
  let hp := amp_mem hd (clip_range t).1 (clip_range t).2
  unfold radFun
  rw [normSq_mul_const]
  apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  exact faster_finite (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (liftIso hp).symm.continuous))
    (fun x => congrArg Complex.ofReal (p₁_periodic hp x)) hn 0 s h₀ hs
    (fun k => (profile_decay hp k).1)

theorem angFun_finite {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0<n) (t s : ℝ)
    (h₀ : 0≤s) (hs : s<3/2) : normSq s (angFun hd n t) ≠ ∞ := by
  unfold angFun
  rw [normSq_mul_const]
  apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  exact faster_finite (Complex.continuous_ofReal.comp (Real.continuous_sin.comp (liftIso hd).symm.continuous))
    (fun x => congrArg Complex.ofReal (p₂_periodic hd x)) hn t s h₀ hs
    (fun k => (profile_decay hd k).2)

#print axioms upLeg_euler
#print axioms angularLeg_euler
end VirasoroDistance
end

noncomputable section
namespace VirasoroDistance
open Set Filter Function MeasureTheory
open scoped ENNReal Topology
open VirasoroCollapse

theorem up_length_eq {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0<n) {s : ℝ}
    (h₀ : 0≤s) (hs : s<3/2) :
    (upLeg hd hn).length s = ∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal (speed s (radFun hd n t)) := by
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  simp only [BaseLeg.baseSpeed,upLeg_euler hd hn ht,radFun_finite hd hn t s h₀ hs,if_false,speed]

theorem angular_length_eq {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0<n) {s : ℝ}
    (h₀ : 0≤s) (hs : s<3/2) :
    (angularLeg hd hn).length s = ∫⁻ t in Icc (0:ℝ) turn, ENNReal.ofReal (speed s (angFun hd n t)) := by
  apply lintegral_congr
  intro t
  simp only [BaseLeg.baseSpeed,angularLeg_euler hd hn t,angFun_finite hd hn t s h₀ hs,if_false,speed]

theorem downFun_eq_reverse {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0<n)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    downFun hd n t = fun x => -radFun hd n (1-t) x := by
  have hrev : 1-t ∈ Icc (0:ℝ) 1 := reverse_mem_Icc ht
  have E (x : ℝ) : downPhi d n t x = upPhi d n (1-t) x := by
    unfold downPhi upPhi legPhi
    simp [period,Real.cos_sub_two_pi]
  funext y
  obtain ⟨x,hx⟩ := (waveLift (amp_mem hd hrev.1 hrev.2) hn 0).rightInv.surjective y
  have hy : upPhi d n (1-t) x = y := hx
  rw [← hy]
  have H := (up_eulerian hd hn hrev x).comp t ((hasDerivAt_id t).const_sub 1)
  have F := down_eulerian hd hn ht x
  have G : HasDerivAt (fun u => upPhi d n (1-u) x) ((downFun hd n t (upPhi d n (1-t) x)).re) t := by
    have Eq : (fun u => downPhi d n u x) = fun u => upPhi d n (1-u) x := by
      funext u
      unfold downPhi upPhi legPhi
      simp [period,Real.cos_sub_two_pi]
    rw [← Eq,← E]
    exact F
  have R := G.unique H
  apply Complex.ext
  · simpa using R
  · simp [downFun,radFun,faster,p₁,← Complex.ofReal_mul]

theorem wave_round_length {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0<n) {s : ℝ}
    (h₀ : 0≤s) (hs : s<3/2) :
    (upLeg hd hn).length s + (angularLeg hd hn).length s + (upLeg hd hn).length s =
      loopLength hd n s := by
  rw [up_length_eq hd hn h₀ hs,angular_length_eq hd hn h₀ hs]
  unfold loopLength
  congr 1
  rw [← reversal_lintegral 1 (fun t => ENNReal.ofReal (speed s (radFun hd n t)))]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  rw [downFun_eq_reverse hd hn ht]
  unfold speed
  rw [normSq_neg]

theorem upLeg_start {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0<n) :
    (upLeg hd hn).lift 0 = SmoothLift.idLift := by
  apply SmoothLift.ext_f
  rw [upLeg_endpoint hd hn (by norm_num)]
  exact funext (fun x => (loop_gluing d n x).1)

theorem upLeg_join {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0<n) :
    (upLeg hd hn).lift 1 = (angularLeg hd hn).lift 0 := by
  apply SmoothLift.ext_f
  rw [upLeg_endpoint hd hn (by norm_num)]
  exact funext (fun x => (loop_gluing d n x).2.1)

theorem angularLeg_closed {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0<n) :
    (angularLeg hd hn).lift turn = (angularLeg hd hn).lift 0 := by
  apply SmoothLift.ext_f
  funext x
  change legPhi d n turn x = legPhi d n 0 x
  unfold legPhi turn
  simp

theorem angularLeg_increment {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0<n) :
    (∫ t in (0:ℝ)..turn, (angularLeg hd hn).drift t) = centralLoop d n := by
  simp_rw [angularLeg_drift hd hn]
  rw [centralLoop_eq hd hn]
  simp_rw [angularVelocity_eq hd hn]
  unfold turn
  rw [intervalIntegral.integral_const]
  norm_num [smul_eq_mul, mul_comm]
  ring

#print axioms wave_round_length
#print axioms angularLeg_increment
end VirasoroDistance
end

noncomputable section
namespace VirasoroDistance
open Set Filter Function MeasureTheory
open scoped ENNReal Topology
open VirasoroCollapse

theorem reverse_drift_integral (p : BaseLeg) :
    (∫ t in (0:ℝ)..p.duration, p.reverse.drift t) =
      -(∫ t in (0:ℝ)..p.duration, p.drift t) := by
  simp_rw [p.reverse_drift]
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_comp_sub_left]
  simp

theorem actual_standard_loop {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0<n) {s : ℝ}
    (h₀ : 0≤s) (hs : s<3/2) :
    ∃ P : CentralPath (SmoothLift.idLift,0) (SmoothLift.idLift,centralLoop d n),
      P.length s = loopLength hd n s := by
  let u := upLeg hd hn
  let c := angularLeg hd hn
  let w := u.reverse
  let a := u.horizontal 0
  let b := c.horizontal (a.A 1)
  let e := w.horizontal (b.A turn)
  have H₁ : a.finish = b.start := by
    apply Prod.ext
    · exact upLeg_join hd hn
    · simp [CentralLeg.start,CentralLeg.finish,b,BaseLeg.horizontal]
      rfl
  have H₂ : b.finish = e.start := by
    apply Prod.ext
    · change c.lift turn = u.lift (1-0)
      rw [sub_zero,angularLeg_closed hd hn,upLeg_join hd hn]
    · simp [CentralLeg.start,CentralLeg.finish,e,BaseLeg.horizontal]
      rfl
  have H₀ : a.start = (SmoothLift.idLift,0) := by
    apply Prod.ext
    · exact upLeg_start hd hn
    · simp [CentralLeg.start,a,BaseLeg.horizontal]
  have H₃ : e.finish = (SmoothLift.idLift,centralLoop d n) := by
    apply Prod.ext
    · change u.lift (1-1) = _
      rw [sub_self,upLeg_start hd hn]
    · change ((0+∫ t in (0:ℝ)..1,u.drift t)+∫ t in (0:ℝ)..turn,c.drift t)+
        (∫ t in (0:ℝ)..1,w.drift t) = _
      have h := reverse_drift_integral u
      change (∫ t in (0:ℝ)..1,w.drift t) = -(∫ t in (0:ℝ)..1,u.drift t) at h
      rw [h,angularLeg_increment hd hn]
      ring
  refine ⟨(CentralPath.three a b e H₁ H₂).castEnds H₀ H₃,?_⟩
  rw [CentralPath.castEnds_length,CentralPath.three_length]
  change (u.horizontal 0).length s+(c.horizontal (a.A 1)).length s+
    (w.horizontal (b.A turn)).length s = _
  rw [u.horizontal_sameLength,c.horizontal_sameLength,w.horizontal_sameLength]
  have R : w.length s = u.length s := by
    let h := u.horizontal 0
    have J := h.reverse_sameLength s
    rw [u.horizontal_sameLength] at J
    have E : h.reverse.length s = w.length s := by
      unfold CentralLeg.length BaseLeg.length
      apply lintegral_congr
      intro t
      unfold CentralLeg.speed BaseLeg.baseSpeed
      have EQ : h.reverse.At t-h.reverse.base.drift t = 0 := by
        change -u.drift (u.duration-t)-u.reverse.drift t = _
        rw [u.reverse_drift,sub_self]
      change (if VirasoroCollapse.normSq s (w.euler t)=∞ then ∞ else
        ENNReal.ofReal (Real.sqrt ((VirasoroCollapse.normSq s (w.euler t)).toReal +
          (h.reverse.At t-h.reverse.base.drift t)^2))) = _
      simp [EQ]
    exact E.symm.trans J
  rw [R]
  exact wave_round_length hd hn h₀ hs

def CentralPath.shift {a b : CenterPoint} (B : ℝ) :
    CentralPath a b → CentralPath (a.1,a.2+B) (b.1,b.2+B)
  | .nil _ => .nil _
  | .step l tail => .step (l.shift B) (tail.shift B)

theorem CentralPath.shift_length {a b : CenterPoint} (P : CentralPath a b) (B s : ℝ) :
    (P.shift B).length s = P.length s := by
  induction P with
  | nil => rfl
  | step l tail IH =>
    change (l.shift B).length s+(tail.shift B).length s = l.length s+tail.length s
    rw [IH,l.shift_length]

theorem actual_short_central_loop (s A ε : ℝ) (h₀ : 0≤s) (hs : s<3/2) (he : 0<ε) :
    ∃ P : CentralPath (SmoothLift.idLift,0) (SmoothLift.idLift,A),
      P.length s < ENNReal.ofReal ε := by
  obtain ⟨n,hn,d,hd,reverse,hA,hL⟩ := central_fiber_collapse s A h₀ hs ε he
  obtain ⟨P,hP⟩ := actual_standard_loop hd hn h₀ hs
  by_cases H : reverse
  · have HR : A = -centralLoop d n := by
      subst reverse
      simpa [rev_centralLoop] using hA.symm
    let Q := P.reverse.shift (-centralLoop d n)
    have Q₀ : (SmoothLift.idLift,centralLoop d n + -centralLoop d n) = (SmoothLift.idLift,0) := by simp
    have Q₁ : (SmoothLift.idLift,0 + -centralLoop d n) = (SmoothLift.idLift,A) := by simp [HR]
    refine ⟨Q.castEnds Q₀ Q₁,?_⟩
    rw [CentralPath.castEnds_length,CentralPath.shift_length,CentralPath.reverse_length,hP]
    subst reverse
    simpa [rev_loopLength] using hL
  · have HR : centralLoop d n = A := by simpa [H] using hA
    have Q₁ : (SmoothLift.idLift,centralLoop d n) = (SmoothLift.idLift,A) := by rw [HR]
    refine ⟨P.castEnds rfl Q₁,?_⟩
    rw [CentralPath.castEnds_length,hP]
    simpa [H] using hL

#print axioms actual_short_central_loop
end VirasoroDistance
end
