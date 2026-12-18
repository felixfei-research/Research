import SmoothLegs

noncomputable section
namespace VirasoroDistance
open Set Filter Function MeasureTheory
open scoped ContDiff Topology
open VirasoroCollapse

def waveTimeBump : ContDiffBump (1/2:ℝ) :=
  ⟨1/2, 1, by norm_num, by norm_num⟩

theorem waveTimeBump_on {t : ℝ} (ht : t ∈ Icc 0 1) : waveTimeBump t = 1 := by
  apply waveTimeBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  exact ⟨by change -(1/2:ℝ) ≤ _; linarith [ht.1], by change _ ≤ (1/2:ℝ); linarith [ht.2]⟩

theorem waveTimeAmp_bound {d : ℝ} (hd : d ∈ good) (t : ℝ) :
    |d*t*waveTimeBump t| ≤ 3/4 := by
  have d0 : 0 ≤ d := hd.1
  have d1 : d ≤ 1/2 := hd.2
  have U : 0≤waveTimeBump t := waveTimeBump.nonneg
  by_cases H : dist t (1/2:ℝ) < 1
  · rw [Real.dist_eq, abs_lt] at H
    have ht : |t| ≤ 3/2 := abs_le.mpr ⟨by linarith [H.1],by linarith [H.2]⟩
    rw [abs_mul,abs_mul,abs_of_nonneg d0,abs_of_nonneg U]
    calc d * |t| * waveTimeBump t ≤ (1/2:ℝ)*(3/2)*1 :=
          mul_le_mul (mul_le_mul d1 ht (abs_nonneg _) (by norm_num)) waveTimeBump.le_one U (by norm_num)
      _ = _ := by norm_num
  · have Z := waveTimeBump.zero_of_le_dist (show waveTimeBump.rOut ≤ dist t (1/2:ℝ) from le_of_not_gt H)
    norm_num [Z]

theorem waveSmoothFrom {p : WaveSchedule} {n : ℕ} (hn : 0<n)
    (a θ aT θT : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (hθ : ContDiff ℝ ∞ θ)
    (haT : ContDiff ℝ ∞ aT) (hθT : ContDiff ℝ ∞ θT)
    (hea : EqOn a p.a (Icc 0 p.duration)) (heθ : EqOn θ p.θ (Icc 0 p.duration))
    (heaT : EqOn aT p.aT (Icc 0 p.duration)) (heθT : EqOn θT p.θT (Icc 0 p.duration))
    (hb : ∀ t, |a t| ≤ 3/4) : (p.leg hn).JointSmooth := by
  let phase (q : ℝ × ℝ) := (n:ℝ)*q.2 - θ q.1
  let J (q : ℝ × ℝ) := 1-a q.1*Real.sin (phase q)
  have pha : ContDiff ℝ ∞ phase := (contDiff_const.mul contDiff_snd).sub (hθ.comp contDiff_fst)
  have hJ : ContDiff ℝ ∞ J := contDiff_const.sub ((ha.comp contDiff_fst).mul (Real.contDiff_sin.comp pha))
  have posJ (q) : 0 < J q := by
    have X : a q.1 * Real.sin (phase q) ≤ 3/4 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      convert mul_le_mul (hb q.1) (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3/4) using 1
      ring
    change 0 < 1 - _
    linarith
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨fun q => q.2 + a q.1/(n:ℝ)*Real.cos (phase q),?_,?_⟩
    · exact contDiff_snd.add (((ha.comp contDiff_fst).div_const _).mul (Real.contDiff_cos.comp pha))
    · intro q hq
      change q.2 + a q.1/(n:ℝ)*Real.cos (phase q) = legPhi (p.a q.1) n (p.θ q.1) q.2
      simp only [legPhi,phase,hea hq.1,heθ hq.1]
  · refine ⟨fun q => Real.log (J q),hJ.log (fun q => (posJ q).ne'),?_⟩
    intro q hq
    change _ = (waveLift (p.aGood q.1) hn (p.θ q.1)).ell q.2
    rw [waveLift_ell]
    simp [J,phase,angularLog,hea hq.1,heθ hq.1]
  · let T (q : ℝ × ℝ) :=
      (-aT q.1*Real.sin (phase q) + a q.1*(Real.cos (phase q)*θT q.1)) / J q
    have hnum := (((haT.comp contDiff_fst).neg).mul (Real.contDiff_sin.comp pha)).add
      ((ha.comp contDiff_fst).mul ((Real.contDiff_cos.comp pha).mul (hθT.comp contDiff_fst)))
    refine ⟨T,hnum.div hJ (fun q => (posJ q).ne'),?_⟩
    intro q hq
    change T q = p.logT n q.1 q.2
    simp [T,J,phase,WaveSchedule.logT,WaveSchedule.waveJac,WaveSchedule.phase,hea hq.1,heθ hq.1,heaT hq.1,heθT hq.1]
  · let X (q : ℝ × ℝ) := (-a q.1*(n:ℝ)*Real.cos (phase q))/J q
    have hnum : ContDiff ℝ ∞ (fun q : ℝ × ℝ => -a q.1*(n:ℝ)*Real.cos (phase q)) :=
      (((ha.comp contDiff_fst).neg).mul contDiff_const).mul (Real.contDiff_cos.comp pha)
    refine ⟨X,hnum.div hJ (fun q => (posJ q).ne'),?_⟩
    intro q hq
    change X q = p.logX n q.1 q.2
    simp [X,J,phase,WaveSchedule.logX,WaveSchedule.waveJac,WaveSchedule.phase,hea hq.1,heθ hq.1]

theorem upLeg_jointSmooth {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0<n) :
    (upLeg hd hn).JointSmooth := by
  apply waveSmoothFrom hn (fun t => d*t*waveTimeBump t) (fun _ => 0) (fun _ => d) (fun _ => 0)
    ((contDiff_const.mul contDiff_id).mul waveTimeBump.contDiff) contDiff_const contDiff_const contDiff_const
  · intro t ht
    change d*t*waveTimeBump t = d*clip t
    have ht' : t ∈ Icc 0 1 := ht
    rw [waveTimeBump_on ht', clip_of_mem ht', mul_one]
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · exact waveTimeAmp_bound hd

theorem angularLeg_jointSmooth {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0<n) :
    (angularLeg hd hn).JointSmooth := by
  apply waveSmoothFrom hn (fun _ => d) id (fun _ => 0) (fun _ => 1)
    contDiff_const contDiff_id contDiff_const contDiff_const
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  intro t
  rw [abs_of_nonneg hd.1]
  linarith [hd.2]

#print axioms upLeg_jointSmooth
#print axioms angularLeg_jointSmooth
