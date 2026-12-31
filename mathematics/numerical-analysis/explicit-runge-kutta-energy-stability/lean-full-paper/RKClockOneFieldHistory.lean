import RKClockHistory
import Mathlib.Analysis.Calculus.SmoothSeries

namespace RKClockHistory
open Set Metric Filter MeasureTheory RKClockHistoryDual RKClockHistoryExt
open scoped BigOperators InnerProductSpace ContDiff Topology Matrix NNReal Classical ComplexConjugate
noncomputable section
variable {n : ℕ}

section
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
private theorem b2_passive_slope_of_identified_samples
    (A : Tableau n) (t h : ℝ) (u : X) (p q : Fin n → X) (f : ℝ → X → X)
    (hstage : ∀ i, p i = u + h • ∑ j,A.a i j • q j)
    (hf : ∀ i, f (t+A.c i*h) (p i)=q i) (i : Fin n) :
    slope A t h u f i = q i := by
  unfold slope
  have hsi : stage A t h u f i = p i := by
    rw [stage_full,hstage i]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j.val < i.val
    · rw [b2_passive_slope_of_identified_samples A t h u p q f hstage hf j]
    · rw [A.explicit i j (Nat.le_of_not_gt hj),zero_smul,zero_smul]
  rw [hsi,hf]
termination_by i.val

end

theorem classical_order_five_plane_weight_sum (A : Tableau n)
    (hA : classicalOrderAtLeastFivePlane A) : (∑ i,A.b i)=1 := by
  let v : Plane5 := plane5Mk 1 0
  let f : ℝ × Plane5 → Plane5 := fun _ => v
  let u : ℝ → Plane5 := fun s => s • v
  have hu : ∀ s, HasDerivAt u (f (s,u s)) s := by
    intro s
    simpa [u,f] using (hasDerivAt_id s).smul_const v
  obtain ⟨C,ε,hC,hε,hB⟩ := hA f u 0 contDiff_const (Filter.Eventually.of_forall hu)
  apply sub_eq_zero.mp
  apply no_small_nonzero_monomial5 _ C ε hC hε 1 (by decide)
  intro h hh hhε
  have he := hB h hh hhε
  have hStep : step A 0 h (u 0) (fun s x => f (s,x)) = (h*(∑ i,A.b i)) • v := by
    simp only [step,slope,f,u,zero_smul,zero_add,← Finset.sum_smul,smul_smul]
  rw [hStep,zero_add] at he
  have hc := PiLp.norm_apply_le ((h*(∑ i,A.b i)) • v - u h) (0:Fin 2)
  have hv : v 0=1 := by simp [v,plane5Mk]
  have hs : ‖(((h*(∑ i,A.b i)) • v - u h) : Plane5) (0:Fin 2)‖ =
      |((∑ i,A.b i)-1)*h^1| := by
    simp only [u,PiLp.smul_apply,PiLp.sub_apply,hv,Real.norm_eq_abs,smul_eq_mul,mul_one,pow_one]
    congr 1 <;> ring
  exact (by simpa only [hs] using hc.trans he)


section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem bounded_autonomous_violation_from_clocked_actual_samples
    [FiniteDimensional ℝ H]
    (A : Tableau n) (h freq L Ls B C Rx Rz : ℝ)
    (hfreq : 0≤freq) (hLs : 0≤Ls) (hB : 0≤B) (hC : 0≤C)
    (u : H) (x k : Fin n → H)
    (hx : ∀ i, x i=u+h • ∑ j,A.a i j • k j)
    (θ : ClockHilbert H → ℝ) (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hθsupp : ∀ z, 1<dist z (joinClock 1 u) → θ z=0)
    (hRx : Rx≤1/2) (hRz : Rz≤1)
    (K₀ : ℝ≥0)
    (hθL : LipschitzWith K₀ (fun z : ClockHilbert H => θ z • joinClock (Complex.I*z.fst) (0:H)))
    (φ : Set.range A.c → ℂ → ℝ) (g : Set.range A.c → H → H)
    (hφs : ∀ i, ContDiff ℝ ∞ (φ i)) (hgs : ∀ i, ContDiff ℝ ∞ (g i))
    (hφ : ∀ i z, 0≤φ i z ∧ φ i z≤1)
    (hφsup : ∀ i z, Rz < dist z (1:ℂ) → φ i z=0)
    (hGsup : ∀ i y, Rx < dist y u → g i y=0)
    (hφL : ∀ i z w, |φ i z-φ i w| ≤ C*‖z-w‖)
    (hDis : ∀ i j z, φ i z≠0 → φ j z≠0 → i=j)
    (hG : ∀ i y, ‖g i y‖ ≤ B)
    (hGL : ∀ i y z, ‖g i y-g i z‖ ≤ Ls*‖y-z‖)
    (hgsb : ∀ i y, ⟪y,g i y⟫_ℝ ≤ 0)
    (hBudget : freq*(K₀:ℝ)+Ls+(Fintype.card (Set.range A.c):ℝ)*C*B ≤ L)
    (hθone : ∀ i,
      θ (joinClock (stage A 0 h (1:ℂ) (fun _ z => rotateClock freq z) i) (x i))=1)
    (hφone : ∀ i,
      φ ⟨A.c i,Set.mem_range_self i⟩ (stage A 0 h (1:ℂ) (fun _ z => rotateClock freq z) i)=1)
    (hExact : ∀ i, g ⟨A.c i,Set.mem_range_self i⟩ (x i)=k i)
    (hMargin : |‖step A 0 h (1:ℂ) (fun _ z => rotateClock freq z)‖^2-1| <
      ‖u+h • ∑ i,A.b i • k i‖^2-‖u‖^2) :
    ∃ f : ClockHilbert H → ClockHilbert H,
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ (∀ z, 2 < dist z (joinClock 1 u) → f z=0) ∧
      (∀ z, ⟪z,f z⟫_ℝ≤0) ∧
      (∀ z w, ‖f z-f w‖ ≤ L*‖z-w‖) ∧
      ‖joinClock 1 u‖ < ‖step A 0 h (joinClock 1 u) (fun _ z => f z)‖ := by
  classical
  obtain ⟨f,hfs,hfc,hfb,hfL,hfeq⟩ :=
    autonomous_clock_lift_with_quantified_budget θ hθ hθc K₀ hθL freq Ls B C Rx Rz
      hfreq hLs hB hC u φ g hφs hgs hφ hφsup hGsup hφL hDis hG hGL hgsb
  have hSupp (z : ClockHilbert H) (hz : 2 < dist z (joinClock 1 u)) : f z=0 := by
    rw [hfeq, hθsupp z (by linarith),zero_smul]
    have hb : clockStateBlend φ g z=0 := by
      unfold clockStateBlend
      apply Finset.sum_eq_zero
      intro i _
      by_cases hZ : Rz < dist z.fst (1:ℂ)
      · rw [hφsup i z.fst hZ,zero_smul]
      · have hz' : Rx < dist z.snd u := by
          by_contra! hx
          have hd : z-joinClock 1 u=joinClock (z.fst-1) (z.snd-u) := by
            change z-WithLp.toLp 2 (1,u)=_
            rw [← WithLp.toLp_ofLp 2 z,← WithLp.toLp_sub] <;> rfl
          rw [dist_eq_norm,hd] at hz
          have he := joinClock_energy (z.fst-1) (z.snd-u)
          have hclock : ‖z.fst-1‖≤1 := (le_of_not_gt hZ).trans hRz
          have hstate : ‖z.snd-u‖≤1/2 := by simpa only [dist_eq_norm] using hx.trans hRx
          have h1 := (sq_le_sq₀ (norm_nonneg _) (show (0:ℝ)≤1 by norm_num)).mpr hclock
          have h2 := (sq_le_sq₀ (norm_nonneg _) (show (0:ℝ)≤1/2 by norm_num)).mpr hstate
          nlinarith
        rw [hGsup i z.snd hz',smul_zero]
    rw [hb]
    rfl
  refine ⟨f,hfs,hfc,hSupp,hfb,fun z w => (hfL z w).trans
    (mul_le_mul_of_nonneg_right hBudget (norm_nonneg _)),?_⟩
  have hAt (i : Fin n) :
      f (joinClock (stage A 0 h (1:ℂ) (fun _ z => rotateClock freq z) i) (x i)) =
        joinClock (rotateClock freq (stage A 0 h (1:ℂ) (fun _ z => rotateClock freq z) i)) (k i) := by
    rw [hfeq,hθone,one_smul,joinClock_fst]
    congr 1
    unfold clockStateBlend
    simp only [joinClock_fst,joinClock_snd]
    let j : Set.range A.c := ⟨A.c i,Set.mem_range_self i⟩
    rw [Finset.sum_eq_single j]
    · rw [hφone,hExact,one_smul]
    · intro t _ hne
      have hzero : φ t (stage A 0 h (1:ℂ) (fun _ z => rotateClock freq z) i)=0 := by
        by_contra hh
        exact hne (hDis t j _ hh (by simpa only [j,hφone] using (one_ne_zero : (1:ℝ) ≠ 0)))
      simp [hzero]
    · simp
  have henergy := exact_autonomous_clock_energy_increment A h freq u x k f hx hAt
  have hPos := neg_abs_le (‖step A 0 h (1:ℂ) (fun _ z => rotateClock freq z)‖^2-1)
  have hsquares :
      ‖joinClock 1 u‖^2 < ‖step A 0 h (joinClock 1 u) (fun _ z => f z)‖^2 := by linarith
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsquares

end

theorem exact_bounded_smooth_autonomous_growth_of_failed_certificate
    (A : Tableau n) (hred : ReducedKeys A) (hrow : RowSumNodes A)
    (hb : (∑ j,A.b j)=1) (hb2 : (∑ j,A.b j*A.c j)=1/2)
    (h L : ℝ) (hh : 0<h) (hL : 0<L)
    (hNoCert : ¬ ((∀ i, 0≤A.b i) ∧
      ∃ γ : Edges A → ℝ, (∀ e, 0≤γ e) ∧ (certificate A (h*L) γ).PosSemidef)) :
    let H := EuclideanSpace ℝ (Option (Fin n))
    ∃ f : ClockHilbert H → ClockHilbert H,
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ z, 2 < dist z (joinClock 1 (canonicalGroundUnit (Fin n))) → f z=0) ∧ (∀ z, ⟪z,f z⟫_ℝ≤0) ∧
      (∀ z w, ‖f z-f w‖≤L*‖z-w‖) ∧
      ‖joinClock 1 (canonicalGroundUnit (Fin n))‖ <
        ‖step A 0 h (joinClock 1 (canonicalGroundUnit (Fin n))) (fun _ z => f z)‖ := by
  classical
  dsimp only
  let H := EuclideanSpace ℝ (Option (Fin n))
  let u : H := canonicalGroundUnit (Fin n)
  obtain ⟨p,r,L₀,hL₀,hL₀L,hu,hOrth,hr,hPair,hBad⟩ :=
    unanchored_bad_certificate_layout A hred h L hh hL (by simpa [mul_comm] using hNoCert)
  obtain ⟨Ls,M,d,hLs,hLsL,hM,hd,hSlices⟩ :=
    strict_layout_produces_clock_slices A h L₀ hh hL₀ u p r hu hOrth hr hPair hBad
  obtain ⟨Cp,hCp,hPert⟩ := actualClock_stage_second_order_bound A hrow
  obtain ⟨Cq,hCq,hClockEnergy⟩ := actualClock_squared_norm_error_order_four A hrow hb hb2
  obtain ⟨D,hD,hSep⟩ := finite_clock_time_gap A.c
  let ψ : ContDiffBump (0:ℂ) := ⟨1/2,1,by norm_num,by norm_num⟩
  obtain ⟨K,hK⟩ := compact_contDiff_lipschitz (ψ : ℂ → ℝ) ψ.contDiff ψ.hasCompactSupport
  let base : ClockHilbert H := joinClock 1 u
  let θ : ContDiffBump base := ⟨1/2,1,by norm_num,by norm_num⟩
  obtain ⟨K₀,hK₀⟩ := clockBase_smooth_compact_lipschitz (θ : ClockHilbert H → ℝ)
    θ.contDiff θ.hasCompactSupport
  let N : ℝ := Fintype.card (Set.range A.c)
  let Z := 4*N*(K:ℝ)*M/D
  have hChoice := clock_frequency_and_amplitude_eventual_compatibility h d Cq Cp Z K₀ Ls L D
    hh hd (hLsL.trans hL₀L) hD
  have hProx (i : Fin n) : ∀ᶠ ε : ℝ in nhds 0,
      ‖stage A 0 h (1:ℂ) (fun _ z => rotateClock (ε^2) z) i-1‖<1/4 := by
    exact (actual_clock_stage_frequency_tendsto A h i).eventually
      (Metric.ball_mem_nhds 1 (by norm_num : (0:ℝ)<1/4))
  have hProxAll := Filter.eventually_all.mpr hProx
  have hUniformR : ∀ᶠ ε : ℝ in nhds 0,
      D*(h*ε^2)/4+(h*ε^2)*(∑ i,|A.c i|) < 1 := by
    have hc : ContinuousAt (fun ε : ℝ => D*(h*ε^2)/4+(h*ε^2)*(∑ i,|A.c i|)) 0 := by fun_prop
    exact hc.eventually (Iio_mem_nhds (by norm_num : D*(h*(0:ℝ)^2)/4+(h*0^2)*(∑ i,|A.c i|)<1))
  have hAll := ((hChoice.and ((positive_power_three_locally.eventually hSlices).and
    ((positive_frequency_locally h).eventually hPert))).and
    (((positive_frequency_locally h).eventually hClockEnergy).and
      (mem_nhdsWithin_of_mem_nhds hProxAll))).and (mem_nhdsWithin_of_mem_nhds hUniformR)
  obtain ⟨ε,⟨⟨⟨hε,hDominates,hFit,hBudget⟩,⟨hδ,hNear,hGrowth,g,hgs,hSem,hAt,hSupp,hMag,hLip⟩,hPert'⟩,
    hClockEnergy',hProx'⟩,hRz⟩ := hAll.exists
  let freq := ε^2
  let s := h*freq
  let δ := ε^3
  let ξ (i : Fin n) := stage A 0 h (1:ℂ) (fun _ z => rotateClock freq z) i
  let x := witnessState A h u p r δ
  let k := witnessSlope A h u p r δ
  have hs : 0<s := by dsimp [s,freq]; positivity
  have hMaskFit (i) : dist (ξ i) (clockCenter s (A.c i))≤D*s/8 := by
    rw [dist_eq_norm]
    dsimp only [ξ,clockCenter]
    rw [actual_clock_stage_rescale]
    exact (hPert' i).trans hFit
  obtain ⟨φ,hφS,hφ01,hφsupp,hφLip,hDis,hφone⟩ :=
    interpolate_clock_masks A.c ξ s D hs hD hSep hMaskFit ψ rfl rfl K hK
  let C := (K:ℝ)/(D*s/4)
  let Rz := D*s/4+s*(∑ i,|A.c i|)
  have hBudget' : freq*(K₀:ℝ)+Ls+N*C*(M*δ)≤L := by
    have e : N*C*(M*δ)=Z*(ε^3/(h*ε^2)) := by
      dsimp [Z,C,s,freq,δ]
      field_simp [ne_of_gt hD,ne_of_gt hh,ne_of_gt hε]
      <;> ring
    rw [e]
    exact hBudget.le
  have hTheta (i : Fin n) : θ (joinClock (ξ i) (x i))=1 := by
    apply θ.one_of_mem_closedBall
    rw [Metric.mem_closedBall,dist_eq_norm]
    have e : joinClock (ξ i) (x i)-base = joinClock (ξ i-1) (x i-u) := by
      rfl
    rw [e]
    have hU := joinClock_energy (ξ i-1) (x i-u)
    have hOne : ‖ξ i-1‖≤1/4 := (hProx' i).le
    have hTwo := hNear i
    rw [dist_eq_norm] at hTwo
    have hS1 := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1/4)).mpr hOne
    have hS2 := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1/4)).mpr hTwo
    change ‖joinClock (ξ i-1) (x i-u)‖≤1/2
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    nlinarith
  have hEnergy : |‖step A 0 h (1:ℂ) (fun _ z => rotateClock freq z)‖^2-1| <
      ‖u+h • ∑ i,A.b i • k i‖^2-‖u‖^2 := by
    rw [actual_clock_step_rescale]
    exact (hClockEnergy'.trans_lt hDominates).trans_le hGrowth
  have hx (i : Fin n) : x i=u+h • ∑ j,A.a i j • k j := rfl
  exact bounded_autonomous_violation_from_clocked_actual_samples A h freq L Ls (M*δ) C (1/2) Rz
    (sq_nonneg _) hLs (by positivity) (by dsimp [C]; positivity)
    u x k hx θ θ.contDiff θ.hasCompactSupport
    (fun z hz => θ.zero_of_le_dist (by exact hz.le)) (by norm_num) hRz.le K₀ hK₀ φ g hφS hgs hφ01
    (clock_masks_supported_in_common_ball A.c s D hs.le φ hφsupp)
    (fun i y hy => hSupp i y (by simpa [dist_eq_norm] using hy.le))
    hφLip hDis hMag hLip hSem hBudget' hTheta hφone hAt hEnergy



theorem one_reduced_tableau_common_clock_family
    (A : Tableau n) (hrow : RowSumNodes A) (ho : classicalOrderAtLeastFivePlane A) :
    ∃ m : ℕ, let E := ClockHilbert (EuclideanSpace ℝ (Option (Fin m)))
      ∃ u : E, ‖u‖^2=2 ∧
      ∀ h L : ℝ, 0<h → 0<L →
        ∃ f : E → E, ContDiff ℝ ∞ f ∧ (∀ x, 2<dist x u → f x=0) ∧
          (∀ x, ⟪x,f x⟫_ℝ≤0) ∧ (∀ x y, ‖f x-f y‖≤L*‖x-y‖) ∧
          ‖u‖ < ‖step A 0 h u (fun _ x => f x)‖ := by
  obtain ⟨m,_,B,hred,hBrow,hstep⟩ := exists_reduced_row_sums_same_step A hrow
  have hoB : classicalOrderAtLeastFivePlane B := by
    intro f u t hf hd
    obtain ⟨C,ε,hC,hε,h⟩ := ho f u t hf hd
    refine ⟨C,ε,hC,hε,?_⟩
    intro s hs hs'
    rw [hstep Plane5]
    exact h s hs hs'
  have hb := classical_order_five_plane_weight_sum B hoB
  have hb2 := (actual_order_five_conditions B (fun f u t hf _ hu => hoB f u t hf hu)).1
  let v := canonicalGroundUnit (Fin m)
  let u := joinClock 1 v
  have hu : ‖v‖=1 := by
    obtain ⟨p,hv,_,_⟩ := gram_with_canonical_unit_of_psd
      (0 : Matrix (Fin m) (Fin m) ℝ) Matrix.PosSemidef.zero
    exact hv
  refine ⟨m,u,?_,?_⟩
  · norm_num [u,joinClock_energy,hu]
  · intro h L hh hL
    have hNo : ¬ ((∀ i, 0≤B.b i) ∧
        ∃ γ : Edges B → ℝ, (∀ e,0≤γ e) ∧ (certificate B (h*L) γ).PosSemidef) := by
      intro ⟨hb,γ,hγ,hcert⟩
      exact no_classical_order_five_uniform_certificate B hoB (h*L) (mul_pos hh hL) hb γ hγ hcert
    obtain ⟨f,hfs,_,hSupp,hSem,hLip,hGrow⟩ :=
      exact_bounded_smooth_autonomous_growth_of_failed_certificate B hred hBrow hb hb2 h L hh hL hNo
    refine ⟨f,hfs,hSupp,hSem,hLip,?_⟩
    simpa only [hstep] using hGrow


def tagHeight (k : ℕ) : ℝ := (1/4)*(1/2)^k

def clockTag (k : ℕ) : ℂ := ⟨Real.sqrt (1-(tagHeight k)^2),tagHeight k⟩

theorem tagHeight_pos (k : ℕ) : 0<tagHeight k := by simp [tagHeight]

theorem tagHeight_le (k : ℕ) : tagHeight k≤1/4 := by
  exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))

theorem norm_clockTag (k : ℕ) : ‖clockTag k‖=1 := by
  have h := tagHeight_le k
  have hk := tagHeight_pos k
  have hp : 0 ≤ 1-(tagHeight k)^2 := by nlinarith
  have hs : ‖clockTag k‖^2=1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    change Real.sqrt (1-(tagHeight k)^2)*Real.sqrt (1-(tagHeight k)^2)+
      (tagHeight k)*(tagHeight k)=1
    rw [← sq,Real.sq_sqrt hp]
    ring
  nlinarith [norm_nonneg (clockTag k)]

theorem clockTag_dist_lower {j k : ℕ} (hjk : j<k) :
    tagHeight j/2 ≤ dist (clockTag j) (clockTag k) := by
  have hk : tagHeight k ≤ tagHeight j/2 := by
    dsimp only [tagHeight]
    have hh := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1:ℝ)/2≤1)
      (show j+1≤k by omega)
    calc
      _ ≤ (1/4:ℝ)*(1/2)^(j+1) := mul_le_mul_of_nonneg_left hh (by norm_num)
      _ = _ := by rw [pow_succ]; ring
  have him := Complex.abs_im_le_norm (clockTag j-clockTag k)
  rw [Complex.sub_im] at him
  change |tagHeight j-tagHeight k| ≤ _ at him
  rw [abs_of_nonneg (by linarith [tagHeight_pos j])] at him
  rw [dist_eq_norm]
  linarith

theorem clockTag_eventually_converges :
    Tendsto clockTag atTop (nhds (1:ℂ)) := by
  have h : Tendsto tagHeight atTop (nhds 0) := by
    have hh : Tendsto (fun k : ℕ => (1/2:ℝ)^k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hc : Tendsto (fun _ : ℕ => (1/4:ℝ)) atTop (nhds (1/4)) := tendsto_const_nhds
    change Tendsto (fun k : ℕ => (1/4:ℝ)*(1/2)^k) atTop (nhds 0)
    simpa only [mul_zero] using hc.mul hh
  let g (x : ℝ) : ℂ := ⟨Real.sqrt (1-x^2),x⟩
  have hg : Continuous g := by
    have he : g = fun x : ℝ => (Real.sqrt (1-x^2):ℂ)+(x:ℂ)*Complex.I := by
      funext x
      apply Complex.ext <;> simp [g,Complex.mul_re,Complex.mul_im]
    rw [he]
    fun_prop
  have h0 : g 0=1 := by apply Complex.ext <;> simp [g]
  have hh := (hg.continuousAt (x:=0)).tendsto.comp h
  simpa [g,clockTag,h0,Function.comp_def] using hh

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem semibounded_continuous_zero
    (f : E → E) (hf : Continuous f) (hs : ∀ x, ⟪x,f x⟫_ℝ ≤ 0) : f 0=0 := by
  let v := f 0
  have hcv : ContinuousAt (fun t : ℝ => ⟪v,f (t • v)⟫_ℝ) 0 := by fun_prop
  have hT : Tendsto (fun t : ℝ => ⟪v,f (t • v)⟫_ℝ) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (‖v‖^2)) := by
    simpa [v,real_inner_self_eq_norm_sq] using hcv.tendsto.mono_left nhdsWithin_le_nhds
  have hE : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), ⟪v,f (t • v)⟫_ℝ≤0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have he := hs (t • v)
    rw [real_inner_smul_left] at he
    exact nonpos_of_mul_nonpos_right he (show 0<t from ht)
  have h := le_of_tendsto hT hE
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])

theorem common_support_lipschitz_controls_amplitude
    (f : E → E) (u : E) (R L : ℝ) (hL : 0≤L)
    (hf : f 0=0)
    (hLip : ∀ x y, ‖f x-f y‖≤L*‖x-y‖)
    (hSupp : ∀ x, R<dist x u → f x=0) (hR : 0≤R) :
    ∀ x, ‖f x‖≤L*(R+‖u‖) := by
  intro x
  by_cases hx : R<dist x u
  · rw [hSupp x hx,norm_zero]; positivity
  · have h := hLip x 0
    rw [hf,sub_zero,sub_zero] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ hL
    have hA := norm_add_le (x-u) u
    rw [sub_add_cancel] at hA
    exact hA.trans (add_le_add_right (by simpa [dist_eq_norm] using le_of_not_gt hx) _)

end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem autonomous_passive_tag_actual_step
    (A : Tableau n) (h : ℝ) (a : ℂ) (u : E)
    (f : ClockHilbert E → ClockHilbert E) (g : E → E)
    (hSlice : ∀ x, f (joinClock a x)=joinClock 0 (g x)) :
    step A 0 h (joinClock a u) (fun _ x => f x) =
      joinClock a (step A 0 h u (fun _ x => g x)) := by
  let y (i : Fin n) := stage A 0 h u (fun _ x => g x) i
  let k (i : Fin n) := slope A 0 h u (fun _ x => g x) i
  let Y (i : Fin n) := joinClock a (y i)
  let K (i : Fin n) := joinClock 0 (k i)
  have hY (i : Fin n) : Y i=joinClock a u+h • ∑ j,A.a i j • K j := by
    have hst : y i=u+h • ∑ j,A.a i j • k j := stage_full A 0 h u (fun _ x => g x) i
    dsimp only [Y,K]
    rw [hst]
    have hz : ∀ j : Fin n, A.a i j • joinClock 0 (k j) = joinClock 0 (A.a i j • k j) := by
      intro j
      rw [← joinClock_smul,smul_zero]
    simp_rw [hz]
    rw [← joinClock_sum]
    simp only [Finset.sum_const_zero]
    rw [← joinClock_smul,smul_zero,← joinClock_add,add_zero]
  have hEval (i : Fin n) : f (Y i)=K i := by
    dsimp only [Y,K]
    rw [hSlice]
    rfl
  have hs (i : Fin n) : slope A 0 h (joinClock a u) (fun _ x => f x) i=K i :=
    b2_passive_slope_of_identified_samples A 0 h (joinClock a u) Y K (fun _ x => f x) hY hEval i
  unfold step
  simp only [hs,K]
  have hz : ∀ j : Fin n, A.b j • joinClock 0 (k j) = joinClock 0 (A.b j • k j) := by
    intro j
    rw [← joinClock_smul,smul_zero]
  simp_rw [hz]
  rw [← joinClock_sum]
  simp only [Finset.sum_const_zero]
  rw [← joinClock_smul,smul_zero,← joinClock_add,add_zero]

end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem tagged_lifts_glue_into_one_autonomous_field
    (A : Tableau n) (u : E) (h : ℕ → ℝ)
    (b : ℕ → ℂ) (G : ℕ → E → E)
    (F : ℕ → ClockHilbert E → ClockHilbert E)
    (α : ℕ → ℝ≥0) (ε : ℝ) (C : Set (ClockHilbert E)) (hC : IsCompact C)
    (hSum : Summable (fun k => (α k:ℝ))) (hLim : (∑' k,(α k:ℝ))≤ε/2)
    (hcs : ∀ k, ContDiff ℝ 1 (F k)) (hLip : ∀ k,LipschitzWith (α k) (F k))
    (hSup : ∀ k z, ‖F k z‖≤(α k:ℝ))
    (hSupport : ∀ k z,z∉C → F k z=0)
    (hSem : ∀ k z, ⟪z,F k z⟫_ℝ≤0)
    (hTag : ∀ k x,F k (joinClock (b k) x)=joinClock 0 (G k x))
    (hOff : ∀ j k,j≠k → ∀ x,F j (joinClock (b k) x)=0)
    (hGrowth : ∀ k,‖u‖ < ‖step A 0 (h k) u (fun _ x => G k x)‖) :
    ∃ f : ClockHilbert E → ClockHilbert E, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧
      (∀ z, ⟪z,f z⟫_ℝ≤0) ∧ (∀ z, ‖f z‖≤ε/2 ∧ ‖fderiv ℝ f z‖≤ε/2) ∧
      ∀ k,‖joinClock (b k) u‖ <
        ‖step A 0 (h k) (joinClock (b k) u) (fun _ x => f x)‖ := by
  let f (z : ClockHilbert E) : ClockHilbert E := ∑' k, F k z
  have hsumF (z : ClockHilbert E) : Summable (fun k => F k z) :=
    hSum.of_norm_bounded (fun k => hSup k z)
  have hD (k : ℕ) (z : ClockHilbert E) : ‖fderiv ℝ (F k) z‖≤(α k:ℝ) :=
    norm_fderiv_le_of_lipschitz ℝ (hLip k)
  have hdiff : ContDiff ℝ 1 f := by
    apply contDiff_tsum (v := fun (_ : ℕ) k => (α k:ℝ)) hcs (fun _ _ => hSum)
    intro d k z hd
    have hdn : d≤1 := by exact_mod_cast hd
    interval_cases d
    · simpa only [norm_iteratedFDeriv_zero] using hSup k z
    · rw [← norm_iteratedFDeriv_fderiv (n:=0),norm_iteratedFDeriv_zero]
      exact hD k z
  have hNorm (z : ClockHilbert E) : ‖f z‖≤ε/2 := by
    have hn : Summable (fun k => ‖F k z‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hSup k z) hSum
    exact (norm_tsum_le_tsum_norm hn).trans ((tsum_le_tsum (fun k => hSup k z) hn hSum).trans hLim)
  have hSumLip (z y : ClockHilbert E) : ‖f z-f y‖≤(∑' k,(α k:ℝ))*‖z-y‖ := by
    have hh (k : ℕ) : ‖F k z-F k y‖ ≤ (α k:ℝ)*‖z-y‖ := by
      simpa [dist_eq_norm] using (hLip k).dist_le_mul z y
    have hs : Summable (fun k => (α k:ℝ)*‖z-y‖) := hSum.mul_right _
    have hsn : Summable (fun k => ‖F k z-F k y‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hh hs
    change ‖(∑' k,F k z)-(∑' k,F k y)‖≤_
    rw [← (hsumF z).tsum_sub (hsumF y)]
    exact (norm_tsum_le_tsum_norm hsn).trans ((tsum_le_tsum hh hsn hs).trans_eq (tsum_mul_right))
  have hNN : 0≤∑' k,(α k:ℝ) := tsum_nonneg (fun k => (α k).2)
  let cap : ℝ≥0 := ⟨_,hNN⟩
  have hFlt : LipschitzWith cap f := LipschitzWith.of_dist_le_mul fun z y => by
    simpa only [dist_eq_norm,cap] using hSumLip z y
  refine ⟨f,hdiff,?_,?_,?_,?_⟩
  · apply hC.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hC.isClosed
    intro z hz
    by_contra h
    exact hz (by simp [f,fun k => hSupport k z h])
  · intro z
    have he := (innerSL ℝ z).map_tsum (hsumF z)
    change ⟪z,(∑' k,F k z)⟫_ℝ≤0
    rw [show ⟪z,(∑' k,F k z)⟫_ℝ=∑' k,⟪z,F k z⟫_ℝ from he]
    exact tsum_nonpos (fun k => hSem k z)
  · intro z
    have hd := norm_fderiv_le_of_lipschitz ℝ hFlt (x₀:=z)
    change ‖fderiv ℝ f z‖≤∑' k,(α k:ℝ) at hd
    exact ⟨hNorm z,hd.trans hLim⟩
  · intro k
    have hSlice (x : E) : f (joinClock (b k) x)=joinClock 0 (G k x) := by
      change (∑' j,F j (joinClock (b k) x))=_
      rw [tsum_eq_single k (fun j hj => hOff j k hj x),hTag k x]
    rw [autonomous_passive_tag_actual_step A (h k) (b k) u f (G k) hSlice]
    apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [joinClock_energy,joinClock_energy]
    exact add_lt_add_left ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hGrowth k)) _

end


theorem one_small_autonomous_field_with_varying_equal_norm_starts
    (A : Tableau n) (hrow : RowSumNodes A) (ho : classicalOrderAtLeastFivePlane A)
    (ε : ℝ) (hε : 0<ε) :
    ∃ m : ℕ, let E := ClockHilbert (EuclideanSpace ℝ (Option (Fin m)))
      ∃ (f : ClockHilbert E → ClockHilbert E) (u : ℕ → ClockHilbert E) (uLimit : ClockHilbert E),
        ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ (∀ x, ⟪x,f x⟫_ℝ≤0) ∧
        (∀ x, ‖f x‖≤ε/2 ∧ ‖fderiv ℝ f x‖≤ε/2) ∧ (∀ k, ‖u k‖^2=3) ∧
        Tendsto u atTop (nhds uLimit) ∧
        ∀ k, ‖u k‖ < ‖step A 0 ((1/2:ℝ)^k) (u k) (fun _ x => f x)‖ := by
  classical
  obtain ⟨m,u,hu,hFamily⟩ := one_reduced_tableau_common_clock_family A hrow ho
  let E := ClockHilbert (EuclideanSpace ℝ (Option (Fin m)))
  let ψ : ContDiffBump (0:ℂ) := ⟨1/2,1,by norm_num,by norm_num⟩
  obtain ⟨K,hψ⟩ := compact_contDiff_lipschitz (ψ : ℂ → ℝ) ψ.contDiff ψ.hasCompactSupport
  let r (k : ℕ) := tagHeight k/8
  have hr (k) : 0<r k := div_pos (tagHeight_pos k) (by norm_num)
  have hBump (k : ℕ) := radial_window_scaled ψ rfl rfl K hψ (clockTag k) (r k) (hr k)
  choose φ hφs hφ01 hφ1 hφ0 hφL using hBump
  have hTag (k) : φ k (clockTag k)=1 := by
    apply hφ1
    simp [le_of_lt (half_pos (hr k))]
  have hOff (j k : ℕ) (hjk : j≠k) : φ j (clockTag k)=0 := by
    apply hφ0
    rw [← dist_eq_norm]
    rcases lt_or_gt_of_ne hjk with h|h
    · rw [dist_comm]
      exact (by dsimp [r]; linarith [tagHeight_pos j] :
        r j≤tagHeight j/2).trans (clockTag_dist_lower h)
    · have hm : tagHeight j≤tagHeight k := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) h.le) (by norm_num)
      exact (by dsimp [r]; linarith [tagHeight_pos k] : r j≤tagHeight k/2).trans (clockTag_dist_lower h)
  let α (k : ℕ) : ℝ≥0 := ⟨ε/4*(1/2)^k,by positivity⟩
  have hα (k) : 0<(α k:ℝ) := by change 0 < ε/4*(1/2)^k; positivity
  have hSum : Summable (fun k => (α k:ℝ)) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_left _
  have hLim : (∑' k,(α k:ℝ))≤ε/2 := by
    change (∑' k,ε/4*(1/2)^k)≤ε/2
    rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num <;> ring_nf <;> linarith
  let L (k : ℕ) := (α k:ℝ)/(5+4*(K:ℝ)/r k)
  have hL (k) : 0<L k := div_pos (hα k) (by have := hr k; positivity)
  have hBud (k) : L k*(1+4*((K:ℝ)/r k))≤(α k:ℝ) ∧ 4*L k≤(α k:ℝ) := by
    have hR := hr k
    have hn : 0≤(K:ℝ)/r k := by positivity
    have hd : 0<5+4*(K:ℝ)/r k := by positivity
    have he : L k*(5+4*(K:ℝ)/r k)=(α k:ℝ) := by
      dsimp [L]; field_simp [ne_of_gt hd]
    constructor
    · have eq : 1+4*((K:ℝ)/r k)≤5+4*(K:ℝ)/r k := by ring_nf; linarith
      rw [← he]
      exact mul_le_mul_of_nonneg_left eq (hL k).le
    · rw [← he,mul_comm 4]
      have hq : 0≤4*(K:ℝ)/r k := div_nonneg (mul_nonneg (by norm_num) K.2) hR.le
      exact mul_le_mul_of_nonneg_left (by linarith) (hL k).le
  let h (k : ℕ) : ℝ := (1/2)^k
  have hH (k) := hFamily (h k) (L k) (by dsimp [h]; positivity) (hL k)
  choose G hGs hSupp hSem hLip hGrowth using hH
  have hUn : ‖u‖≤2 := by nlinarith [norm_nonneg u]
  have hGsup (k : ℕ) (x : E) : ‖G k x‖≤4*L k := by
    have hef := semibounded_continuous_zero (G k) (hGs k).continuous (hSem k)
    have hc := common_support_lipschitz_controls_amplitude (G k) u 2 (L k) (hL k).le hef (hLip k)
      (hSupp k) (by norm_num) x
    exact hc.trans (by rw [mul_comm 4]; exact mul_le_mul_of_nonneg_left (by linarith) (hL k).le)
  let F (k : ℕ) (z : ClockHilbert E) := joinClock 0 (φ k z.fst • G k z.snd)
  have hFs (k) : ContDiff ℝ 1 (F k) := by
    apply (smooth_join_clock contDiff_const
      (((hφs k).comp smooth_clock_first).smul ((hGs k).comp smooth_clock_second))).of_le
    simp
  have hFsemi (k : ℕ) (z : ClockHilbert E) : ⟪z,F k z⟫_ℝ≤0 := by
    change ⟪z,joinClock 0 (φ k z.fst • G k z.snd)⟫_ℝ≤0
    rw [WithLp.prod_inner_apply]
    change ⟪z.fst,(0:ℂ)⟫_ℝ+⟪z.snd,φ k z.fst • G k z.snd⟫_ℝ≤0
    rw [inner_zero_right,zero_add,real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (hφ01 k z.fst).1 (hSem k _)
  have hNormJoin (x : E) : ‖joinClock 0 x‖=‖x‖ :=
    WithLp.norm_toLp_snd 2 ℂ E x
  have hFn (k) (z : ClockHilbert E) : ‖F k z‖≤(α k:ℝ) := by
    dsimp [F]
    rw [hNormJoin,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hφ01 k z.fst).1]
    exact ((mul_le_mul_of_nonneg_right (hφ01 k z.fst).2 (norm_nonneg _)).trans
      (by simpa using hGsup k z.snd)).trans (hBud k).2
  have hFL (k) : LipschitzWith (α k) (F k) := by
    apply LipschitzWith.of_dist_le_mul
    intro z y
    rw [dist_eq_norm,dist_eq_norm]
    have hz : ‖z.fst-y.fst‖≤‖z-y‖ := WithLp.norm_fst_le ℂ (z-y)
    have hy : ‖z.snd-y.snd‖≤‖z-y‖ := WithLp.norm_snd_le ℂ (z-y)
    have e : F k z-F k y=joinClock 0
        (φ k z.fst • (G k z.snd-G k y.snd)+(φ k z.fst-φ k y.fst) • G k y.snd) := by
      dsimp only [F,joinClock]
      rw [← WithLp.toLp_sub,Prod.mk_sub_mk,sub_zero]
      congr 2
      simp [smul_sub,sub_smul]
    rw [e,hNormJoin]
    have ha : ‖φ k z.fst • (G k z.snd-G k y.snd)‖≤L k*‖z-y‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hφ01 k z.fst).1]
      exact ((mul_le_mul_of_nonneg_right (hφ01 k z.fst).2 (norm_nonneg _)).trans
        (by simpa using hLip k z.snd y.snd)).trans (mul_le_mul_of_nonneg_left hy (hL k).le)
    have hb : ‖(φ k z.fst-φ k y.fst) • G k y.snd‖≤((K:ℝ)/r k)*(4*L k)*‖z-y‖ := by
      rw [norm_smul,Real.norm_eq_abs]
      have hc : 0≤(K:ℝ)/r k := div_nonneg K.2 (hr k).le
      exact (mul_le_mul ((hφL k z.fst y.fst).trans (mul_le_mul_of_nonneg_left hz hc))
        (hGsup k y.snd) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact (norm_add_le _ _).trans ((add_le_add ha hb).trans
      (by rw [show L k*‖z-y‖+(K:ℝ)/r k*(4*L k)*‖z-y‖=
        (L k*(1+4*((K:ℝ)/r k)))*‖z-y‖ by ring]
          exact mul_le_mul_of_nonneg_right (hBud k).1 (norm_nonneg _)))
  let D : Set (ℂ × E) := Metric.closedBall 0 2 ×ˢ Metric.closedBall u 2
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ E).symm
  let C : Set (ClockHilbert E) := e '' D
  have hC : IsCompact C := ((isCompact_closedBall (0:ℂ) 2).prod (isCompact_closedBall u 2)).image e.continuous
  have hF0 (k) (z : ClockHilbert E) (hz : z∉C) : F k z=0 := by
    have hn : (z.fst,z.snd)∉D := fun hd => hz ⟨(z.fst,z.snd),hd,rfl⟩
    dsimp only [F]
    by_cases hl : ‖z.fst‖≤2
    · have hh : 2<dist z.snd u := by
        by_contra! hh
        exact hn ⟨by simpa [Metric.mem_closedBall] using hl,hh⟩
      rw [hSupp k z.snd hh,smul_zero]; rfl
    · have hk : r k≤‖z.fst-clockTag k‖ := by
        have ht := norm_add_le (z.fst-clockTag k) (clockTag k)
        rw [sub_add_cancel,norm_clockTag] at ht
        have hr' : r k≤1 := by dsimp [r]; linarith [tagHeight_le k]
        linarith
      rw [hφ0 k z.fst hk,zero_smul]; rfl
  have hFt (k) (x : E) : F k (joinClock (clockTag k) x)=joinClock 0 (G k x) := by
    simp [F,joinClock_fst,joinClock_snd,hTag]
  have hFo (j k) (hj : j≠k) (x : E) : F j (joinClock (clockTag k) x)=0 := by
    simp only [F,joinClock_fst,joinClock_snd,hOff j k hj,zero_smul]
    rfl
  obtain ⟨f,hfs,hfc,hsem,hsmall,hG⟩ := tagged_lifts_glue_into_one_autonomous_field
    A u h clockTag G F α ε C hC hSum hLim hFs hFL hFn hF0 hFsemi hFt hFo hGrowth
  refine ⟨m,f,(fun k => joinClock (clockTag k) u),joinClock 1 u,hfs,hfc,hsem,hsmall,?_,?_,hG⟩
  · intro k
    rw [joinClock_energy,norm_clockTag,hu]
    norm_num
  · have hCont : Continuous (fun z : ℂ => joinClock z u) :=
      (smooth_join_clock contDiff_id contDiff_const (n := 1)).continuous
    exact (hCont.continuousAt (x:=1)).tendsto.comp clockTag_eventually_converges

end
end RKClockHistory
#print axioms RKClockHistory.one_small_autonomous_field_with_varying_equal_norm_starts
