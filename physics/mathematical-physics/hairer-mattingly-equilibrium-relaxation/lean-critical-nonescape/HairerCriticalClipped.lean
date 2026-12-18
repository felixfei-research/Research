import HairerObserve

open Set MeasureTheory
open scoped Interval BigOperators

namespace HairerCritical
open HairerObserve

theorem norm_sq_le_initialSquare {N : ℕ} (x : State N) : ‖x‖^2 ≤ initialSquare x := by
  have hC : 0≤ initialSquare x := by unfold initialSquare; positivity
  have h (i : Site N) : (x.1 i)^2+(x.2 i)^2 ≤ initialSquare x := by
    unfold initialSquare
    exact Finset.single_le_sum (f := fun j : Site N => (x.1 j)^2+(x.2 j)^2)
      (fun _ _ => by positivity) (Finset.mem_univ i)
  have hs (b : Bool) : (if b then ‖x.2‖ else ‖x.1‖) ≤ Real.sqrt (initialSquare x) := by
    split
    all_goals
      apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
      intro i
      rw [Real.norm_eq_abs]
      have hi := h i
      apply (Real.le_sqrt (abs_nonneg _) hC).mpr
      rw [sq_abs]
      linarith [sq_nonneg (x.1 i), sq_nonneg (x.2 i)]
  have hN : ‖x‖ ≤ Real.sqrt (initialSquare x) := by
    rw [Prod.norm_def,max_le_iff]
    exact ⟨hs false,hs true⟩
  exact (pow_le_pow_left₀ (norm_nonneg _) hN 2).trans_eq (Real.sq_sqrt hC)

theorem weighted_pointwise_upper {N : ℕ} {ε A : ℝ} (he : 0≤ε) (he1 : ε≤1)
    (hA : 0≤A) (f : ℝ→State N) (a : Site N→ℝ→ℝ)
    (ha : ∀ i t, t∈Icc (0:ℝ) 1 → |a i t|≤A)
    (hf : ∀ t, t∈Icc (0:ℝ) 1 → HasDerivAt f (chainRhs ε (fun i => a i t) (fun _ => 0) (f t)) t) :
    ∀ t, t∈Icc (0:ℝ) 1 → ((f t).1 (firstSite N))^2+((f t).1 (lastSite N))^2 ≤
      (2*Real.exp (2*(A+3)))*initialSquare (f 0) := by
  intro t ht
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le
      (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hf t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt)
      (le_refl ‖f 0‖)
      (fun t ht => by
        change _ ≤ (A+3)*‖f t‖+0
        simpa using chainRhs_bound he he1 hA (D:=0) (by norm_num)
          (fun i => a i t) (fun _ => 0) (fun i => ha i t ⟨ht.1,ht.2.le⟩)
          (by simp) (f t)) t ht
  rw [gronwallBound_ε0,sub_zero] at hG
  have hb : ‖f t‖ ≤ ‖f 0‖ * Real.exp (A+3) := by
    refine hG.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
    nlinarith only [ht.2,mul_nonneg (sub_nonneg.mpr ht.2) (show 0≤A+3 by positivity)]
  have h₁ := component_norm_le (firstSite N) false (f t)
  have h₂ := component_norm_le (lastSite N) false (f t)
  simp only [component_false, Real.norm_eq_abs] at h₁ h₂
  have p₁ := pow_le_pow_left₀ (abs_nonneg _) (h₁.trans hb) 2
  have p₂ := pow_le_pow_left₀ (abs_nonneg _) (h₂.trans hb) 2
  rw [sq_abs,mul_pow,← Real.exp_nat_mul] at p₁ p₂
  have hN := norm_sq_le_initialSquare (f 0)
  have hca := mul_le_mul_of_nonneg_right hN (Real.exp_pos (2*(A+3))).le
  norm_num at p₁ p₂
  nlinarith only [p₁,p₂,hca]

noncomputable def bathSquare {N : ℕ} (R : ℝ) (y : Site N→ℝ) : ℝ :=
  R*((y (firstSite N))^2+(y (lastSite N))^2)

noncomputable def clippedWindow {N : ℕ} (R : ℝ) (y : ℝ→Site N→ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, min 1 (bathSquare R (y t))

theorem clip_lower {u C B : ℝ} (hu : 0≤u) (hC : 0≤C) (hB : 0≤B) (h : u≤C*B) :
    u/(1+C*B) ≤ min 1 u := by
  have hp : 0<1+C*B := by positivity
  apply le_min
  · apply (div_le_iff₀ hp).mpr
    linarith
  · apply (div_le_iff₀ hp).mpr
    nlinarith only [mul_nonneg hu (mul_nonneg hC hB)]

theorem critical_scale_cancel {n : ℕ} (hn : 0<n) {R : ℝ} (hR : 0<R) :
    R*(R^(-(1/(2*(n:ℝ)))))^(2*n)=1 := by
  rw [← Real.rpow_natCast,← Real.rpow_mul hR.le]
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have hh : -(1/(2*(n:ℝ)))*(↑(2*n):ℝ)= -1 := by
    push_cast
    field_simp
  rw [hh,Real.rpow_neg_one,mul_inv_cancel₀ hR.ne']

/-- The exact Hamiltonian scaled equations (9), with their genuine undamped
spring and pinning forces. The one unit orbit uses the state's own R. -/
structure ScaledOrbit (N : ℕ) (k ε : ℝ) where
  x : ℝ → Site N → ℝ
  y : ℝ → Site N → ℝ
  a : ℝ → Site N → ℝ
  posContinuous : ∀ i, Continuous (fun t => x t i)
  position : ∀ t∈Icc (0:ℝ) 1, ∀ i, HasDerivAt (fun s => x s i) (y t i) t
  velocity : ∀ t∈Icc (0:ℝ) 1, ∀ i, HasDerivAt (fun s => y s i) (a t i) t
  equation : ∀ t∈Icc (0:ℝ) 1, ∀ i,
    (fun s => a s i) =ᶠ[nhds t] fun s => -pinning k (x s i)+
      ε*(physicalLeft i (x s)+physicalRight i (x s)-pathDeg N i*x s i)

theorem norm_clip_uniform_on_critical_shell (N : ℕ) (hN : 0<N) (hn : 0<N/2)
    (k : ℝ) (hk : 1<k) :
    ∃ ρ > (0:ℝ), ∃ η > (0:ℝ), ∀ R≥(2:ℝ), let ε := R^(-(1/(2*((N/2:ℕ):ℝ))))
      ε ≤ ρ → ∀ orbit : ScaledOrbit N k ε,
      scaledInitialEnergy k ε (orbit.x 0) (orbit.y 0)=1-R⁻¹ →
      η≤clippedWindow R orbit.y := by
  let M : ℝ := max 1 (2*k*2)
  let p : ℝ := 2*k-2
  let A : ℝ := (p+1)*M^p+2
  let C : ℝ := 2*Real.exp (2*(A+3))
  have hp : 0≤p := by dsimp [p]; linarith
  have hM : 0≤M := (show (0:ℝ)≤1 by norm_num).trans (le_max_left _ _)
  have hA : 0≤A := by dsimp [A]; positivity
  have hC : 0<C := by dsimp [C]; positivity
  obtain ⟨ρ₀,hρ₀,c,hc,hobs⟩ := uniform_two_end_observability_eq7 N A 0 hA (by norm_num)
  obtain ⟨ρ₁,hρ₁,δ,hδ,hfloor⟩ := actual_shell_initial_lower (N:=N) k M 0 hk hM (by norm_num)
  refine ⟨min ρ₀ ρ₁,lt_min hρ₀ hρ₁,c*δ^2/(1+C*δ^2),by positivity,?_⟩
  intro R hR ε hε0 o hinit
  have hR0 : 0<R := by linarith
  have he : 0<ε := by dsimp [ε]; positivity
  have he1 : ε≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr (by positivity))
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have hE0 : 1/2 ≤ scaledInitialEnergy k ε (o.x 0) (o.y 0) := by
    rw [hinit]
    have hh := inv_anti₀ (show (0:ℝ)<2 by norm_num) hR
    norm_num at hh
    linarith
  have hE2 : scaledInitialEnergy k ε (o.x 0) (o.y 0) ≤ 2 := by
    rw [hinit]
    have hh := inv_nonneg.mpr hR0.le
    linarith
  let f (t) := scaledVelocity ε (o.y t) (o.a t)
  let a (i : Site N) (t : ℝ) := HairerObserve.diagonal k ε i (o.x t i)
  have heq (t) (ht : t∈Icc (0:ℝ) 1) (i : Site N) :
      (fun s => o.a s i) =ᶠ[nhds t] fun s => -pinning k (o.x s i)+
         ε*(physicalLeft i (o.x s)+physicalRight i (o.x s)-pathDeg N i*o.x s i)-
           bath 0 (fun _ => 0) i * o.y s i := by
    simpa [bath] using o.equation t ht i
  have hcap : ∀ t∈Icc (0:ℝ) 1, scaledInitialEnergy k ε (o.x t) (o.y t)≤2 := by
    intro t ht
    have hh := actual_energy_cap hN k ε 0 0 hk he.le (by norm_num) (by norm_num)
      (by norm_num) (fun _ => 0) (by simp) o.x o.y o.a o.position o.velocity
      (fun t ht i => (heq t ht i).eq_of_nhds) hE2 t ht
    simpa using hh
  have hpos (t) (ht : t∈Icc (0:ℝ) 1) := actual_shell_point_cap k ε 2 hk he.le _ _ (hcap t ht)
  have haC (i : Site N) : Continuous (a i) := by
    dsimp [a,HairerObserve.diagonal]
    exact (continuous_const.mul ((o.posContinuous i).abs.rpow_const (fun _=>Or.inr hp))).add continuous_const
  have ha (i : Site N) (t) (ht : t∈Icc (0:ℝ) 1) : |a i t|≤A := by
    have hg : 0≤pathDeg N i ∧ pathDeg N i≤2 := by unfold pathDeg; split <;> norm_num
    have h₁ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) (hpos t ht i) hp) (show 0≤p+1 by positivity)
    have h₂ := mul_le_mul he1 hg.2 hg.1 zero_le_one
    change |(p+1)*|o.x t i|^p+ε*pathDeg N i|≤A
    rw [abs_of_nonneg (add_nonneg (by positivity) (mul_nonneg he.le hg.1))]
    dsimp [A]
    linarith
  have hflow (t) (ht : t∈Icc (0:ℝ) 1) :
      HasDerivAt f (chainRhs ε (fun i => a i t) (fun _ => 0) (f t)) t := by
    have hz : bath (N:=N) 0 (fun _ => 0) = (fun _ => 0) := by funext i; simp [bath]
    simpa [f,a,hz] using derive_actual_weighted_eq6 k ε 0 hk (fun _ => 0)
      o.x o.y o.a o.position o.velocity heq t ht
  have hl := hfloor ε he.le he1 (hε0.trans (min_le_right _ _))
    (o.x 0) (o.y 0) (o.a 0) (fun _ => 0) (hpos 0 h0) (by simp)
    (fun i => by simpa [bath] using (heq 0 h0 i).eq_of_nhds) hE0
  have hw := rescale_dissipation_coordinates N ε he he1 (o.y 0) (o.a 0)
  have hb : δ^2 ≤ R*initialSquare (f 0) := by
    have heq' : R*ε^(2*(N/2))=1 := critical_scale_cancel hn hR0
    calc
      _ = R*ε^(2*(N/2))*δ^2 := by rw [heq',one_mul]
      _ ≤ R*ε^(2*(N/2))*initialSquare (o.y 0,o.a 0) :=
        mul_le_mul_of_nonneg_left hl (by positivity)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hw hR0.le
  have hlower := hobs ε he he1 (hε0.trans (min_le_left _ _)) f a (fun _ _ => 0)
    haC (fun _=>continuous_const) ha (fun _ _ _=>by simp) hflow
  have hupper := weighted_pointwise_upper he.le he1 hA f a ha hflow
  have hpoint (t : ℝ) : ((f t).1 (firstSite N))^2+((f t).1 (lastSite N))^2 =
      (o.y t (firstSite N))^2+(o.y t (lastSite N))^2 := by
    have h₁ : depth N (firstSite N)=0 := by simp [depth,firstSite]
    have h₂ : depth N (lastSite N)=0 := by simp [depth,lastSite]
    simp [f,scaledVelocity,h₁,h₂]
  let B := R*initialSquare (f 0)
  have hB : 0≤B := (sq_nonneg _).trans hb
  have hba (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : bathSquare R (o.y t)≤C*B := by
    have hh := mul_le_mul_of_nonneg_left (hupper t ht) hR0.le
    rw [hpoint t] at hh
    change _≤ R*(C*initialSquare (f 0)) at hh
    rw [mul_left_comm] at hh
    exact hh
  have hnorm : c*B ≤ ∫ t in (0:ℝ)..1, bathSquare R (o.y t) := by
    unfold bathSquare
    rw [intervalIntegral.integral_const_mul,← mul_left_comm]
    have hh := mul_le_mul_of_nonneg_left hlower hR0.le
    unfold EndWindow at hh
    simpa only [hpoint,mul_assoc,B,mul_left_comm] using hh
  have hyC (i : Site N) : ContinuousOn (fun t => o.y t i) (Icc (0:ℝ) 1) :=
    fun t ht => (o.velocity t ht i).continuousAt.continuousWithinAt
  have hBC : ContinuousOn (fun t => bathSquare R (o.y t)) (Icc (0:ℝ) 1) := by
    unfold bathSquare
    exact continuousOn_const.mul (((hyC _).pow 2).add ((hyC _).pow 2))
  have hbint : IntervalIntegrable (fun t => bathSquare R (o.y t)) volume (0:ℝ) 1 :=
    hBC.intervalIntegrable_of_Icc (by norm_num)
  have hclip : (∫ t in (0:ℝ)..1, bathSquare R (o.y t))/(1+C*B) ≤ clippedWindow R o.y := by
    rw [← intervalIntegral.integral_div]
    exact intervalIntegral.integral_mono_on (by norm_num) (hbint.div_const _)
      (((continuousOn_const : ContinuousOn (fun _ : ℝ => (1:ℝ)) _).inf hBC).intervalIntegrable_of_Icc (by norm_num))
      (fun t ht => clip_lower (by unfold bathSquare; positivity) hC.le hB (hba t ht))
  have hcalc : c*δ^2/(1+C*δ^2) ≤ c*B/(1+C*B) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hb hc.le]
  exact hcalc.trans ((div_le_div_of_nonneg_right hnorm (by positivity)).trans hclip)

end HairerCritical
