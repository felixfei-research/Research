import MZUnrestrictedRecoveryEstimate

open Set Filter MeasureTheory MZResidue
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace MZFeedbackUnrestricted
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem contractive_orbits_uniform_of_primitive
    {ι : Type*} {l : Filter ι} (T : ℝ) (hT : 0<T) (g : H)
    (q : ι → ℝ → H) (A : ι → ℝ → H →L[ℂ] H)
    (hq : ∀ a, ContinuousOn (q a) (Ici 0)) (hq0 : ∀ a,q a 0=g)
    (hA : ∀ a,∀ t≥0,∀ z,‖A a t z‖≤‖z‖)
    (hshift : ∀ a,∀ t≥0,∀ s≥0,q a (t+s)=A a t (q a s))
    (v : ℝ→H) (hv : Continuous v) (hv0 : v 0=g)
    (D : ι→ℝ) (hD : Tendsto D l (𝓝 0))
    (hprim : ∀ a t,t∈Icc 0 T → ‖MZRaw.prim (q a) t-MZRaw.prim v t‖≤D a) :
    ∀ ε>0,∀ᶠ a in l,∀ t∈Icc 0 T,‖q a t-v t‖<ε := by
  intro ε hε
  let η := ε/20
  have hη : 0<η := by dsimp [η]; positivity
  obtain ⟨d,hd,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hv.continuousOn) η hη
  let δ := min (T/2) (d/2)
  have hδ : 0<δ := lt_min (by positivity) (by positivity)
  have hδT : δ≤T/2 := min_le_left _ _
  have hδd : δ<d := (min_le_right _ _).trans_lt (by linarith)
  have hδT' : δ≤T := by linarith
  have mod (s t : ℝ) (hs : s∈Icc 0 T) (ht : t∈Icc 0 T) (hst : |s-t|≤δ) :
      ‖v s-v t‖≤η := by
    have he := hmod s hs t ht (by rw [Real.dist_eq]; exact hst.trans_lt hδd)
    rw [dist_eq_norm] at he
    exact he.le
  filter_upwards [hD.eventually (gt_mem_nhds (show 0<δ*η/3 by positivity))] with a ha
  have hQint {s t : ℝ} (hs : 0≤s) (hst : s≤t) : IntervalIntegrable (q a) volume s t :=
    ((hq a).mono (show Icc s t ⊆ Ici 0 from fun _ h=>hs.trans h.1)).intervalIntegrable_of_Icc hst
  have hshift₀ (t : ℝ) (ht : 0≤t) : q a t=A a t g := by
    simpa only [add_zero,hq0] using hshift a t ht 0 le_rfl
  have hVavg (t : ℝ) (ht : 0≤t) (htT : t+δ≤T) :
     ‖δ • v t-(MZRaw.prim v (t+δ)-MZRaw.prim v t)‖ ≤ δ*η := by
    have hspan : t≤t+δ := le_add_of_nonneg_right hδ.le
    have he : δ • v t-(MZRaw.prim v (t+δ)-MZRaw.prim v t)=
        ∫ s in t..t+δ, v t-v s := by
      unfold MZRaw.prim
      rw [intervalIntegral.integral_interval_sub_left (hv.intervalIntegrable 0 (t+δ))
        (hv.intervalIntegrable 0 t), intervalIntegral.integral_sub
        (continuous_const.intervalIntegrable _ _) (hv.intervalIntegrable _ _),
        intervalIntegral.integral_const,add_sub_cancel_left]
    rw [he]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=η) (fun s hs=>?_)).trans_eq ?_
    · rw [uIoc_of_le hspan] at hs
      apply mod t s ⟨ht,by linarith⟩ ⟨ht.trans hs.1.le,hs.2.trans htT⟩
      rw [abs_of_nonpos (sub_nonpos.mpr hs.1.le)]
      linarith [hs.2]
    · rw [add_sub_cancel_left,abs_of_pos hδ,mul_comm]
  have hbase : ‖δ • g-MZRaw.prim (q a) δ‖≤δ*η+D a := by
    calc
      _ = ‖(δ • g-MZRaw.prim v δ)-(MZRaw.prim (q a) δ-MZRaw.prim v δ)‖ := by congr 1; abel
      _ ≤ ‖δ • g-MZRaw.prim v δ‖+‖MZRaw.prim (q a) δ-MZRaw.prim v δ‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add (by simpa [hv0,MZRaw.prim] using hVavg 0 le_rfl (by simpa using hδT'))
        (hprim a δ ⟨hδ.le,hδT'⟩)
  have hforward (t : ℝ) (ht : 0≤t) (htT : t+δ≤T) : ‖q a t-v t‖≤3*η := by
    let Q := MZRaw.prim (q a)
    let V := MZRaw.prim v
    have hs : t≤t+δ := le_add_of_nonneg_right hδ.le
    have hqavg : δ • q a t-(Q (t+δ)-Q t) = A a t (δ • g-Q δ) := by
      have he : Q (t+δ)-Q t=A a t (Q δ) := by
        unfold Q MZRaw.prim
        rw [intervalIntegral.integral_interval_sub_left (hQint le_rfl (ht.trans hs))
          (hQint le_rfl ht),←(A a t).intervalIntegral_comp_comm (hQint le_rfl hδ.le)]
        have hEq : (∫ s in (0:ℝ)..δ,A a t (q a s)) = ∫ s in (0:ℝ)..δ,q a (t+s) := by
          apply intervalIntegral.integral_congr
          intro s hss
          rw [uIcc_of_le hδ.le] at hss
          exact (hshift a t ht s hss.1).symm
        rw [hEq]
        simpa [add_comm] using (intervalIntegral.integral_comp_add_left (f:=q a) t).symm
      rw [he,hshift₀ t ht,map_sub,ContinuousLinearMap.map_smul_of_tower]
    have hqB : ‖δ • q a t-(Q (t+δ)-Q t)‖≤δ*η+D a :=
      by rw [hqavg]; exact (hA a t ht _).trans hbase
    have hdiff : ‖(Q (t+δ)-Q t)-(V (t+δ)-V t)‖≤D a+D a := by
      have he : (Q (t+δ)-Q t)-(V (t+δ)-V t)=(Q (t+δ)-V (t+δ))-(Q t-V t) := by abel
      rw [he]
      exact (norm_sub_le _ _).trans (add_le_add
        (hprim a (t+δ) ⟨ht.trans hs,htT⟩) (hprim a t ⟨ht,hs.trans htT⟩))
    have hnorm : δ*‖q a t-v t‖ ≤ (δ*η+D a)+(D a+D a)+δ*η := by
      have he : δ • (q a t-v t)=
          (δ • q a t-(Q (t+δ)-Q t))+((Q (t+δ)-Q t)-(V (t+δ)-V t))+
            ((V (t+δ)-V t)-δ • v t) := by rw [smul_sub]; abel
      calc
        _ = ‖δ • (q a t-v t)‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
        _ = _ := congrArg norm he
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add hqB hdiff))
          (by rw [norm_sub_rev]; exact hVavg t ht htT))
    exact (le_of_mul_le_mul_left (hnorm.trans (by linarith)) hδ)
  intro t ht
  by_cases hf : t+δ≤T
  · have h := hforward t ht.1 hf
    dsimp [η] at *
    linarith
  · let b := T-δ
    let s := t-b
    have hb : 0≤b := by dsimp [b]; linarith
    have hbs : b+δ=T := by dsimp [b]; ring
    have hs0 : 0≤s := by dsimp [s,b]; linarith
    have hsδ : s≤δ := by dsimp [s,b]; linarith [ht.2]
    have hsT : s+δ≤T := by linarith
    have hts : b+s=t := by dsimp [s]; ring
    have hstep : ‖q a t-q a b‖≤‖q a s-g‖ := by
      rw [←hts,hshift a b hb s hs0,hshift₀ b hb,←map_sub]
      exact hA a b hb _
    have hm₁ : ‖v s-g‖≤η := by
      rw [←hv0]
      exact mod s 0 ⟨hs0,hsδ.trans hδT'⟩ ⟨le_rfl,hT.le⟩ (by simpa [abs_of_nonneg hs0] using hsδ)
    have hm₂ : ‖v b-v t‖≤η := mod b t ⟨hb,by linarith⟩ ht (by
      have hh : b≤t := sub_nonneg.mp hs0
      rw [abs_of_nonpos (sub_nonpos.mpr hh)]
      dsimp [s] at hsδ
      linarith)
    have hn : ‖q a t-v t‖≤(3*η+η)+3*η+η := by
      calc
        _ = ‖(q a t-q a b)+(q a b-v b)+(v b-v t)‖ := by congr 1; abel
        _ ≤ (‖q a t-q a b‖+‖q a b-v b‖)+‖v b-v t‖ :=
          (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
        _ ≤ _ := add_le_add (add_le_add (hstep.trans ?_)
          (hforward b hb hbs.le)) hm₂
      have he : q a s-g=(q a s-v s)+(v s-g) := by abel
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add (hforward s hs0 hsT) hm₁)
    dsimp [η] at *
    linarith

end MZFeedbackUnrestricted
