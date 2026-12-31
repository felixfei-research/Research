import KlingerQueueComparison

noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
namespace PushyBethe

theorem vacancy_power_harmonic {D C : ℕ} (hC : 0<C) {p u : ℝ}
    (hu : u=1-p+p*u^D) :
    u^C=(1-p)*u^(C-1)+p*u^(C-1+D) := by
  have he : C=C-1+1 := by omega
  calc u^C=u^(C-1)*u := by nth_rw 1 [he]; rw [pow_succ]
    _=u^(C-1)*(1-p+p*u^D) := by rw [←hu]
    _=_ := by rw [pow_add]; ring

theorem eventualHitProb_upper {D : ℕ} (hD : 2≤D) (p : ℝ≥0) (hp : p≤1) (C : ℕ) :
    eventualHitProb D C p hp≤(leastVacancyRoot D p)^C := by
  have hp' : (p:ℝ)∈Icc 0 1 := ⟨p.coe_nonneg,by exact_mod_cast hp⟩
  let u := leastVacancyRoot D p
  have hu := (vacancy_least_root_actual hD hp').1
  have h (n : ℕ) : ∀ C, hitProb D n C p hp≤u^C := by
    induction n with
    | zero =>
      intro C
      rw [hitProb_zero]
      split_ifs with hC
      · simp [hC]
      · exact pow_nonneg hu.1.1 _
    | succ n ih =>
      intro C
      by_cases hc:C=0
      · simp [hc,hitProb_at_zero]
      · rw [hitProb_succ D n C (Nat.pos_of_ne_zero hc) p hp,
          vacancy_power_harmonic (Nat.pos_of_ne_zero hc) hu.2]
        exact add_le_add (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr hp'.2))
          (mul_le_mul_of_nonneg_left (ih _) hp'.1)
  exact le_of_tendsto (hitProb_tendsto D C p hp) (Eventually.of_forall fun n=>h n C)

theorem eventualHitProb_super_lower {D : ℕ} (hD : 2≤D) (p : ℝ≥0) (hp : p≤1)
    (hρ : p<1) (hs : 1<(D:ℝ)*p) (C : ℕ) :
    (leastVacancyRoot D p)^C≤eventualHitProb D C p hp := by
  have hp' : (p:ℝ)∈Icc 0 1 := ⟨p.coe_nonneg,by exact_mod_cast hp⟩
  let u := leastVacancyRoot D p
  have hu := (vacancy_least_root_actual hD hp').1
  have hlt : u<1 := (vacancy_least_root_below_one_iff hD hp').mpr hs
  have hh (M : ℕ) : u^C-u^M≤eventualHitProb D C p hp := by
    let f (n : ℕ) := u^n-u^M-eventualHitProb D n p hp
    have h0 : f 0≤0 := by simp [f,eventualHitProb_zero]; exact pow_nonneg hu.1.1 _
    have hM (n : ℕ) (hn : M≤n) : f n≤0 := by
      have hpow := pow_le_pow_of_le_one hu.1.1 hu.1.2 hn
      have he := (eventualHitProb_bounds D n p hp).1
      dsimp [f]; linarith
    have hstep (n : ℕ) (hn : 0<n) :
        f n≤(1-(p:ℝ))*f (n-1)+(p:ℝ)*f (n-1+D) := by
      dsimp [f]
      nth_rw 1 [vacancy_power_harmonic hn hu.2,eventualHitProb_step D n hn p hp]
      ring_nf; rfl
    have h := queue_compare_finite D M hp' (by exact_mod_cast hρ) f h0 hM hstep C
    dsimp [f] at h
    linarith
  have ht : Tendsto (fun M : ℕ=>u^C-u^M) atTop (𝓝 (u^C)) := by
    simpa using tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hu.1.1 hlt)
  exact le_of_tendsto ht (Eventually.of_forall hh)

theorem eventualHitProb_subcritical {D : ℕ} (hD : 2≤D) (p : ℝ≥0) (hp : p≤1)
    (hs : (D:ℝ)*p≤1) (C : ℕ) :
    eventualHitProb D C p hp=1 := by
  have hp' : (p:ℝ)∈Icc 0 1 := ⟨p.coe_nonneg,by exact_mod_cast hp⟩
  have hρ : (p:ℝ)<1 := by
    have hd : (2:ℝ)≤D := by exact_mod_cast hD
    nlinarith
  have hh (M : ℕ) (hMp : 0<M) : 1-(C:ℝ)/M≤eventualHitProb D C p hp := by
    let f (n : ℕ) := 1-(n:ℝ)/M-eventualHitProb D n p hp
    have h0 : f 0≤0 := by simp [f,eventualHitProb_zero]
    have hMr : (0:ℝ)<M := by exact_mod_cast hMp
    have hM (n : ℕ) (hn : M≤n) : f n≤0 := by
      have he := (eventualHitProb_bounds D n p hp).1
      have hh : 1≤(n:ℝ)/M := (le_div_iff₀ hMr).mpr (by simp; exact_mod_cast hn)
      dsimp [f]; linarith
    have hstep (n : ℕ) (hn : 0<n) :
        f n≤(1-(p:ℝ))*f (n-1)+(p:ℝ)*f (n-1+D) := by
      dsimp [f]
      rw [eventualHitProb_step D n hn p hp]
      push_cast [Nat.cast_sub (by omega : 1≤n)]
      have he : 0≤(1-(D:ℝ)*p)/M := div_nonneg (by linarith) hMr.le
      field_simp at he ⊢
      nlinarith only [he]
    have h := queue_compare_finite D M hp' hρ f h0 hM hstep C
    dsimp [f] at h; linarith
  have ht : Tendsto (fun M : ℕ=>1-(C:ℝ)/M) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (C:ℝ))
  have hlow := le_of_tendsto ht (eventually_atTop.mpr ⟨1,fun M hM=>hh M (by omega)⟩)
  exact le_antisymm (eventualHitProb_bounds D C p hp).2 hlow

#print axioms eventualHitProb_upper
#print axioms eventualHitProb_super_lower
#print axioms eventualHitProb_subcritical
end PushyBethe
