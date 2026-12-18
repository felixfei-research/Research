import RobinSpectral
import RobinGap

open Real Set Filter Function
open scoped ContDiff Topology
noncomputable section
namespace RobinInterval

theorem cos_nonpos_between_half_pi_pi {x : ℝ} (hL : π/2 ≤ x) (hR : x ≤ π) :
    cos x≤0 := by
  have ha : π/2∈Icc (0:ℝ) π := ⟨by positivity,by linarith [Real.pi_pos]⟩
  have hb : x∈Icc (0:ℝ) π := ⟨by linarith [Real.pi_pos],hR⟩
  have H := strictAntiOn_cos.antitoneOn ha hb hL
  simpa using H

theorem root_sq_even_mode {η : ℝ} (hη : 0≤η) :
    ClassicalEigenvalue η ((evenRoot η)^2) := by
  rcases hη.eq_or_lt with h|h
  · subst η; simpa [evenRoot_zero] using neumann_zero_mode
  · obtain ⟨hI,hE⟩ := evenRoot_pos_spec h
    have hc := cos_pos_of_mem_Ioo (show evenRoot η∈Ioo (-(π/2)) (π/2) from
      ⟨by linarith [Real.pi_pos,hI.1],hI.2⟩)
    unfold evenCurve at hE
    rw [tan_eq_sin_div_cos,← mul_div_assoc] at hE
    exact even_sinusoid_eigenvalue hI.1 ((div_eq_iff hc.ne').mp hE)

theorem root_sq_odd_mode {η : ℝ} (hη : 0≤η) :
    ClassicalEigenvalue η ((oddRoot η)^2) := by
  rcases hη.eq_or_lt with h|h
  · subst η
    rw [oddRoot_zero]
    exact odd_sinusoid_eigenvalue (by positivity) (by simp)
  · obtain ⟨hI,hE⟩ := oddRoot_pos_spec h
    have hr : 0<oddRoot η := by linarith [Real.pi_pos,hI.1]
    exact odd_sinusoid_eigenvalue hr ((div_eq_iff (sin_pos_of_pos_of_lt_pi hr hI.2).ne').mp hE)

theorem oddRoot_bounds {η : ℝ} (hη : 0≤η) : 0<oddRoot η ∧ oddRoot η<π := by
  rcases hη.eq_or_lt with h|h
  · subst η
    rw [oddRoot_zero]
    constructor <;> linarith [Real.pi_pos]
  · have H := (oddRoot_pos_spec h).1
    exact ⟨by linarith [Real.pi_pos,H.1],H.2⟩

theorem root_sq_order {η : ℝ} (hη : 0≤η) : (evenRoot η)^2 < (oddRoot η)^2 := by
  rcases hη.eq_or_lt with h|h
  · subst η
    rw [evenRoot_zero,oddRoot_zero]
    simp only [zero_pow (by decide : (2:ℕ)≠0)]; positivity
  · have E := (evenRoot_pos_spec h).1
    have O := (oddRoot_pos_spec h).1
    exact pow_lt_pow_left₀ (E.2.trans O.1) E.1.le (by decide)

theorem any_mode_below_odd_branch {η lam : ℝ} (hη : 0≤η) (hLam : lam ≤ (oddRoot η)^2)
    (hm : ClassicalEigenvalue η lam) : lam = (evenRoot η)^2 ∨ lam = (oddRoot η)^2 := by
  obtain ⟨u,hu⟩ := hm
  by_cases hp : 0<lam
  · let r := Real.sqrt lam
    have hr : 0<r := sqrt_pos.mpr hp
    have hrsq : r^2=lam := sq_sqrt hp.le
    have hrO : r≤oddRoot η := by
      by_contra! h
      have hpw := pow_lt_pow_left₀ h (oddRoot_bounds hη).1.le (by decide : (2:ℕ)≠0)
      rw [hrsq] at hpw
      exact (not_lt_of_ge hLam) hpw
    have hrπ : r<π := hrO.trans_lt (oddRoot_bounds hη).2
    have hs : 0<sin r := sin_pos_of_pos_of_lt_pi hr hrπ
    have hMode : ClassicalMode η (r^2) u := hrsq.symm ▸ hu
    rcases mode_secular hr hMode with he|ho
    · rcases hη.eq_or_lt with hzero|hpos
      · subst η
        have H : 0<r*sin r := mul_pos hr hs
        simp only [zero_mul] at he
        exact (H.ne' he).elim
      · have hrH : r<π/2 := by
          by_contra! H
          have hC := cos_nonpos_between_half_pi_pi H hrπ.le
          have H1 := mul_pos hr hs
          have H2 := mul_nonpos_of_nonneg_of_nonpos hpos.le hC
          linarith
        have heq : evenCurve r=η := by
          unfold evenCurve
          rw [tan_eq_sin_div_cos,← mul_div_assoc]
          have H : 0<cos r := cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hrH⟩
          exact (div_eq_iff H.ne').mpr he
        have eq := evenCurve_strictMono.injOn
          (show r∈Ico 0 (π/2) from ⟨hr.le,hrH⟩)
          (show evenRoot η∈Ico 0 (π/2) from ⟨(evenRoot_pos_spec hpos).1.1.le,(evenRoot_pos_spec hpos).1.2⟩)
          (heq.trans (evenRoot_pos_spec hpos).2.symm)
        exact Or.inl (hrsq.symm.trans (congrArg (fun x : ℝ => x^2) eq))
    · rcases hη.eq_or_lt with hzero|hpos
      · subst η
        rw [oddRoot_zero] at hrO ⊢
        have heq : r=π/2 := by
          apply le_antisymm hrO
          by_contra! H
          have hc : 0<cos r := cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],H⟩
          have HH := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hr) hc
          simp only [zero_mul] at ho
          exact HH.ne ho
        exact Or.inr (hrsq.symm.trans (congrArg (fun x : ℝ => x^2) heq))
      · have hrH : π/2<r := by
          by_contra! H
          have hC := cos_nonneg_of_mem_Icc
            (show r∈ Icc (-(π/2)) (π/2) from ⟨by linarith [Real.pi_pos],H⟩)
          have hL := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) hC
          have hR := mul_pos hpos hs
          linarith
        have heq : oddCurve r=η := (div_eq_iff hs.ne').mpr ho
        have eq := oddCurve_strictMono.injOn
          (show r∈Ico (π/2) π from ⟨hrH.le,hrπ⟩)
          (show oddRoot η∈Ico (π/2) π from ⟨(oddRoot_pos_spec hpos).1.1.le,(oddRoot_pos_spec hpos).1.2⟩)
          (heq.trans (oddRoot_pos_spec hpos).2.symm)
        exact Or.inr (hrsq.symm.trans (congrArg (fun x : ℝ => x^2) eq))
  · obtain ⟨hl,he⟩ := mode_nonpositive_only_neumann hη (le_of_not_gt hp) hu
    exact Or.inl (by rw [hl,he,evenRoot_zero,zero_pow (by decide : (2:ℕ)≠0)])

structure FirstTwoClassical (η lam0 lam1 : ℝ) : Prop where
  first : ClassicalEigenvalue η lam0
  second : ClassicalEigenvalue η lam1
  order : lam0<lam1
  no_extra : ∀ lam≤lam1, ClassicalEigenvalue η lam → lam=lam0 ∨ lam=lam1

theorem actual_first_two_classical {η : ℝ} (hη : 0≤η) :
    FirstTwoClassical η ((evenRoot η)^2) ((oddRoot η)^2) :=
  ⟨root_sq_even_mode hη,root_sq_odd_mode hη,root_sq_order hη,
    fun _ h hm => any_mode_below_odd_branch hη h hm⟩

#print axioms actual_first_two_classical
end RobinInterval
