import LLLThetaCompressionY
open MeasureTheory
namespace LLLCharge
noncomputable section

theorem integral_periodize_over_period {L : ℝ} (hL : 0<L) {f : ℝ → ℂ}
    (hf : Integrable f) :
    (∫ x in Set.Ioc (0:ℝ) L, ∑' n : ℤ, f (x+(n:ℝ)*L)) = ∫ x : ℝ, f x := by
  let g := fun x : ℝ => f (x*L)
  have hg : Integrable g := hf.comp_mul_right' hL.ne'
  have H := hg.hasSum_intervalIntegral_comp_add_int
  have Hnorm := hg.norm.hasSum_intervalIntegral_comp_add_int
  let μ := volume.restrict (Set.Ioc (0:ℝ) 1)
  have Hf (n : ℤ) : Integrable (fun x => g (x+n)) μ := (hg.comp_add_right (n:ℝ)).integrableOn
  have HN : Summable (fun n : ℤ => ∫ x, ‖g (x+n)‖ ∂μ) := by
    simpa only [μ, intervalIntegral.integral_of_le zero_le_one] using Hnorm.summable
  have HS := integral_tsum_of_summable_integral_norm Hf HN
  have HT : (∑' n : ℤ, ∫ x, g (x+n) ∂μ) = ∫ x, g x := by
    simpa only [μ, intervalIntegral.integral_of_le zero_le_one] using H.tsum_eq
  rw [HT] at HS
  have HX := intervalIntegral.integral_comp_mul_right (f := fun t => ∑' n : ℤ, f (t+(n:ℝ)*L))
      (a := (0:ℝ)) (b := (1:ℝ)) (c := L) hL.ne'
  have HX' : (∫ x in Set.Ioc (0:ℝ) 1, ∑' n : ℤ, g (x+n)) =
      L⁻¹ • (∫ x in Set.Ioc (0:ℝ) L, ∑' n : ℤ, f (x+(n:ℝ)*L)) := by
    simp only [zero_mul,one_mul, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le hL.le] at HX
    simpa only [g,add_mul] using HX
  have HW : (∫ x, g x) = L⁻¹ • ∫ x, f x := by
    simpa only [g, abs_of_pos (inv_pos.mpr hL)] using Measure.integral_comp_mul_right f L
  change (∫ x, g x) = (∫ x in Set.Ioc (0:ℝ) 1, ∑' n : ℤ, g (x+n)) at HS
  rw [HW,HX'] at HS
  exact (smul_right_injective ℂ (inv_ne_zero hL.ne') HS).symm

def vacuumOverlap (u x₀ x₁ x : ℝ) : ℂ :=
  ((oscillator 0 (x-x₀)*oscillator 0 (x-x₁):ℝ):ℂ) *
      Complex.exp (Complex.I*(u:ℂ)*(x:ℂ))

theorem vacuumOverlap_integrable (u x₀ x₁ : ℝ) : Integrable (vacuumOverlap u x₀ x₁) := by
  let t := (x₀+x₁)/2
  let d := (x₁-x₀)^2/4
  let f := fun x : ℝ => Real.exp (-(x-t)^2)
  have HF : Integrable f := by
    have HB := (integrable_exp_neg_mul_sq (b:=1) zero_lt_one).comp_add_right (-t)
    simpa [f,sub_eq_add_neg] using HB
  refine Integrable.mono' (HF.const_mul (Real.exp (-d)/Real.sqrt Real.pi)) ?_ ?_
  · have hc : Continuous (vacuumOverlap u x₀ x₁) := by
      unfold vacuumOverlap
      simp_rw [oscillator_zero_explicit]
      fun_prop
    exact hc.aestronglyMeasurable
  · filter_upwards with x
    unfold vacuumOverlap
    rw [oscillator_vacuum_product,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have E : (Complex.I*(u:ℂ)*(x:ℂ)).re=0 := by simp [Complex.mul_re,Complex.mul_im]
    rw [E,Real.exp_zero,mul_one]
    change _ ≤ Real.exp (-d)/Real.sqrt Real.pi * Real.exp (-(x-t)^2)
    rw [div_mul_eq_mul_div,← Real.exp_add]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    dsimp [d,t]
    nlinarith

def thetaMatched (M : ℕ) (l h k : ℤ) := {z : ℤ × ℤ // l-h+k+(M:ℤ)*(z.1-z.2)=0}

def thetaMatchedEquiv {M : ℕ} (hM : M≠0) {l h k d : ℤ}
    (hd : l-h+k=(M:ℤ)*d) : ℤ ≃ thetaMatched M l h k where
  toFun n := ⟨(n,n+d),by rw [hd]; ring⟩
  invFun z := z.val.1
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    change (z.val.1,z.val.1+d)=z.val
    refine Prod.ext (x := (z.val.1,z.val.1+d)) (y := z.val) rfl ?_
    change z.val.1+d=z.val.2
    have hm : (M:ℤ)≠0 := by exact_mod_cast hM
    have E : (M:ℤ)*(z.val.1+d-z.val.2)=0 := by
      have H := z.property
      linear_combination H - hd
    exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left hm)

set_option maxHeartbeats 1200000 in
/-- True two-coordinate Fourier compression on the explicit twisted theta
states, for a matched momentum transfer. -/
theorem torus_theta_full_compression_matched {M : ℕ} (hM : M≠0) {L a : ℝ}
    (hL : 1≤L) (ha : 0<a) (hdual : a*L=2*Real.pi) (hgrid : (M:ℝ)*a=L)
    (j k l h d : ℤ) (hd : l-h+k=(M:ℤ)*d) :
    (∫ x in Set.Ioc (0:ℝ) L, ∫ y in Set.Ioc (0:ℝ) L,
      (starRingEnd ℂ) (torusTheta a L l x y) *
        Complex.exp (Complex.I*((j:ℂ)*(a:ℂ)*(x:ℂ)+(k:ℂ)*(a:ℂ)*(y:ℂ))) *
          torusTheta a L h x y) =
    Complex.exp (-((((j:ℂ)*(a:ℂ))^2+((k:ℂ)*(a:ℂ))^2)/4)) *
      Complex.exp (Complex.I*(j:ℂ)*(a:ℂ)*((l:ℂ)*(a:ℂ)+(k:ℂ)*(a:ℂ)/2)) := by
  classical
  simp_rw [actual_torus_theta_y_compression M hL ha hdual hgrid j k l h]
  let g := vacuumOverlap ((j:ℝ)*a) ((l:ℝ)*a) (((l+k:ℤ):ℝ)*a)
  have E (x : ℝ) :
      (∑' z : ℤ × ℤ, if l-h+k+(M:ℤ)*(z.1-z.2)=0 then thetaPairAmplitude a L j l h x z else 0) =
      ∑' n : ℤ, g (x+(n:ℝ)*L) := by
    let s : Set (ℤ × ℤ) := {z | l-h+k+(M:ℤ)*(z.1-z.2)=0}
    let F := fun z : ℤ × ℤ => if l-h+k+(M:ℤ)*(z.1-z.2)=0 then thetaPairAmplitude a L j l h x z else 0
    have HS : Function.support F ⊆ s := by
      intro z hz
      by_contra hn
      exact hz (if_neg hn)
    change (∑' z, F z) = _
    rw [← tsum_subtype_eq_of_support_subset HS]
    have Hshift (n : ℤ) :
        F (thetaMatchedEquiv hM hd n).val = g (x+(-(n:ℤ):ℝ)*L) := by
      unfold F
      rw [if_pos (thetaMatchedEquiv hM hd n).property]
      change thetaPairAmplitude a L j l h x (n,n+d) = _
      have hd' : ((l:ℝ)-(h:ℝ)+(k:ℝ))=(M:ℝ)*(d:ℝ) := by exact_mod_cast hd
      have E₁ : x-((l:ℝ)*a+(n:ℝ)*L)=(x+(-(n:ℤ):ℝ)*L)-(l:ℝ)*a := by push_cast; ring
      have E₂ : x-((h:ℝ)*a+((n+d:ℤ):ℝ)*L) =
          (x+(-(n:ℤ):ℝ)*L)-((l+k:ℤ):ℝ)*a := by
        push_cast
        rw [← hgrid]
        linear_combination a*hd'
      unfold thetaPairAmplitude g vacuumOverlap
      rw [E₁,E₂]
      congr 1
      have hu : (a:ℂ)*(L:ℂ)=2*(Real.pi:ℂ) := by exact_mod_cast hdual
      have e : Complex.I*((j:ℝ)*a:ℝ)*((x+(-(n:ℤ):ℝ)*L:ℝ):ℂ) =
          Complex.I*(j:ℂ)*(a:ℂ)*(x:ℂ)+((j*(-n):ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
        push_cast
        linear_combination -Complex.I*(j:ℂ)*(n:ℂ)*hu
      rw [e,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
    change (∑' z : thetaMatched M l h k, F z.val) = _
    rw [← (thetaMatchedEquiv hM hd).tsum_eq (fun z : thetaMatched M l h k => F z.val)]
    simp_rw [Hshift]
    simpa only [Equiv.neg_apply,Int.cast_neg] using (Equiv.neg ℤ).tsum_eq (fun n : ℤ => g (x+(n:ℝ)*L))
  simp_rw [E]
  have HL : 0<L := by linarith
  rw [integral_periodize_over_period HL (vacuumOverlap_integrable _ _ _)]
  unfold vacuumOverlap
  rw [oscillator_vacuum_shifted_fourier_overlap]
  push_cast
  congr 2 <;> ring

def thetaCompressionEntry (M : ℕ) [NeZero M] (a L : ℝ)
    (q : ℤ × ℤ) (u v : ZMod M) : ℂ :=
  ∫ x in Set.Ioc (0:ℝ) L, ∫ y in Set.Ioc (0:ℝ) L,
    (starRingEnd ℂ) (torusTheta a L (centeredResidue u) x y) *
      Complex.exp (Complex.I*((q.1:ℂ)*(a:ℂ)*(x:ℂ)+(q.2:ℂ)*(a:ℂ)*(y:ℂ))) *
        torusTheta a L (centeredResidue v) x y

set_option maxHeartbeats 1200000 in
/-- Compression of the true Fourier multiplier on the explicit torus
theta family equals the finite midpoint Weyl operator times the vacuum
form factor, including unmatched rows, all integer modes, and alias phases. -/
theorem actual_torus_theta_weyl_compression {M : ℕ} [NeZero M] {a L : ℝ}
    (hL : 1≤L) (ha : 0<a) (hdual : a*L=2*Real.pi)
    (hgrid : (M:ℝ)*a=L) (harea : (M:ℝ)*a^2=2*Real.pi)
    (q : ℤ × ℤ) (u v : ZMod M) :
    thetaCompressionEntry M a L q u v =
      Complex.exp (-((((q.1:ℂ)*(a:ℂ))^2+((q.2:ℂ)*(a:ℂ))^2)/4)) *
        physicalWeylMode a q u v := by
  classical
  let l := centeredResidue u
  let h := centeredResidue v
  have HL : (M:ℤ)≠0 := by exact_mod_cast NeZero.ne M
  have E : (M:ℤ) ∣ l-h+q.2 ↔ v=u+(q.2:ZMod M) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    dsimp [l,h]
    push_cast
    simp only [centeredResidue_cast]
    constructor
    · intro he
      linear_combination -he
    · intro he
      linear_combination -he
  by_cases H : v=u+(q.2:ZMod M)
  · obtain ⟨d,hd⟩ := E.mpr H
    unfold thetaCompressionEntry
    rw [torus_theta_full_compression_matched (NeZero.ne M) hL ha hdual hgrid q.1 q.2 l h d hd]
    unfold physicalWeylMode residueMagneticWeyl
    rw [Matrix.smul_apply,smul_eq_mul,if_pos H]
    have Hphase := actual_grid_phase_factor harea q.1 q.2 u
    congr 1
    rw [← Hphase]
    congr 1
    dsimp [l]
    ring
  · unfold thetaCompressionEntry
    simp_rw [actual_torus_theta_y_compression M hL ha hdual hgrid]
    have Hfalse (z : ℤ × ℤ) : l-h+q.2+(M:ℤ)*(z.1-z.2)≠0 := by
      intro Hzero
      apply H
      exact E.mp ⟨z.2-z.1, by linear_combination Hzero⟩
    have HZ (x : ℝ) :
        (∑' z : ℤ × ℤ, if centeredResidue u-centeredResidue v+q.2+(M:ℤ)*(z.1-z.2)=0 then
          thetaPairAmplitude a L q.1 (centeredResidue u) (centeredResidue v) x z else 0) = 0 := by
      refine (tsum_congr (g := fun _ : ℤ × ℤ => (0:ℂ)) (fun z => if_neg (Hfalse z))).trans tsum_zero
    simp_rw [HZ,integral_zero]
    simp [physicalWeylMode,residueMagneticWeyl,H]

theorem actual_torus_theta_orthonormal {M : ℕ} [NeZero M] {a L : ℝ}
    (hL : 1≤L) (ha : 0<a) (hdual : a*L=2*Real.pi)
    (hgrid : (M:ℝ)*a=L) (harea : (M:ℝ)*a^2=2*Real.pi)
    (u v : ZMod M) :
    (∫ x in Set.Ioc (0:ℝ) L, ∫ y in Set.Ioc (0:ℝ) L,
      (starRingEnd ℂ) (torusTheta a L (centeredResidue u) x y) *
        torusTheta a L (centeredResidue v) x y) = if u=v then 1 else 0 := by
  have E := actual_torus_theta_weyl_compression hL ha hdual hgrid harea (0,0) u v
  simpa [thetaCompressionEntry,physicalWeylMode,residueMagneticWeyl,midpointAliasPhase,
    residueClock,eq_comm] using E

#print axioms actual_torus_theta_weyl_compression
#print axioms actual_torus_theta_orthonormal
#print axioms torus_theta_full_compression_matched
#print axioms integral_periodize_over_period
end
end LLLCharge
