import LLLTorusTheta
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory
namespace LLLCharge
noncomputable section

theorem oscillator_zero_explicit (x : ℝ) :
    oscillator 0 x = Real.exp (-x^2/2)/Real.sqrt (Real.sqrt Real.pi) := by
  simp [oscillator,oscillatorNorm,GinibreWall.pN,GinibreWall.herm]

theorem theta_orbit_summable {L : ℝ} (hL : 1≤L) (X : ℝ) :
    Summable (fun n : ℤ => ‖oscillator 0 (X-(n:ℝ)*L)‖) := by
  obtain ⟨_,H⟩ := alias_uniform_sum (by norm_num : (0:ℝ)<1/4)
  have hg := (H L 0 hL (by simp; linarith)).1
  let C := Real.exp (X^2/2)/Real.sqrt (Real.sqrt Real.pi)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hg.mul_left C)
  rw [oscillator_zero_explicit,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  unfold C gridTerm
  rw [div_mul_eq_mul_div,← Real.exp_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg ((n:ℝ)*L/2-X)]

def thetaPairSummand (a L : ℝ) (j k l h : ℤ) (x : ℝ) (z : ℤ × ℤ) (y : ℝ) : ℂ :=
  (starRingEnd ℂ) (thetaSummand a L l z.1 x y) *
    Complex.exp (Complex.I*((j:ℂ)*(a:ℂ)*(x:ℂ)+(k:ℂ)*(a:ℂ)*(y:ℂ))) *
      thetaSummand a L h z.2 x y

def thetaPairAmplitude (a L : ℝ) (j l h : ℤ) (x : ℝ) (z : ℤ × ℤ) : ℂ :=
  ((oscillator 0 (x-((l:ℝ)*a+(z.1:ℝ)*L)) *
    oscillator 0 (x-((h:ℝ)*a+(z.2:ℝ)*L)):ℝ):ℂ) *
      Complex.exp (Complex.I*(j:ℂ)*(a:ℂ)*(x:ℂ))

theorem thetaPairSummand_factor (M : ℕ) {a L : ℝ} (hgrid : (M:ℝ)*a=L)
    (j k l h : ℤ) (x : ℝ) (z : ℤ × ℤ) (y : ℝ) :
    thetaPairSummand a L j k l h x z y =
      thetaPairAmplitude a L j l h x z *
        Complex.exp (Complex.I*((l-h+k+(M:ℤ)*(z.1-z.2):ℤ):ℂ)*(a:ℂ)*(y:ℂ)) := by
  unfold thetaPairSummand thetaPairAmplitude thetaSummand
  simp only [map_mul,Complex.conj_ofReal,Complex.ofReal_mul,← Complex.exp_conj]
  have H : (L:ℂ)=(M:ℂ)*(a:ℂ) := by exact_mod_cast hgrid.symm
  simp only [map_neg, Complex.conj_I, neg_neg, map_add, map_mul, map_intCast, Complex.conj_ofReal]
  have HE : (Complex.I * (↑((l:ℝ)*a+(z.1:ℝ)*L) : ℂ) * (y:ℂ)) +
      Complex.I*((j:ℂ)*(a:ℂ)*(x:ℂ)+(k:ℂ)*(a:ℂ)*(y:ℂ)) +
      (-Complex.I * (↑((h:ℝ)*a+(z.2:ℝ)*L) : ℂ) * (y:ℂ)) =
      Complex.I*(j:ℂ)*(a:ℂ)*(x:ℂ) +
       Complex.I*((l-h+k+(M:ℤ)*(z.1-z.2):ℤ):ℂ)*(a:ℂ)*(y:ℂ) := by
    push_cast
    rw [H]
    ring
  let P := (oscillator 0 (x-((l:ℝ)*a+(z.1:ℝ)*L)):ℂ)
  let Q := (oscillator 0 (x-((h:ℝ)*a+(z.2:ℝ)*L)):ℂ)
  let U := Complex.I * ((l:ℂ)*(a:ℂ)+(z.1:ℂ)*(L:ℂ)) * (y:ℂ)
  let V := Complex.I*((j:ℂ)*(a:ℂ)*(x:ℂ)+(k:ℂ)*(a:ℂ)*(y:ℂ))
  let W := -Complex.I * ((h:ℂ)*(a:ℂ)+(z.2:ℂ)*(L:ℂ)) * (y:ℂ)
  let jx := Complex.I*(j:ℂ)*(a:ℂ)*(x:ℂ)
  let ky := Complex.I*((l-h+k+(M:ℤ)*(z.1-z.2):ℤ):ℂ)*(a:ℂ)*(y:ℂ)
  change P*Complex.exp U*Complex.exp V*(Q*Complex.exp W) =
      P*Q*Complex.exp jx*Complex.exp ky
  calc
    _ = (P*Q)*((Complex.exp U*Complex.exp V)*Complex.exp W) := by ring
    _ = _ := by rw [← Complex.exp_add,← Complex.exp_add,show U+V+W=jx+ky by simpa only [U,V,W,jx,ky,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_intCast] using HE,Complex.exp_add]; ring

theorem thetaSummand_norm (a L : ℝ) (l n : ℤ) (x y : ℝ) :
    ‖thetaSummand a L l n x y‖ = ‖oscillator 0 ((x-(l:ℝ)*a)-(n:ℝ)*L)‖ := by
  unfold thetaSummand
  rw [norm_mul,Complex.norm_exp,Complex.norm_real]
  have E : (-Complex.I * (((l:ℝ)*a+(n:ℝ)*L):ℂ) * (y:ℂ)).re=0 := by
    simp [Complex.mul_re,Complex.mul_im]
  rw [E,Real.exp_zero,mul_one]
  congr 1
  ring

theorem theta_character_norm (j k : ℤ) (a x y : ℝ) :
    ‖Complex.exp (Complex.I*((j:ℂ)*(a:ℂ)*(x:ℂ)+(k:ℂ)*(a:ℂ)*(y:ℂ)))‖=1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im,Complex.add_im]

theorem thetaPairSummand_norm (a L : ℝ) (j k l h : ℤ) (x y : ℝ) (z : ℤ × ℤ) :
    ‖thetaPairSummand a L j k l h x z y‖ =
      ‖oscillator 0 ((x-(l:ℝ)*a)-(z.1:ℝ)*L)‖ *
        ‖oscillator 0 ((x-(h:ℝ)*a)-(z.2:ℝ)*L)‖ := by
  unfold thetaPairSummand
  rw [norm_mul,norm_mul,theta_character_norm,mul_one, Complex.norm_conj,
    thetaSummand_norm,thetaSummand_norm]

theorem thetaPair_norm_summable {L : ℝ} (hL : 1≤L) (a : ℝ) (l h : ℤ) (x : ℝ) :
    Summable (fun z : ℤ × ℤ =>
      ‖oscillator 0 ((x-(l:ℝ)*a)-(z.1:ℝ)*L)‖ *
        ‖oscillator 0 ((x-(h:ℝ)*a)-(z.2:ℝ)*L)‖) := by
  let f := fun n : ℤ => ‖oscillator 0 ((x-(l:ℝ)*a)-(n:ℝ)*L)‖
  let g := fun n : ℤ => ‖oscillator 0 ((x-(h:ℝ)*a)-(n:ℝ)*L)‖
  change Summable (fun z : ℤ × ℤ => f z.1*g z.2)
  refine (summable_prod_of_nonneg (fun z => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr ⟨?_,?_⟩
  · intro n
    change Summable (fun k : ℤ => f n*g k)
    have h : Summable g := theta_orbit_summable hL (x-(h:ℝ)*a)
    exact h.mul_left (f n)
  · change Summable (fun j : ℤ => ∑' k : ℤ, f j*g k)
    simp_rw [tsum_mul_left]
    have h : Summable f := theta_orbit_summable hL (x-(l:ℝ)*a)
    exact h.mul_right _

theorem theta_pair_point_expansion {L : ℝ} (hL : 1≤L)
    (a : ℝ) (j k l h : ℤ) (x y : ℝ) :
    (starRingEnd ℂ) (torusTheta a L l x y) *
      Complex.exp (Complex.I*((j:ℂ)*(a:ℂ)*(x:ℂ)+(k:ℂ)*(a:ℂ)*(y:ℂ))) *
        torusTheta a L h x y =
      (1/(L:ℂ))*∑' z : ℤ × ℤ, thetaPairSummand a L j k l h x z y := by
  let c := Complex.exp (Complex.I*((j:ℂ)*(a:ℂ)*(x:ℂ)+(k:ℂ)*(a:ℂ)*(y:ℂ)))
  let f := fun n : ℤ => (starRingEnd ℂ) (thetaSummand a L l n x y) * c
  let g := fun n : ℤ => thetaSummand a L h n x y
  have HF : Summable f := by
    apply Summable.of_norm
    simpa only [f, norm_mul,Complex.norm_conj,thetaSummand_norm,c,theta_character_norm,mul_one] using
      theta_orbit_summable hL (x-(l:ℝ)*a)
  have HG : Summable g := by
    apply Summable.of_norm
    simpa only [g,thetaSummand_norm] using theta_orbit_summable hL (x-(h:ℝ)*a)
  have HFG : Summable (fun z : ℤ × ℤ => f z.1*g z.2) := by
    apply Summable.of_norm
    change Summable (fun z : ℤ × ℤ => ‖thetaPairSummand a L j k l h x z y‖)
    simp_rw [thetaPairSummand_norm]
    exact thetaPair_norm_summable hL a l h x
  have HE := HF.tsum_mul_tsum HG HFG
  unfold torusTheta
  simp only [map_mul,map_inv₀,Complex.conj_ofReal,Complex.conj_tsum]
  have HP : ((Real.sqrt L:ℂ)⁻¹)^2 = 1/(L:ℂ) := by
    rw [inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (by linarith),one_div]
  calc
    _ = ((Real.sqrt L:ℂ)⁻¹)^2 * ((∑' n, f n)*(∑' n, g n)) := by
      unfold f g c
      rw [tsum_mul_right]
      ring
    _ = _ := by rw [HP,HE]; rfl

set_option maxHeartbeats 1200000 in
theorem actual_torus_theta_y_compression (M : ℕ) {L a : ℝ}
    (hL : 1≤L) (ha : 0<a) (hdual : a*L=2*Real.pi) (hgrid : (M:ℝ)*a=L)
    (j k l h : ℤ) (x : ℝ) :
    (∫ y in Set.Ioc (0:ℝ) L, (starRingEnd ℂ) (torusTheta a L l x y) *
      Complex.exp (Complex.I*((j:ℂ)*(a:ℂ)*(x:ℂ)+(k:ℂ)*(a:ℂ)*(y:ℂ))) *
        torusTheta a L h x y) =
      ∑' z : ℤ × ℤ, if l-h+k+(M:ℤ)*(z.1-z.2)=0 then thetaPairAmplitude a L j l h x z else 0 := by
  classical
  let μ := volume.restrict (Set.Ioc (0:ℝ) L)
  let F := fun z : ℤ × ℤ => fun y : ℝ => thetaPairSummand a L j k l h x z y
  have HF (z) : Integrable (F z) μ := by
    apply Continuous.integrableOn_Ioc
    simp only [F,thetaPairSummand_factor M hgrid]
    fun_prop
  have HA : Summable (fun z => ∫ y, ‖F z y‖ ∂μ) := by
    have Norm (z : ℤ × ℤ) : (∫ y, ‖F z y‖ ∂μ) =
        μ.real Set.univ * (‖oscillator 0 ((x-(l:ℝ)*a)-(z.1:ℝ)*L)‖ *
          ‖oscillator 0 ((x-(h:ℝ)*a)-(z.2:ℝ)*L)‖) := by
      simp only [F,thetaPairSummand_norm,integral_const,smul_eq_mul]
    simp_rw [Norm]
    exact (thetaPair_norm_summable hL a l h x).mul_left _
  simp_rw [theta_pair_point_expansion hL,integral_const_mul]
  change (1/(L:ℂ)) * (∫ y, ∑' z, F z y ∂μ) = _
  rw [← integral_tsum_of_summable_integral_norm HF HA, ← tsum_mul_left]
  apply tsum_congr
  intro z
  let b := l-h+k+(M:ℤ)*(z.1-z.2)
  have HL : (L:ℂ)≠0 := by exact_mod_cast (show 0<L by linarith).ne'
  simp_rw [F,thetaPairSummand_factor M hgrid,integral_const_mul]
  change 1/(L:ℂ)*(thetaPairAmplitude a L j l h x z *
    (∫ y in Set.Ioc (0:ℝ) L, Complex.exp (Complex.I*(b:ℂ)*(a:ℂ)*(y:ℂ)))) = _
  rw [← intervalIntegral.integral_of_le (show 0≤L by linarith),torus_character_integral ha hdual]
  change _ = if b=0 then _ else _
  by_cases hb : b=0
  · simp only [hb,if_true]
    field_simp
  · simp [hb]

#print axioms actual_torus_theta_y_compression
#print axioms thetaPairSummand_factor
end
end LLLCharge
