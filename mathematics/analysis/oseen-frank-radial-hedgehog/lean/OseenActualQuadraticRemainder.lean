import OseenActualTaylorAbs
open Real Set
noncomputable section
namespace OseenRecovery

theorem s1_abs (x : ℝ) (hx:|x|≤1) : |x-Real.sin x|≤|x|^3/6 := by
  exact absoluteBoundsFromParity s1 3 6
    (fun y => by have h : s1 (-y) = -s1 y := by unfold s1; rw [Real.sin_neg]; ring
                 rw [h,abs_neg])
    (fun y hy => by simpa [abs_of_nonneg hy.1] using s1_bounds y hy) x hx

theorem c2_abs (x : ℝ) (hx:|x|≤1) : |Real.cos x-1+x^2/2|≤|x|^4/24 := by
  exact absoluteBoundsFromParity c2 4 24
    (fun y => by have h : c2 (-y) = c2 y := by simp [c2,Real.cos_neg] <;> ring
                 rw [h])
    (fun y hy => by simpa [abs_of_nonneg hy.1] using c2_bounds y hy) x hx

theorem cosMinusOne_abs (x : ℝ) : |Real.cos x-1|≤x^2/2 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one x))]
  linarith only [Real.one_sub_sq_div_two_le_cos (x:=x)]

def flatQuadratic (a d ξ : ℝ) : ℝ :=
  4*((d*a-a^2)*(Real.cos ξ)^2+(5/4)*a^2*Real.cos (2*ξ)) +
    8*((a-d)*Real.cos ξ)^2

-- Uniform fourth-order error for the actual flat profile on b=5a²/8,
-- including the first time segment where d is not a/2.
theorem flatQuadraticRemainder (a d ξ : ℝ) (hq : |a|+|d|≤1) :
    |flatProfile a d (5*a^2/8) ξ-flatQuadratic a d ξ| ≤ 100*(|a|+|d|)^4 := by
  let q := |a|+|d|
  let c := Real.cos ξ
  let y := a*c
  let s := 2*Real.cos y + d*c*Real.sin y + (5/4)*a^2*Real.cos (2*ξ)
  let v := Real.sin y-d*c*Real.cos y-a*(5*a^2/8)*Real.sin ξ*Real.sin (2*ξ)
  let z := (d*a-a^2)*c^2+(5/4)*a^2*Real.cos (2*ξ)
  let v0 := (a-d)*c
  have hq0 : 0≤q := by dsimp [q]; positivity
  have ha : |a|≤q := by dsimp [q]; linarith [abs_nonneg d]
  have hd : |d|≤q := by dsimp [q]; linarith [abs_nonneg a]
  have hc : |c|≤1 := Real.abs_cos_le_one ξ
  have hy : |y|≤q := by
    dsimp [y]; rw [abs_mul]
    calc
      _ ≤ q*1 := mul_le_mul ha hc (abs_nonneg _) hq0
      _ = _ := mul_one _
  have hy1 : |y|≤1 := hy.trans hq
  have hy2 : y^2≤q^2 := by rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have ha2 : a^2≤q^2 := by rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hpow (n : ℕ) : |y|^n≤q^n := pow_le_pow_left₀ (abs_nonneg _) hy _
  have hq46 : q^6≤q^4 := by
    have hq2 : q^2≤1 := by nlinarith only [mul_nonneg hq0 (sub_nonneg.mpr hq)]
    have hm := mul_le_mul_of_nonneg_right hq2 (by positivity : 0≤q^4)
    nlinarith only [hm]
  have hz : |z|≤4*q^2 := by
    have hdada : |d*a|≤q^2 := by rw [abs_mul]; simpa [pow_two] using mul_le_mul hd ha (abs_nonneg _) hq0
    have hda : |d*a-a^2|≤2*q^2 := by
      calc
        _ ≤ |d*a|+|a^2| := abs_sub _ _
        _ ≤ q^2+q^2 := by rw [abs_of_nonneg (sq_nonneg a)]; linarith only [hdada,ha2]
        _ = _ := by ring
    have hcc : |c^2|≤1 := by rw [abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg _) hc 2
    have hza : |(d*a-a^2)*c^2|≤2*q^2 := by
      rw [abs_mul]
      calc
        _ ≤ (2*q^2)*1 := mul_le_mul hda hcc (abs_nonneg _) (by positivity)
        _ = _ := mul_one _
    have hzb : |(5/4)*a^2*Real.cos (2*ξ)|≤(5/4)*q^2 := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0≤(5/4:ℝ)),abs_of_nonneg (sq_nonneg a)]
      calc
        _ ≤ (5/4)*q^2*1 := mul_le_mul (mul_le_mul_of_nonneg_left ha2 (by norm_num)) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    exact (abs_add_le _ _).trans (by linarith only [hza,hzb,sq_nonneg q])
  have hsError : |s-(2+z)|≤q^4 := by
    have hs1 : |2*(Real.cos y-1+y^2/2)|≤q^4/12 := by
      rw [abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
      linarith only [c2_abs y hy1,hpow 4]
    have hs2 : |d*c*(Real.sin y-y)|≤q^4/6 := by
      have hsin : |Real.sin y-y|≤q^3/6 := by
        rw [abs_sub_comm]
        linarith only [s1_abs y hy1,hpow 3]
      have hdc : |d*c|≤q := by rw [abs_mul]; simpa using mul_le_mul hd hc (abs_nonneg _) hq0
      rw [abs_mul]
      have hm := mul_le_mul hdc hsin (abs_nonneg _) hq0
      nlinarith only [hm]
    have heq : s-(2+z)=2*(Real.cos y-1+y^2/2)+d*c*(Real.sin y-y) := by dsimp [s,z,y]; ring
    rw [heq]
    exact (abs_add_le _ _).trans (by linarith only [hs1,hs2,show 0≤q^4 by positivity])
  have hv0 : |v0|≤q := by
    dsimp [v0]; rw [abs_mul]
    simpa using mul_le_mul (abs_sub a d) hc (abs_nonneg _) hq0
  have hvError : |v-v0|≤2*q^3 := by
    have h1 : |Real.sin y-y|≤q^3/6 := by rw [abs_sub_comm]; linarith only [s1_abs y hy1,hpow 3]
    have h2 : |d*c*(Real.cos y-1)|≤q^3/2 := by
      have hdc : |d*c|≤q := by rw [abs_mul]; simpa using mul_le_mul hd hc (abs_nonneg _) hq0
      have hcos : |Real.cos y-1|≤q^2/2 := by linarith only [cosMinusOne_abs y,hy2]
      rw [abs_mul]
      nlinarith only [mul_le_mul hdc hcos (abs_nonneg _) hq0]
    have h3 : |a*(5*a^2/8)*Real.sin ξ*Real.sin (2*ξ)|≤(5/8)*q^3 := by
      simp only [abs_mul,abs_div,abs_of_nonneg (by norm_num : 0≤(5:ℝ)),abs_of_nonneg (by norm_num : 0≤(8:ℝ)),abs_of_nonneg (sq_nonneg a)]
      calc
        _ ≤ q*(5*q^2/8)*1*1 := by gcongr <;> exact Real.abs_sin_le_one _
        _ = _ := by ring
    have heq : v-v0=(Real.sin y-y)-d*c*(Real.cos y-1)-a*(5*a^2/8)*Real.sin ξ*Real.sin (2*ξ) := by dsimp [v,v0,y]; ring
    rw [heq]
    calc
      _ ≤ |Real.sin y-y-d*c*(Real.cos y-1)|+|a*(5*a^2/8)*Real.sin ξ*Real.sin (2*ξ)| := abs_sub _ _
      _ ≤ (|Real.sin y-y|+|d*c*(Real.cos y-1)|)+|a*(5*a^2/8)*Real.sin ξ*Real.sin (2*ξ)| := add_le_add_right (abs_sub _ _) _
      _ ≤ _ := by linarith only [h1,h2,h3,show 0≤q^3 by positivity]
  have hq42 : q^4≤q^2 := by
    have hq2 : q^2≤1 := by nlinarith only [mul_nonneg hq0 (sub_nonneg.mpr hq)]
    nlinarith only [mul_le_mul_of_nonneg_right hq2 (sq_nonneg q)]
  have hs2 : |s-2| ≤ 5*q^2 := by
    have heq : s-2 = (s-(2+z))+z := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (by linarith only [hsError,hz,hq42])
  have hS : |s^2-4-4*z|≤29*q^4 := by
    have heq : s^2-4-4*z = (s-2)^2+4*(s-(2+z)) := by ring
    have hsSq : (s-2)^2≤(5*q^2)^2 := by rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs2 2
    rw [heq]
    calc
      _ ≤ |(s-2)^2|+|4*(s-(2+z))| := abs_add_le _ _
      _ = (s-2)^2+4*|s-(2+z)| := by rw [abs_of_nonneg (sq_nonneg _),abs_mul,abs_of_nonneg (by norm_num : 0≤(4:ℝ))]
      _ ≤ _ := by nlinarith only [hsSq,hsError]
  have hV : |v^2-v0^2| ≤ 8*q^4 := by
    have heq : v^2-v0^2=(v-v0)^2+2*v0*(v-v0) := by ring
    have hsq : (v-v0)^2≤(2*q^3)^2 := by rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hvError 2
    have hm := mul_le_mul hv0 hvError (abs_nonneg _) hq0
    rw [heq]
    calc
      _ ≤ |(v-v0)^2|+|2*v0*(v-v0)| := abs_add_le _ _
      _ = (v-v0)^2+2 * |v0| * |v-v0| := by rw [abs_of_nonneg (sq_nonneg _),abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
      _ ≤ _ := by nlinarith only [hsq,hm,hq46]
  have heq : flatProfile a d (5*a^2/8) ξ-flatQuadratic a d ξ=(s^2-4-4*z)+8*(v^2-v0^2) := by
    unfold flatProfile flatQuadratic; dsimp [s,v,z,v0,y,c]; ring
  rw [heq]
  calc
    _ ≤ |s^2-4-4*z|+|8*(v^2-v0^2)| := abs_add_le _ _
    _ = |s^2-4-4*z|+8*|v^2-v0^2| := by rw [abs_mul,abs_of_nonneg (by norm_num : 0≤(8:ℝ))]
    _ ≤ _ := by linarith only [hS,hV,show 0≤q^4 by positivity]

#print axioms flatQuadraticRemainder
end OseenRecovery
