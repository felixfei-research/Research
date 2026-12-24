import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-! The exact scalar Burkholder majorization of the manuscript, (3.6).
A Bernoulli inequality proves the endpoint c_p≥1, replacing the
equivalent logarithmic derivative argument. -/
noncomputable section
open Set
namespace IwaniecMartin

def b (p : ℝ) := p-1
def c (p : ℝ) := p*(1-1/p)^(p-1)
def burkF (p x : ℝ) := x^p-(b p)^p*(1-x)^p-c p*(p*x-b p)
def burkF' (p x : ℝ) := p*x^(p-1)+(b p)^p*p*(1-x)^(p-1)-c p*p
def burkF'' (p x : ℝ) := p*(p-1)*(x^(p-2)-(b p)^p*(1-x)^(p-2))

theorem c_ge_one (p : ℝ) (hp : 2 < p) : 1 ≤ c p := by
  have h := one_add_mul_self_le_rpow_one_add (s := -(1/p))
    (by simpa using neg_le_neg ((div_le_one (by linarith : 0<p)).mpr (by linarith : (1:ℝ)≤p))) (p := p-1) (by linarith)
  have h' := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ p)
  unfold c
  have he : p*(1+(p-1)*(-(1/p)))=1 := by field_simp <;> ring
  rw [he] at h'
  simpa only [sub_eq_add_neg] using h'

theorem burk_continuous (p : ℝ) (hp : 2 < p) : Continuous (burkF p) := by
  unfold burkF
  exact ((Real.continuous_rpow_const (by linarith)).sub (continuous_const.mul
    ((Real.continuous_rpow_const (by linarith)).comp (continuous_const.sub continuous_id)))).sub
      (continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const))

theorem burk_hasDeriv (p x : ℝ) (hp : 2 < p) :
    HasDerivAt (burkF p) (burkF' p x) x := by
  have h1 := Real.hasDerivAt_rpow_const (x := x) (p := p) (Or.inr (by linarith))
  have h2 := ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).rpow_const (p := p) (Or.inr (by linarith))
  have h3 := (((hasDerivAt_id x).const_mul p).sub (hasDerivAt_const x (b p))).const_mul (c p)
  convert ((h1.sub (h2.const_mul ((b p)^p))).sub h3) using 1
  simp [burkF'] <;> ring

theorem burk_hasDeriv2 (p x : ℝ) (hp : 2 < p) :
    HasDerivAt (burkF' p) (burkF'' p x) x := by
  have h1 := (Real.hasDerivAt_rpow_const (x := x) (p := p-1) (Or.inr (by linarith))).const_mul p
  have h2 := ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).rpow_const (p := p-1) (Or.inr (by linarith))
  convert ((h1.add (h2.const_mul ((b p)^p*p))).sub (hasDerivAt_const x (c p*p))) using 1
  simp [burkF'',show p-1-1=p-2 by ring] <;> ring

theorem burk_tangent (p : ℝ) (hp : 2 < p) :
    burkF p (b p/p)=0 ∧ burkF' p (b p/p)=0 := by
  have hp0 : 0 < p := by linarith
  have hb : 0 < b p := by unfold b; linarith
  have hb0 : b p ≠ 0 := hb.ne'
  have hq : 1-b p/p=1/p := by unfold b; field_simp; ring
  have hq2 : 1-1/p=b p/p := by unfold b; field_simp <;> ring
  have hx : b p/p=b p*(1/p) := by ring
  have hPow : (b p/p)^p=(b p)^p*(1/p)^p := by rw [hx,Real.mul_rpow hb.le (by positivity)]
  have hPow' : (b p/p)^(p-1)=(b p)^(p-1)*(1/p)^(p-1) := by rw [hx,Real.mul_rpow hb.le (by positivity)]
  have hbp : (b p)^p=(b p)^(p-1)*b p := by
    calc _ = (b p)^((p-1)+1) := by congr 1 <;> ring
         _ = _ := Real.rpow_add_one hb0 _
  have hlin : p*(b p/p)-b p=0 := by field_simp; ring
  constructor
  · unfold burkF
    rw [hq,hPow,hlin,mul_zero]
    ring
  · unfold burkF' c
    simp only [hq,hq2,hPow',hbp]
    have hB : 1 + b p - p = 0 := by unfold b; ring
    calc _ = p*((b p)^(p-1)*(1/p)^(p-1))*(1+b p-p) := by ring
         _ = _ := by rw [hB,mul_zero]

theorem burk_normalized_majorization (p x : ℝ) (hp : 2 < p) (hx : x∈Icc (0:ℝ) 1) :
    burkF p x ≤ 0 := by
  let q := (b p)^(p/(p-2))
  let x₁ := q/(1+q)
  let x₀ := b p/p
  have hb : 1 < b p := by unfold b; linarith
  have hq : 0 < q := Real.rpow_pos_of_pos (by linarith) _
  have hqB : b p ≤ q := by
    calc b p = (b p)^(1:ℝ) := (Real.rpow_one _).symm
         _ ≤ q := Real.rpow_le_rpow_of_exponent_le hb.le (by
           apply (le_div_iff₀ (by linarith : 0<p-2)).mpr; linarith)
  have h1 : 0 < x₁ := by dsimp [x₁]; positivity
  have h1' : x₁ < 1 := by
    dsimp [x₁]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have h0 : 0 < x₀ := by dsimp [x₀]; positivity
  have h01 : x₀ ≤ x₁ := by
    dsimp [x₀,x₁]
    apply (div_le_div_iff₀ (by linarith : 0<p) (by positivity : 0<1+q)).mpr
    have he : p=1+b p := by unfold b; ring
    have hEq : q*p=q*(1+b p) := congrArg (fun z=>q*z) he
    nlinarith only [hqB,hEq]
  have hQPow : q^(p-2)=(b p)^p := by
    dsimp [q]
    rw [← Real.rpow_mul (by linarith : 0 ≤ b p)]
    congr 1
    field_simp [show p-2 ≠ 0 by linarith]
  have hcv : ∀ z, z∈Icc (0:ℝ) x₁ → burkF'' p z ≤ 0 := by
    intro z hz
    have h : z ≤ q*(1-z) := by
      have hj := (le_div_iff₀ (by positivity : 0<1+q)).mp hz.2
      linarith only [hj]
    have hpos : 0 ≤ 1-z := sub_nonneg.mpr (hz.2.trans h1'.le)
    have he := Real.rpow_le_rpow hz.1 h (by linarith : 0 ≤ p-2)
    rw [Real.mul_rpow hq.le hpos,hQPow] at he
    unfold burkF''
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr he)
  have hvx : ∀ z, z∈Icc x₁ 1 → 0 ≤ burkF'' p z := by
    intro z hz
    have h : q*(1-z) ≤ z := by
      have hj := (div_le_iff₀ (by positivity : 0<1+q)).mp hz.1
      linarith only [hj]
    have hpos : 0 ≤ 1-z := sub_nonneg.mpr hz.2
    have he := Real.rpow_le_rpow (mul_nonneg hq.le hpos) h (by linarith : 0 ≤ p-2)
    rw [Real.mul_rpow hq.le hpos,hQPow] at he
    unfold burkF''
    exact mul_nonneg (by positivity) (sub_nonneg.mpr he)
  have hConc : ConcaveOn ℝ (Icc (0:ℝ) x₁) (burkF p) :=
    concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _) (burk_continuous p hp).continuousOn
      (fun z _ => (burk_hasDeriv p z hp).hasDerivWithinAt)
      (fun z _ => (burk_hasDeriv2 p z hp).hasDerivWithinAt)
      (fun z hz => hcv z (interior_subset hz))
  have hConv : ConvexOn ℝ (Icc x₁ (1:ℝ)) (burkF p) :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) (burk_continuous p hp).continuousOn
      (fun z _ => (burk_hasDeriv p z hp).hasDerivWithinAt)
      (fun z _ => (burk_hasDeriv2 p z hp).hasDerivWithinAt)
      (fun z hz => hvx z (interior_subset hz))
  obtain ⟨hf0,hd0⟩ := burk_tangent p hp
  change burkF p x₀=0 at hf0
  change burkF' p x₀=0 at hd0
  have hd : HasDerivAt (burkF p) 0 x₀ := hd0 ▸ burk_hasDeriv p x₀ hp
  have hLeft : ∀ z∈Icc (0:ℝ) x₁, burkF p z ≤ 0 := by
    intro z hz
    rcases lt_trichotomy z x₀ with h | h | h
    · have hs := hConc.le_slope_of_hasDerivAt hz ⟨h0.le,h01⟩ h hd
      rw [slope_def_field,hf0] at hs
      have hr := (div_nonneg_iff.mp hs)
      rcases hr with hpos | hneg
      · linarith only [hpos.1]
      · linarith only [hneg.2,h]
    · rw [h,hf0]
    · have hs := hConc.slope_le_of_hasDerivAt ⟨h0.le,h01⟩ hz h hd
      rw [slope_def_field,hf0,sub_zero] at hs
      have haux := (div_le_iff₀ (sub_pos.mpr h)).mp hs
      linarith
  have hEnd : burkF p 1 ≤ 0 := by
    unfold burkF
    rw [Real.one_rpow,sub_self,Real.zero_rpow (by linarith : p≠0),mul_zero,sub_zero,mul_one]
    have h : p-b p=1 := by unfold b; ring
    rw [h,mul_one]
    exact sub_nonpos.mpr (c_ge_one p hp)
  by_cases h : x ≤ x₁
  · exact hLeft x ⟨hx.1,h⟩
  · have hmem : x∈Icc x₁ 1 := ⟨(lt_of_not_ge h).le,hx.2⟩
    have hs := hConv.le_max_of_mem_Icc ⟨le_rfl,h1'.le⟩ ⟨h1'.le,le_rfl⟩ hmem
    exact hs.trans (max_le (hLeft x₁ ⟨h1.le,le_rfl⟩) hEnd)

theorem literal_burkholder_majorization (p s t : ℝ) (hp : 2 < p) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    s^p-(p-1)^p*t^p ≤ c p*(s-(p-1)*t)*(s+t)^(p-1) := by
  by_cases h : s+t=0
  · have hs0 : s=0 := by linarith
    have ht0 : t=0 := by linarith
    simp [hs0,ht0,Real.zero_rpow (by linarith : p≠0)]
  let U := s+t
  have hU : 0 < U := lt_of_le_of_ne (add_nonneg hs ht) (Ne.symm h)
  let x := s/U
  have hx : x∈Icc (0:ℝ) 1 := ⟨div_nonneg hs hU.le,(div_le_one hU).mpr (by dsimp [U]; linarith)⟩
  have hX := burk_normalized_majorization p x hp hx
  have h1 : U*x=s := by dsimp [x]; field_simp
  have h2 : U*(1-x)=t := by dsimp [x,U] at *; field_simp; ring
  have h3 : U*(p*x-b p)=s-b p*t := by
    have h4 : U=s+t := rfl
    unfold b
    calc U*(p*x-(p-1))=p*(U*x)-(p-1)*U := by ring
         _=s-(p-1)*t := by rw [h1,h4]; ring
  have hP : U^p=U^(p-1)*U := by
    calc _=U^((p-1)+1) := by congr 1 <;> ring
         _=_ := Real.rpow_add_one hU.ne' _
  have hN := mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hU.le p) hX
  unfold burkF at hN
  have hPow1 : U^p*x^p=s^p := by rw [←Real.mul_rpow hU.le hx.1,h1]
  have hPow2 : U^p*(1-x)^p=t^p := by rw [←Real.mul_rpow hU.le (sub_nonneg.mpr hx.2),h2]
  have hEq : U^p*(p*x-b p)=U^(p-1)*(s-b p*t) := by rw [hP, mul_assoc,h3]
  have he : U^p*(x^p-(b p)^p*(1-x)^p-c p*(p*x-b p)) =
      s^p-(b p)^p*t^p-c p*(s-b p*t)*U^(p-1) := by
    calc _ = U^p*x^p-(b p)^p*(U^p*(1-x)^p)-c p*(U^p*(p*x-b p)) := by ring
         _ = _ := by rw [hPow1,hPow2,hEq]; ring
  rw [he] at hN
  exact sub_nonpos.mp hN

#print axioms IwaniecMartin.c_ge_one
#print axioms IwaniecMartin.burk_hasDeriv
#print axioms IwaniecMartin.burk_hasDeriv2
#print axioms IwaniecMartin.burk_tangent
#print axioms IwaniecMartin.burk_normalized_majorization
#print axioms IwaniecMartin.literal_burkholder_majorization
end IwaniecMartin
