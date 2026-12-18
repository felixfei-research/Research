import CircumradiusDiameterMinimum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

namespace Circumradius
open Set Filter Metric MeasureTheory
open scoped BigOperators InnerProductSpace Topology
noncomputable section

def planarProjection (θ : ℝ) : ℂ →L[ℝ] ℝ :=
  Real.cos θ • Complex.reCLM + Real.sin θ • Complex.imCLM

theorem planarProjection_apply (θ : ℝ) (z : ℂ) :
    planarProjection θ z=Real.cos θ*z.re+Real.sin θ*z.im := rfl

theorem planarProjection_cos_arg (θ : ℝ) (z : ℂ) :
    planarProjection θ z=‖z‖*Real.cos (θ-z.arg) := by
  rw [planarProjection_apply,Real.cos_sub,← Complex.norm_mul_cos_arg z,← Complex.norm_mul_sin_arg z]
  ring

theorem integral_abs_cos_half_turn :
    (∫ θ in (0:ℝ)..Real.pi, |Real.cos θ|)=2 := by
  have h₁ : (∫ θ in (0:ℝ)..Real.pi/2, |Real.cos θ|) =
      ∫ θ in (0:ℝ)..Real.pi/2, Real.cos θ := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le (by positivity)] at hθ
    exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hθ.1,Real.pi_pos],hθ.2⟩)
  have h₂ : (∫ θ in Real.pi/2..Real.pi, |Real.cos θ|) =
      ∫ θ in Real.pi/2..Real.pi, -Real.cos θ := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le (by linarith only [Real.pi_pos])] at hθ
    exact abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1
      (by linarith only [hθ.2,Real.pi_pos]))
  have hI (a b:ℝ) : IntervalIntegrable (fun θ=>|Real.cos θ|) volume a b :=
    Real.continuous_cos.abs.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 (Real.pi/2)) (hI (Real.pi/2) Real.pi),
    h₁,h₂,intervalIntegral.integral_neg,integral_cos,integral_cos]
  norm_num

theorem planarProjection_abs_integral (z : ℂ) (a : ℝ) :
    (∫ θ in a..a+Real.pi, |planarProjection θ z|)=2*‖z‖ := by
  simp_rw [planarProjection_cos_arg,abs_mul,abs_of_nonneg (norm_nonneg z)]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_right (fun θ:ℝ=>|Real.cos θ|) z.arg]
  have hP : Function.Periodic (fun θ:ℝ=>|Real.cos θ|) Real.pi := by
    intro θ
    simp only [Real.cos_add_pi,abs_neg]
  rw [show a+Real.pi-z.arg=(a-z.arg)+Real.pi by ring,
    hP.intervalIntegral_add_eq (a-z.arg) 0,zero_add,integral_abs_cos_half_turn,mul_comm]

theorem absolute_projection_secant
    (l r x : ℝ) (hl : 0≤l) (hr : 0≤r) (hx : -l≤x ∧ x≤r) :
    (l+r)*|x|≤(r-l)*x+2*l*r := by
  rcases le_or_gt 0 x with h|h
  · rw [abs_of_nonneg h]
    nlinarith only [mul_nonneg hl (sub_nonneg.mpr hx.2)]
  · rw [abs_of_neg h]
    nlinarith only [mul_nonneg hr (by linarith only [hx.1] : 0≤x+l)]

theorem balanced_mean_abs_projection_le_half_width {ι : Type*} [Fintype ι]
    (a y : ι→ℝ) (l r : ℝ) (hl : 0≤l) (hr : 0≤r)
    (hw : 0<l+r) (ha : ∀ i,0≤a i) (h1 : ∑ i,a i=1) (h0 : ∑ i,a i*y i=0)
    (hy : ∀ i,-l≤y i ∧ y i≤r) :
    2*(∑ i,a i*|y i|)≤l+r := by
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>
    mul_le_mul_of_nonneg_left (absolute_projection_secant l r (y i) hl hr (hy i)) (ha i))
  simp_rw [mul_add,Finset.sum_add_distrib,mul_left_comm (a _) (l+r),← Finset.mul_sum,
    mul_left_comm (a _) (r-l),← Finset.mul_sum,← Finset.sum_mul,h0,h1,mul_zero,one_mul,zero_add] at H
  by_contra! hh
  have hp := mul_lt_mul_of_pos_left hh hw
  nlinarith only [hp,H,sq_nonneg (l-r)]

theorem balanced_mean_abs_projection_lt_half_width_at_zero {ι : Type*} [Fintype ι]
    (a y : ι→ℝ) (l r : ℝ) (hl : 0≤l) (hr : 0≤r)
    (hw : 0<l+r) (ha : ∀ i,0<a i) (h1 : ∑ i,a i=1) (h0 : ∑ i,a i*y i=0)
    (hy : ∀ i,-l≤y i ∧ y i≤r) (i : ι) (hi : y i=0) :
    2*(∑ i,a i*|y i|)<l+r := by
  classical
  by_cases hEq : l=r
  · have hl' : 0<l := by linarith only [hEq,hw]
    have hr' : 0<r := hEq ▸ hl'
    have hS := Finset.sum_lt_sum (s:=Finset.univ) (fun j _=>
      mul_le_mul_of_nonneg_left (absolute_projection_secant l r (y j) hl hr (hy j)) (ha j).le)
      ⟨i,Finset.mem_univ i,by simp only [hi,abs_zero,mul_zero,zero_add]; exact mul_pos (ha i) (by positivity)⟩
    simp_rw [mul_add,Finset.sum_add_distrib,mul_left_comm (a _) (l+r),← Finset.mul_sum,
      mul_left_comm (a _) (r-l),← Finset.mul_sum,← Finset.sum_mul,h0,h1,mul_zero,one_mul,zero_add] at hS
    by_contra! hh
    have hp := mul_le_mul_of_nonneg_left hh hw.le
    nlinarith only [hp,hS,sq_nonneg (l-r)]
  · have H := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>
      mul_le_mul_of_nonneg_left (absolute_projection_secant l r (y i) hl hr (hy i)) (ha i).le)
    simp_rw [mul_add,Finset.sum_add_distrib,mul_left_comm (a _) (l+r),← Finset.mul_sum,
      mul_left_comm (a _) (r-l),← Finset.mul_sum,← Finset.sum_mul,h0,h1,mul_zero,one_mul,zero_add] at H
    have hsq : 0<(l-r)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hEq)
    by_contra! hh
    have hp := mul_le_mul_of_nonneg_left hh hw.le
    nlinarith only [hp,H,hsq]

end
end Circumradius

namespace Circumradius
open Set Filter Metric MeasureTheory
open scoped BigOperators InnerProductSpace Topology
noncomputable section

def planarWidth (K : Set ℂ) (θ : ℝ) : ℝ :=
  sSup (planarProjection θ '' K) - sInf (planarProjection θ '' K)

def cauchyConvexPerimeter (K : Set ℂ) : ℝ :=
  ∫ θ in (0:ℝ)..Real.pi, planarWidth K θ

theorem planarWidth_continuous (K : Set ℂ) (hK : IsCompact K) :
    Continuous (planarWidth K) := by
  have hp : Continuous (Function.uncurry (fun θ z=>planarProjection θ z)) := by
    show Continuous (fun p : ℝ × ℂ=>planarProjection p.1 p.2)
    simp_rw [planarProjection_apply]
    fun_prop
  exact (hK.continuous_sSup hp).sub (hK.continuous_sInf hp)

theorem planarWidth_periodic (K : Set ℂ) (hK : IsCompact K) (hN : K.Nonempty) :
    Function.Periodic (planarWidth K) Real.pi := by
  intro θ
  have hh : planarProjection (θ+Real.pi) '' K = Neg.neg '' (planarProjection θ '' K) := by
    rw [Set.image_image]
    congr 1
    funext z
    rw [planarProjection_apply,planarProjection_apply,Real.cos_add_pi,Real.sin_add_pi]
    ring
  unfold planarWidth
  rw [hh]
  have hSup := (hK.image (planarProjection θ).continuous).bddAbove
  have hInf := (hK.image (planarProjection θ).continuous).bddBelow
  have hn : (planarProjection θ '' K).Nonempty := hN.image _
  have hneg : Antitone (fun x:ℝ=>-x) := fun _ _ h=>neg_le_neg h
  rw [← hneg.map_csInf_of_continuousAt continuous_neg.continuousAt hn hInf,
    ← hneg.map_csSup_of_continuousAt continuous_neg.continuousAt hn hSup]
  ring

theorem planarWidth_positive_of_open_subset
    (K Ω : Set ℂ) (hK : IsCompact K) (hO : IsOpen Ω) (hN : Ω.Nonempty) (hOK : Ω⊆K) (θ : ℝ) :
    0<planarWidth K θ := by
  obtain ⟨z,hz⟩ := hN
  let d : ℂ := ⟨Real.cos θ,Real.sin θ⟩
  have hd : planarProjection θ d=1 := by
    rw [planarProjection_apply]
    change Real.cos θ*Real.cos θ+Real.sin θ*Real.sin θ=1
    nlinarith only [Real.sin_sq_add_cos_sq θ]
  have hcont : Continuous (fun t:ℝ=>z+t • d) := by fun_prop
  have hh : ∀ᶠ t in 𝓝 (0:ℝ),z+t • d∈Ω := by
    apply hcont.continuousAt.tendsto
    simpa using hO.mem_nhds hz
  have H : ∀ᶠ t in 𝓝[>] (0:ℝ),z+t • d∈Ω ∧ 0<t :=
    (hh.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨t,ht,ht0⟩ := H.exists
  let f := planarProjection θ
  have hSup := (hK.image f.continuous).bddAbove
  have hInf := (hK.image f.continuous).bddBelow
  have h1 := le_csSup hSup (mem_image_of_mem f (hOK ht))
  have h2 := csInf_le hInf (mem_image_of_mem f (hOK hz))
  have hfd : f d=1 := hd
  simp only [map_add,map_smul,hfd,smul_eq_mul,mul_one] at h1
  unfold planarWidth
  linarith only [h1,h2,ht0]

theorem perimeter_strictly_exceeds_four_circumradius
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (hC : Convex ℝ Ω) (hB : Bornology.IsBounded Ω)
    (hN : Ω.Nonempty) (b : ℂ)
    (hb : ∀ d,enclosingRadiusAt (closure Ω) b≤enclosingRadiusAt (closure Ω) d) :
    4*enclosingRadiusAt (closure Ω) b < cauchyConvexPerimeter (closure Ω) := by
  classical
  let K := closure Ω
  let R := enclosingRadiusAt K b
  have hK : IsCompact K := hB.isCompact_closure
  have hNK : K.Nonempty := hN.mono subset_closure
  have hR : 0<R := positive_circumradius Ω hΩ hK hN b
  obtain ⟨ι,hι,a,v,hCard,ha,h1,hv,hv0⟩ := positive_short_balance_for_minimal_ball K hK hNK b hb
  letI : Fintype ι := hι
  have hB0 : b∈K := by
    rw [← hv0]
    exact hC.closure.sum_mem (fun i (_:i∈Finset.univ)=>(ha i).le) h1
      (fun i (_:i∈Finset.univ)=>(hv i).1)
  let y := fun θ i=>planarProjection θ (v i-b)
  let g := fun θ=>2*(∑ i,a i*|y θ i|)
  let W := planarWidth K
  have hW0 (θ : ℝ) : 0<W θ := planarWidth_positive_of_open_subset K Ω hK hΩ hN subset_closure θ
  have hZero (θ : ℝ) : ∑ i,a i*y θ i=0 := by
    have hV : ∑ i,a i • (v i-b)=0 := by
      simp_rw [smul_sub,Finset.sum_sub_distrib]
      rw [hv0,← Finset.sum_smul,h1,one_smul,sub_self]
    simp_rw [y,← smul_eq_mul,← map_smul,← map_sum,hV,map_zero]
  have hscalar (θ : ℝ) : ∀ i, (- (planarProjection θ b-sInf (planarProjection θ '' K))) ≤ y θ i ∧
      y θ i≤sSup (planarProjection θ '' K)-planarProjection θ b := by
    intro i
    have he := (hK.image (planarProjection θ).continuous)
    have hi := mem_image_of_mem (planarProjection θ) (hv i).1
    simp only [y,map_sub]
    constructor
    · linarith only [csInf_le he.bddBelow hi]
    · linarith only [le_csSup he.bddAbove hi]
  have hm (θ : ℝ) : 0≤planarProjection θ b-sInf (planarProjection θ '' K) :=
    sub_nonneg.mpr (csInf_le (hK.image (planarProjection θ).continuous).bddBelow (mem_image_of_mem _ hB0))
  have hM (θ : ℝ) : 0≤sSup (planarProjection θ '' K)-planarProjection θ b :=
    sub_nonneg.mpr (le_csSup (hK.image (planarProjection θ).continuous).bddAbove (mem_image_of_mem _ hB0))
  have hWM (θ : ℝ) : planarProjection θ b-sInf (planarProjection θ '' K)+
      (sSup (planarProjection θ '' K)-planarProjection θ b)=W θ := by dsimp [W,planarWidth]; ring
  have hg (θ : ℝ) : g θ≤W θ := by
    exact (balanced_mean_abs_projection_le_half_width a (y θ) _ _ (hm θ) (hM θ)
      (by rw [hWM]; exact hW0 θ) (fun i=>(ha i).le) h1 (hZero θ) (hscalar θ)).trans_eq (hWM θ)
  have hi : Nonempty ι := by
    by_contra! he
    letI : IsEmpty ι := he
    simpa [sq] using h1
  let i := Classical.choice hi
  let t := (v i-b).arg+Real.pi/2
  have ht : y t i=0 := by
    rw [show y t i=planarProjection t (v i-b) from rfl,planarProjection_cos_arg,
      show t-(v i-b).arg=Real.pi/2 by dsimp [t]; ring,Real.cos_pi_div_two,mul_zero]
  have htlt : g t<W t :=
    (balanced_mean_abs_projection_lt_half_width_at_zero a (y t) _ _ (hm t) (hM t)
      (by rw [hWM]; exact hW0 t) ha h1 (hZero t) (hscalar t) i ht).trans_eq (hWM t)
  have hgC : Continuous g := by
    simp_rw [g,y,planarProjection_apply]
    fun_prop
  have hWC := planarWidth_continuous K hK
  have hInt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by linarith only [Real.pi_pos] : t<t+Real.pi) hgC.continuousOn hWC.continuousOn
      (fun θ _=>hg θ) ⟨t,⟨le_rfl,by linarith only [Real.pi_pos]⟩,htlt⟩
  have hgInt : (∫ θ in t..t+Real.pi,g θ)=4*R := by
    rw [show (fun θ=>g θ)=(fun θ=>2*∑ i,a i*|y θ i|) from rfl,intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_finset_sum]
    · simp_rw [intervalIntegral.integral_const_mul,y,planarProjection_abs_integral]
      simp_rw [(hv _).2,← Finset.sum_mul,h1,one_mul]
      ring
    · intro j hj
      have H : Continuous (fun θ=>a j*|y θ j|) := by simp_rw [y,planarProjection_apply]; fun_prop
      exact H.intervalIntegrable _ _
  have hWInt : (∫ θ in t..t+Real.pi,W θ)=cauchyConvexPerimeter K := by
    simpa [W,cauchyConvexPerimeter] using (planarWidth_periodic K hK hNK).intervalIntegral_add_eq t 0
  rwa [hgInt,hWInt] at hInt

end
end Circumradius

namespace Circumradius
open Set Filter Metric MeasureTheory
open scoped BigOperators InnerProductSpace Topology
noncomputable section

def closedAxisRectangle (x y : ℝ) : Set ℂ :=
  { z | |z.re|≤x ∧ |z.im|≤y }

theorem closedAxisRectangle_basic (x y : ℝ) (hx : 0<x) (hy : 0<y) :
    IsCompact (closedAxisRectangle x y) ∧ Convex ℝ (closedAxisRectangle x y) ∧
       (interior (closedAxisRectangle x y)).Nonempty := by
  let K := closedAxisRectangle x y
  have hC : IsClosed K := (isClosed_le Complex.continuous_re.abs continuous_const).inter
    (isClosed_le Complex.continuous_im.abs continuous_const)
  have hS : K⊆closedBall 0 (Real.sqrt (x^2+y^2)) := by
    intro z hz
    rw [mem_closedBall,dist_zero_right,Real.le_sqrt (norm_nonneg _) (by positivity)]
    rw [Complex.sq_norm]
    have h1 := (sq_le_sq₀ (abs_nonneg z.re) hx.le).mpr hz.1
    have h2 := (sq_le_sq₀ (abs_nonneg z.im) hy.le).mpr hz.2
    simpa [Complex.normSq_apply,sq] using (add_le_add (by simpa [sq] using h1) (by simpa [sq] using h2))
  have hK : IsCompact K := (isCompact_closedBall _ _).of_isClosed_subset hC hS
  have hV : Convex ℝ K := by
    intro a ha b hb u v hu hv huv
    change |(u • a+v • b).re|≤x ∧ |(u • a+v • b).im|≤y
    simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    constructor
    · calc
        _ ≤ |u*a.re| + |v*b.re| := abs_add_le ..
        _ = u*|a.re| + v*|b.re| := by rw [abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg hv]
        _ ≤ u*x+v*x := add_le_add (mul_le_mul_of_nonneg_left ha.1 hu) (mul_le_mul_of_nonneg_left hb.1 hv)
        _ = x := by rw [← add_mul,huv,one_mul]
    · calc
        _ ≤ |u*a.im| + |v*b.im| := abs_add_le ..
        _ = u*|a.im| + v*|b.im| := by rw [abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg hv]
        _ ≤ u*y+v*y := add_le_add (mul_le_mul_of_nonneg_left ha.2 hu) (mul_le_mul_of_nonneg_left hb.2 hv)
        _ = y := by rw [← add_mul,huv,one_mul]
  have hOpen : IsOpen {z:ℂ | |z.re|<x ∧ |z.im|<y} :=
    (isOpen_lt Complex.continuous_re.abs continuous_const).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const)
  have hSub : {z:ℂ | |z.re|<x ∧ |z.im|<y}⊆K := fun _ h=>⟨h.1.le,h.2.le⟩
  have hIn : (0:ℂ)∈interior K := (interior_maximal hSub hOpen) (by simp [hx,hy])
  exact ⟨hK,hV,⟨0,hIn⟩⟩

theorem planarWidth_closedAxisRectangle (x y : ℝ) (hx : 0<x) (hy : 0<y) (θ : ℝ) :
    planarWidth (closedAxisRectangle x y) θ=2*(x*|Real.cos θ| + y*|Real.sin θ|) := by
  let K := closedAxisRectangle x y
  let A := x*|Real.cos θ| + y*|Real.sin θ|
  let z : ℂ := ⟨if 0≤Real.cos θ then x else -x,if 0≤Real.sin θ then y else -y⟩
  obtain ⟨hK,_,_⟩ := closedAxisRectangle_basic x y hx hy
  have hz : z∈K := by
    constructor <;> simp [z,abs_of_pos hx,abs_of_pos hy,apply_ite abs]
  have hzm : -z∈K := by
    constructor
    · simpa only [Complex.neg_re,abs_neg] using hz.1
    · simpa only [Complex.neg_im,abs_neg] using hz.2
  have hAt : planarProjection θ z=A := by
    rw [planarProjection_apply]
    dsimp only [z,A]
    split_ifs <;> simp [abs_of_nonneg,abs_of_neg,lt_of_not_ge, *] <;> ring
  have hAbs (w : ℂ) (hw : w∈K) : |planarProjection θ w|≤A := by
    rw [planarProjection_apply]
    calc
      _ ≤ |Real.cos θ*w.re| + |Real.sin θ*w.im| := abs_add_le ..
      _ = |Real.cos θ| * |w.re| + |Real.sin θ| * |w.im| := by simp only [abs_mul]
      _ ≤ A := by
        unfold A
        rw [mul_comm x _,mul_comm y _]
        exact add_le_add (mul_le_mul_of_nonneg_left hw.1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hw.2 (abs_nonneg _))
  have hF := hK.image (planarProjection θ).continuous
  have hV : (planarProjection θ '' K).Nonempty := ⟨_,mem_image_of_mem _ hz⟩
  have hS : sSup (planarProjection θ '' K)=A := by
    apply le_antisymm
    · apply csSup_le hV
      rintro _ ⟨w,hw,rfl⟩
      exact (le_abs_self _).trans (hAbs w hw)
    · rw [← hAt]
      exact le_csSup hF.bddAbove (mem_image_of_mem _ hz)
  have hI : sInf (planarProjection θ '' K)= -A := by
    apply le_antisymm ?_ (le_csInf hV ?_)
    · have he : -A=planarProjection θ (-z) := by rw [map_neg,hAt]
      rw [he]
      exact csInf_le hF.bddBelow (mem_image_of_mem _ hzm)
    · rintro _ ⟨w,hw,rfl⟩
      exact (abs_le.mp (hAbs w hw)).1
  unfold planarWidth
  rw [hS,hI]
  ring

theorem closedAxisRectangle_perimeter (x y : ℝ) (hx : 0<x) (hy : 0<y) :
    cauchyConvexPerimeter (closedAxisRectangle x y)=4*(x+y) := by
  have hs : (∫ θ in (0:ℝ)..Real.pi, |Real.sin θ|)=2 := by
    have he : (∫ θ in (0:ℝ)..Real.pi, |Real.sin θ|) = ∫ θ in (0:ℝ)..Real.pi, Real.sin θ := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [uIcc_of_le Real.pi_pos.le] at hθ
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
    rw [he,integral_sin]
    norm_num
  unfold cauchyConvexPerimeter
  simp_rw [planarWidth_closedAxisRectangle x y hx hy]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((continuous_const.mul Real.continuous_cos.abs).intervalIntegrable _ _)
      ((continuous_const.mul Real.continuous_sin.abs).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_abs_cos_half_turn,hs]
  ring

theorem closedAxisRectangle_circumcenter (x y : ℝ) (hx : 0<x) (hy : 0<y) :
    enclosingRadiusAt (closedAxisRectangle x y) 0=Real.sqrt (x^2+y^2) ∧
      ∀ b,enclosingRadiusAt (closedAxisRectangle x y) 0≤enclosingRadiusAt (closedAxisRectangle x y) b := by
  let K := closedAxisRectangle x y
  obtain ⟨hK,_,hIn⟩ := closedAxisRectangle_basic x y hx hy
  have hN : K.Nonempty := hIn.mono interior_subset
  let z : ℂ := ⟨x,y⟩
  have hz : z∈K := by constructor <;> simp [z,abs_of_pos hx,abs_of_pos hy]
  have hzm : -z∈K := by
    constructor
    · simpa only [Complex.neg_re,abs_neg] using hz.1
    · simpa only [Complex.neg_im,abs_neg] using hz.2
  have hZ : ‖z‖=Real.sqrt (x^2+y^2) := by
    rw [Complex.norm_def,Complex.normSq_apply]
    change √(x*x+y*y)=√(x^2+y^2)
    congr 1
    ring
  have hUpper : enclosingRadiusAt K 0≤‖z‖ := by
    rw [hZ]
    unfold enclosingRadiusAt
    apply csSup_le (hN.image _)
    rintro _ ⟨w,hw,rfl⟩
    change ‖w-(0:ℂ)‖≤Real.sqrt (x^2+y^2)
    rw [sub_zero,Real.le_sqrt (norm_nonneg _) (by positivity),Complex.sq_norm,Complex.normSq_apply]
    have h1 := (sq_le_sq₀ (abs_nonneg w.re) hx.le).mpr hw.1
    have h2 := (sq_le_sq₀ (abs_nonneg w.im) hy.le).mpr hw.2
    simpa [sq] using add_le_add (by simpa [sq] using h1) (by simpa [sq] using h2)
  have hLower (b : ℂ) : ‖z‖≤enclosingRadiusAt K b := by
    have h1 := enclosingRadiusAt_upper K hK hN b z hz
    have h2 := enclosingRadiusAt_upper K hK hN b (-z) hzm
    have hh := norm_add_le (z-b) (-(-z-b))
    rw [show (z-b)+(-(-z-b))=(2:ℝ) • z by module,norm_smul,Real.norm_of_nonneg (by norm_num),norm_neg] at hh
    linarith only [h1,h2,hh]
  exact ⟨(le_antisymm hUpper (hLower 0)).trans hZ,fun b=>hUpper.trans (hLower b)⟩

end
end Circumradius

namespace Circumradius
open Set Filter Metric MeasureTheory
open scoped BigOperators InnerProductSpace Topology
noncomputable section

def fixedPerimeterEigenvalues (P : ℝ) : Set ℝ :=
  { μ | ∃ Ω : Set ℂ, IsOpen Ω ∧ Convex ℝ Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
    cauchyConvexPerimeter (closure Ω)=P ∧ μ=sSup (admissibleLargestHessianParameters Ω) }

theorem positive_perimeter_eigenvalue_strict_lower (P : ℝ) (hP : 0<P)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (hC : Convex ℝ Ω)
    (hB : Bornology.IsBounded Ω) (hN : Ω.Nonempty) (hπ : cauchyConvexPerimeter (closure Ω)=P) :
    4*Real.pi^2/P^2 < sSup (admissibleLargestHessianParameters Ω) := by
  obtain ⟨b,hb,hμ⟩ := largest_hessian_principal_eigenvalue_eq_circumradius Ω hΩ hC hB hN
  let R := enclosingRadiusAt (closure Ω) b
  have hR : 0<R := positive_circumradius Ω hΩ hB.isCompact_closure hN b
  have hPR : 4*R<P := (perimeter_strictly_exceeds_four_circumradius Ω hΩ hC hB hN b hb).trans_eq hπ
  have hD : 0<2*R := by positivity
  have hQ : 0<P/2 := by positivity
  have hpr : 2*R<P/2 := by linarith only [hPR]
  have hp := (div_lt_div_iff_of_pos_left Real.pi_pos hQ hD).mpr hpr
  have h := (sq_lt_sq₀ (div_nonneg Real.pi_pos.le hQ.le) (div_nonneg Real.pi_pos.le hD.le)).mpr hp
  rw [hμ]
  convert h using 1
  field_simp [ne_of_gt hP]
  ring

def shrinkingRectangleEigenvalue (P y : ℝ) : ℝ :=
  (Real.pi/(2*Real.sqrt ((P/4-y)^2+y^2)))^2

theorem shrinkingRectangleEigenvalue_mem (P y : ℝ) (hy : 0<y) (hyP : y<P/4) :
    shrinkingRectangleEigenvalue P y∈fixedPerimeterEigenvalues P := by
  let x := P/4-y
  have hx : 0<x := sub_pos.mpr hyP
  let K := closedAxisRectangle x y
  let Ω := interior K
  obtain ⟨hK,hC,hN⟩ := closedAxisRectangle_basic x y hx hy
  have hCl : closure Ω=K := (hC.closure_interior_eq_closure_of_nonempty_interior hN).trans hK.isClosed.closure_eq
  have hB : Bornology.IsBounded Ω := hK.isBounded.subset interior_subset
  obtain ⟨b,hb,hμ⟩ := largest_hessian_principal_eigenvalue_eq_circumradius Ω isOpen_interior hC.interior hB hN
  obtain ⟨hR,hMin⟩ := closedAxisRectangle_circumcenter x y hx hy
  have he : enclosingRadiusAt K b=enclosingRadiusAt K 0 := by
    refine le_antisymm ?_ (hMin b)
    simpa [hCl] using hb 0
  refine ⟨Ω,isOpen_interior,hC.interior,hB,hN,?_,?_⟩
  · rw [hCl,closedAxisRectangle_perimeter x y hx hy]
    unfold x; ring
  · rw [hμ,hCl,he,hR]
    rfl

theorem shrinkingRectangleEigenvalue_limit (P : ℝ) (hP : 0<P) :
    Tendsto (shrinkingRectangleEigenvalue P) (𝓝 0) (𝓝 (4*Real.pi^2/P^2)) := by
  have hD : (2*Real.sqrt ((P/4-(0:ℝ))^2+(0:ℝ)^2))≠0 := by
    simp only [sub_zero,zero_pow (by decide : 2≠0),add_zero,Real.sqrt_sq (by positivity : 0≤P/4)]
    positivity
  have hC : ContinuousAt (shrinkingRectangleEigenvalue P) 0 := by
    unfold shrinkingRectangleEigenvalue
    have hcd : ContinuousAt (fun y:ℝ=>2*Real.sqrt ((P/4-y)^2+y^2)) 0 := by fun_prop
    exact ((continuousAt_const.div hcd hD).pow _)
  have he : shrinkingRectangleEigenvalue P 0=4*Real.pi^2/P^2 := by
    unfold shrinkingRectangleEigenvalue
    simp only [sub_zero,zero_pow (by decide : 2≠0),add_zero,Real.sqrt_sq (by positivity : 0≤P/4)]
    field_simp [ne_of_gt hP]
    ring
  rw [← he]
  exact hC.tendsto

theorem largest_hessian_perimeter_infimum_nonattainment (P : ℝ) (hP : 0<P) :
    IsGLB (fixedPerimeterEigenvalues P) (4*Real.pi^2/P^2) ∧
      4*Real.pi^2/P^2∉fixedPerimeterEigenvalues P := by
  let L := 4*Real.pi^2/P^2
  have hLt {μ : ℝ} (h : μ∈fixedPerimeterEigenvalues P) : L<μ := by
    obtain ⟨Ω,hΩ,hC,hB,hN,hp,he⟩ := h
    rw [he]
    exact positive_perimeter_eigenvalue_strict_lower P hP Ω hΩ hC hB hN hp
  refine ⟨⟨fun μ hμ=>(hLt hμ).le,?_⟩,fun h=>(hLt h).false⟩
  intro d hd
  by_contra! hD
  have H : ∀ᶠ t in 𝓝[>] (0:ℝ),shrinkingRectangleEigenvalue P t<d :=
    ((shrinkingRectangleEigenvalue_limit P hP).eventually (Iio_mem_nhds hD)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,hlt,h₀,h₁⟩ := (H.and (Ioo_mem_nhdsGT (show 0<P/4 by positivity))).exists
  exact (not_lt_of_ge (hd (shrinkingRectangleEigenvalue_mem P t h₀ h₁))) hlt

end
end Circumradius

namespace Circumradius
theorem largest_hessian_exact_perimeter_sInf (P : ℝ) (hP : 0<P) :
    sInf (fixedPerimeterEigenvalues P)=4*Real.pi^2/P^2 := by
  exact (largest_hessian_perimeter_infimum_nonattainment P hP).1.csInf_eq
    ⟨_,shrinkingRectangleEigenvalue_mem P (P/8) (by positivity) (by linarith only [hP])⟩
end Circumradius

#print axioms Circumradius.largest_hessian_exact_perimeter_sInf
#print axioms Circumradius.largest_hessian_perimeter_infimum_nonattainment
#print axioms Circumradius.shrinkingRectangleEigenvalue_limit
