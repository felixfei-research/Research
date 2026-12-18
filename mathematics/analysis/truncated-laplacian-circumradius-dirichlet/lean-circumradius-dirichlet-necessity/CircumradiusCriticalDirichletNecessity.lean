import CircumradiusActualViscosityEigenvalue
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

namespace Circumradius
open Set Filter Metric
open scoped Topology BigOperators InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem compact_caratheodory_hull (S : Set E) (hS : IsCompact S) (hN : S.Nonempty) :
    IsCompact (convexHull ℝ S) := by
  classical
  let n := Module.finrank ℝ E+1
  let P := stdSimplex ℝ (Fin n) ×ˢ Set.pi univ (fun _ : Fin n=>S)
  let F : (Fin n→ℝ) × (Fin n→E) → E := fun p=>∑ i,p.1 i • p.2 i
  have hP : IsCompact P := (isCompact_stdSimplex _).prod (isCompact_univ_pi fun _=>hS)
  have hF : Continuous F := by
    unfold F
    apply continuous_finset_sum _ (fun i _=>?_)
    exact (continuous_apply i).comp continuous_fst |>.smul ((continuous_apply i).comp continuous_snd)
  suffices F '' P=convexHull ℝ S by rw [← this]; exact hP.image hF
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨a,pts⟩,hp,rfl⟩
    exact mem_convexHull_of_exists_fintype a pts hp.1.1 hp.1.2
      (fun i=>hp.2 i (mem_univ _)) rfl
  · intro x hx
    obtain ⟨ι,hi,v,w,hv,hInd,hw,hSum,hxSum⟩ := eq_pos_convex_span_of_mem_convexHull hx
    letI : Fintype ι := hi
    have hcard : Fintype.card ι≤n :=
      hInd.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    obtain ⟨p,hp⟩ := hN
    let J := ι⊕Fin (n-Fintype.card ι)
    let e : J ≃ Fin n := Fintype.equivOfCardEq (by
      dsimp [J]
      rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
      omega)
    let W : J→ℝ := Sum.elim w (fun _=>0)
    let V : J→E := Sum.elim v (fun _=>p)
    let a : Fin n→ℝ := W∘e.symm
    let pts : Fin n→E := V∘e.symm
    have ha (i : Fin n) : 0≤a i := by
      cases he : e.symm i with
      | inl j => simpa [a,W,he] using (hw j).le
      | inr j => simp [a,W,he]
    have hpts (i : Fin n) : pts i∈S := by
      cases he : e.symm i with
      | inl j => simpa [pts,V,he] using hv (mem_range_self j)
      | inr j => simpa [pts,V,he] using hp
    have ha1 : ∑ i,a i=1 := by
      calc
        _ = ∑ j: J,a (e j) := (e.sum_comp a).symm
        _ = _ := by simp [a,W,J,Fintype.sum_sum_type,hSum]
    have hPtsSum : ∑ i,a i • pts i=x := by
      calc
        _ = ∑ j : J,a (e j) • pts (e j) := (e.sum_comp (fun i=>a i • pts i)).symm
        _ = _ := by simp [a,pts,W,V,J,Fintype.sum_sum_type,hxSum]
    exact ⟨(a,pts),⟨⟨ha,ha1⟩,fun i _=>hpts i⟩,hPtsSum⟩

theorem circumcenter_actual_finite_balance
    (K : Set E) (hK : IsCompact K) (hN : K.Nonempty) (b : E)
    (hMin : ∀ d,enclosingRadiusAt K b≤enclosingRadiusAt K d) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι→ℝ) (x : ι→E),
      (∀ i,0≤a i) ∧ (∑ i,a i=1) ∧
      (∀ i,x i∈K ∧ ‖x i-b‖=enclosingRadiusAt K b) ∧ (∑ i,a i • x i=b) := by
  classical
  let S := circContact K b
  have hS : IsCompact S := by
    apply IsCompact.image _ (continuous_id.sub continuous_const)
    exact hK.inter_right (isClosed_eq ((continuous_id.sub continuous_const).norm) continuous_const)
  have hSN : S.Nonempty := by
    obtain ⟨x,hx,he⟩ := enclosingRadiusAt_achieved K hK hN b
    exact ⟨x-b,x,⟨hx,he.symm⟩,rfl⟩
  have hC := (compact_caratheodory_hull S hS hSN).isClosed
  have hB := circumcenter_balanced_contacts K hK hN b hMin
  rw [hC.closure_eq] at hB
  obtain ⟨ι,hi,a,v,ha,ha1,hv,hv0⟩ := mem_convexHull_iff_exists_fintype.mp hB
  letI : Fintype ι := hi
  have hx (i : ι) : ∃ x∈K,‖x-b‖=enclosingRadiusAt K b ∧ x-b=v i := by
    obtain ⟨x,hx,he⟩ := hv i
    exact ⟨x,hx.1,hx.2,he⟩
  choose x hx hr hEq using hx
  have he (i : ι) : x i=b+v i := by rw [← hEq i,add_sub_cancel]
  refine ⟨ι,hi,a,x,ha,ha1,fun i=>⟨hx i,hr i⟩,?_⟩
  simp_rw [he,smul_add,Finset.sum_add_distrib]
  rw [← Finset.sum_smul,ha1,hv0,one_smul,add_zero]

end
end Circumradius

#print axioms Circumradius.circumcenter_actual_finite_balance

namespace Circumradius
open Set Filter Metric
open scoped Topology BigOperators InnerProductSpace
noncomputable section

def minusAngleCotangent (t : ℝ) : ℝ := -t*Real.cos t/Real.sin t

def squaredRadiusComparison (k s : ℝ) : ℝ := minusAngleCotangent (k*Real.sqrt s)

theorem minusAngleCotangent_derivative (t : ℝ) (ht : Real.sin t≠0) :
    HasDerivAt minusAngleCotangent
      (-Real.cos t/Real.sin t+t/(Real.sin t)^2) t := by
  have hd := (((hasDerivAt_id t).neg.mul (Real.hasDerivAt_cos t))).div (Real.hasDerivAt_sin t) ht
  convert hd using 1
  simp only [Pi.neg_apply, Pi.mul_apply, id_eq]
  have h := Real.sin_sq_add_cos_sq t
  field_simp [ht]
  nlinarith only [congrArg (fun r=>t*r) h]

theorem minusAngleCotangent_two_jets :
    HasDerivAt minusAngleCotangent (Real.pi/2) (Real.pi/2) ∧
      HasDerivAt (deriv minusAngleCotangent) 2 (Real.pi/2) := by
  let t := Real.pi/2
  have hs : Real.sin t=1 := Real.sin_pi_div_two
  have hc : Real.cos t=0 := Real.cos_pi_div_two
  have hn : Real.sin t≠0 := by rw [hs]; norm_num
  have hv : HasDerivAt minusAngleCotangent t t := by
    simpa [hs,hc] using minusAngleCotangent_derivative t hn
  have hNear : ∀ᶠ x in 𝓝 t, Real.sin x≠0 :=
    Real.continuous_sin.continuousAt (isOpen_ne.mem_nhds hn)
  have hEq : deriv minusAngleCotangent =ᶠ[𝓝 t]
      fun x=>-Real.cos x/Real.sin x+x/(Real.sin x)^2 := by
    filter_upwards [hNear] with x hx
    exact (minusAngleCotangent_derivative x hx).deriv
  have hd1 := (Real.hasDerivAt_cos t).neg.div (Real.hasDerivAt_sin t) hn
  have hd2 := (hasDerivAt_id t).div ((Real.hasDerivAt_sin t).pow 2) (pow_ne_zero _ hn)
  have hd := hd1.add hd2
  have hd' : HasDerivAt (fun x=>-Real.cos x/Real.sin x+x/(Real.sin x)^2) 2 t := by
    convert hd using 1
    norm_num [hs,hc]
  exact ⟨hv,hd'.congr_of_eventuallyEq hEq⟩

theorem squaredRadiusComparison_at_critical
    (k R : ℝ) (hk : 0<k) (hR : 0<R) (hcrit : k*R=Real.pi/2) :
    squaredRadiusComparison k (R^2)=0 ∧
      HasDerivAt (squaredRadiusComparison k) (k^2/2) (R^2) ∧
      HasDerivAt (deriv (squaredRadiusComparison k)) (k^2/(4*R^2)) (R^2) ∧
      ContDiffAt ℝ 2 (squaredRadiusComparison k) (R^2) := by
  let F := squaredRadiusComparison k
  let h := fun s=>k*Real.sqrt s
  let z := R^2
  have hz : 0<z := sq_pos_of_pos hR
  have hzSqrt : Real.sqrt z=R := Real.sqrt_sq hR.le
  have hzT : h z=Real.pi/2 := by rw [show h z=k*Real.sqrt z from rfl,hzSqrt,hcrit]
  have hF0 : F z=0 := by
    change minusAngleCotangent (h z)=0
    rw [hzT]
    simp [minusAngleCotangent]
  have hdH (s : ℝ) (hs : 0<s) : HasDerivAt h (k/(2*Real.sqrt s)) s := by
    convert ((Real.hasDerivAt_sqrt (ne_of_gt hs)).const_mul k) using 1
    ring
  have hdH0 : HasDerivAt h (k/(2*R)) z := by simpa [hzSqrt] using hdH z hz
  have hDf : HasDerivAt minusAngleCotangent (k*R) (h z) := by
    rw [hzT,hcrit]
    exact minusAngleCotangent_two_jets.1
  have hD : HasDerivAt F (k^2/2) z := by
    convert hDf.comp z hdH0 using 1
    field_simp [ne_of_gt hR] <;> ring
  have hDnear : ∀ᶠ s in 𝓝 z,deriv F s =
      deriv minusAngleCotangent (h s)*(k/(2*Real.sqrt s)) := by
    have h1 : ∀ᶠ s in 𝓝 z,0<s := Ioi_mem_nhds hz
    have hcont : Continuous h := by unfold h; fun_prop
    have h2 : ∀ᶠ s in 𝓝 z,Real.sin (h s)≠0 := by
      have hne : Real.sin (h z)≠0 := by rw [hzT,Real.sin_pi_div_two]; norm_num
      exact (Real.continuous_sin.comp hcont).continuousAt (isOpen_ne.mem_nhds hne)
    filter_upwards [h1,h2] with s hs ht
    change deriv (minusAngleCotangent ∘ h) s = _
    rw [((minusAngleCotangent_derivative (h s) ht).comp s (hdH s hs)).deriv,
      (minusAngleCotangent_derivative (h s) ht).deriv]
  have hdZ : HasDerivAt (deriv minusAngleCotangent) 2 (h z) := by
    rw [hzT]
    exact minusAngleCotangent_two_jets.2
  have ha : HasDerivAt (fun s=>deriv minusAngleCotangent (h s)) (2*(k/(2*R))) z :=
    hdZ.comp z hdH0
  have hb : HasDerivAt (fun s=>k/(2*Real.sqrt s)) (-k/(4*R^3)) z := by
    have hsq := (Real.hasDerivAt_sqrt (ne_of_gt hz)).const_mul (2:ℝ)
    have hh := (hasDerivAt_const z k).div hsq (by rw [hzSqrt]; positivity)
    convert hh using 1
    rw [hzSqrt]
    field_simp [ne_of_gt hR] <;> ring
  have hg : HasDerivAt (fun s=>deriv minusAngleCotangent (h s)*(k/(2*Real.sqrt s))) (k^2/(4*R^2)) z := by
    convert ha.mul hb using 1
    rw [hzSqrt,hDf.deriv]
    field_simp [ne_of_gt hR] <;> ring
  have hD2 := hg.congr_of_eventuallyEq hDnear
  have hC : ContDiffAt ℝ 2 F z := by
    have hc : ContDiffAt ℝ 2 minusAngleCotangent (h z) := by
      unfold minusAngleCotangent
      exact ((contDiffAt_id.neg).mul Real.contDiff_cos.contDiffAt).div Real.contDiff_sin.contDiffAt
        (by rw [hzT,Real.sin_pi_div_two]; norm_num)
    exact hc.comp z (contDiffAt_const.mul (Real.contDiffAt_sqrt (ne_of_gt hz)))
  exact ⟨hF0,hD,hD2,hC⟩

theorem squaredRadiusComparison_increasing_convex_near_critical
    (k R : ℝ) (hk : 0<k) (hR : 0<R) (hcrit : k*R=Real.pi/2) :
    ∃ ε : ℝ, 0<ε ∧
      StrictMonoOn (squaredRadiusComparison k) (Icc (R^2-ε) (R^2+ε)) ∧
      ConvexOn ℝ (Icc (R^2-ε) (R^2+ε)) (squaredRadiusComparison k) ∧
      squaredRadiusComparison k (R^2)=0 := by
  let F := squaredRadiusComparison k
  let z := R^2
  obtain ⟨hF0,hD,hD2,hC⟩ := squaredRadiusComparison_at_critical k R hk hR hcrit
  obtain ⟨U,hU,hFU⟩ := hC.contDiffOn (m:=2) le_rfl (by simp)
  obtain ⟨r,hr,hrSub⟩ := Metric.mem_nhds_iff.mp hU
  have hCB : ContDiffOn ℝ 2 F (ball z r) := hFU.mono hrSub
  have hCD₁ := hCB.deriv_of_isOpen (m:=1) isOpen_ball (by norm_num)
  have hCD₂ := hCD₁.deriv_of_isOpen (m:=0) isOpen_ball (by norm_num)
  have hT₁ := hCD₁.continuousOn.continuousAt (ball_mem_nhds z hr)
  have hT₂ := hCD₂.continuousOn.continuousAt (ball_mem_nhds z hr)
  have hp₁ : ∀ᶠ s in 𝓝 z,0<deriv F s := hT₁ (Ioi_mem_nhds (by rw [hD.deriv]; positivity))
  have hp₂ : ∀ᶠ s in 𝓝 z,0<deriv (deriv F) s :=
    hT₂ (Ioi_mem_nhds (by rw [hD2.deriv]; positivity))
  obtain ⟨r',hr',hU'⟩ := Metric.mem_nhds_iff.mp (inter_mem (ball_mem_nhds z hr) (inter_mem hp₁ hp₂))
  let ε := r'/2
  have hε : 0<ε := by dsimp [ε]; positivity
  let I := Icc (z-ε) (z+ε)
  have hI : I⊆ball z r' := by
    intro x hx
    rw [mem_ball,Real.dist_eq,abs_lt]
    have h1 := hx.1
    have h2 := hx.2
    dsimp [ε] at h1 h2
    constructor <;> linarith only [h1,h2,hr']
  have hIB : I⊆ball z r := fun x hx=>(hU' (hI hx)).1
  have hIc : Convex ℝ I := convex_Icc _ _
  refine ⟨ε,hε,?_,?_,hF0⟩
  · exact strictMonoOn_of_deriv_pos hIc (hCB.continuousOn.mono hIB)
      (fun x hx=>(hU' (hI (interior_subset hx))).2.1)
  · exact convexOn_of_deriv2_nonneg' hIc ((hCB.differentiableOn (by norm_num)).mono hIB)
      ((hCD₁.differentiableOn (by norm_num)).mono hIB)
      (fun x hx=>(hU' (hI hx)).2.2.le)

end
end Circumradius

#print axioms Circumradius.squaredRadiusComparison_increasing_convex_near_critical

namespace Circumradius
open Set Filter Metric
open scoped Topology BigOperators InnerProductSpace
noncomputable section
theorem viscosity_line_zero_right_harmonic (κ q : ℝ) (hκ : 0<κ)
    (hq : 0<q) (h₂ : κ*q<Real.pi)
    (I : Set ℝ) (hI : IsOpen I) (hIC : Convex ℝ I) (hSub : Icc (0:ℝ) q⊆I)
    (u : ℝ→ℝ) (hu : LowerSemicontinuousOn u I) (hp : ∀ x∈I,0<u x)
    (hv : ViscosityLineSupersolution I (κ^2) u) (t : ℝ) (ht : t∈Icc (0:ℝ) q) :
    u 0*Real.cos (κ*t)+((-u 0*Real.cos (κ*q))/Real.sin (κ*q))*Real.sin (κ*t) ≤ u t := by
  let A := u 0
  have h0 : u 0=A := rfl
  have hκq : 0<κ*q := mul_pos hκ hq
  have hsinq : 0<Real.sin (κ*q) := Real.sin_pos_of_mem_Ioo ⟨hκq,h₂⟩
  let B := (-A*Real.cos (κ*q))/Real.sin (κ*q)

  let w := fun t=>A*Real.cos (κ*t)+B*Real.sin (κ*t)
  have hw0 : w 0=A := by simp [w]
  have hwq : w q=0 := by
    dsimp only [w,B]
    rw [div_mul_cancel₀ _ (ne_of_gt hsinq)]
    ring
  let ell := (κ+Real.pi/q)/2
  have hell : κ<ell := by dsimp [ell]; linarith only [(lt_div_iff₀ hq).mpr h₂]
  have hell0 : 0<ell := hκ.trans hell
  have hellq : ell*q<Real.pi := by
    dsimp only [ell]
    have he : Real.pi/q*q=Real.pi := div_mul_cancel₀ _ (ne_of_gt hq)
    nlinarith only [he,h₂]
  let σ := fun t=>Real.cos (ell*(t-q/2))
  have hσPos (t : ℝ) (ht : t∈Icc (0:ℝ) q) : 0<σ t := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · nlinarith only [mul_nonneg hell0.le ht.1,hellq]
    · nlinarith only [mul_le_mul_of_nonneg_left ht.2 hell0.le,hellq]
  have hwd (t : ℝ) : HasDerivAt w (-A*κ*Real.sin (κ*t)+B*κ*Real.cos (κ*t)) t := by
    have he := (hasDerivAt_id t).const_mul κ
    convert (((Real.hasDerivAt_cos (κ*t)).comp t he).const_mul A).add
      (((Real.hasDerivAt_sin (κ*t)).comp t he).const_mul B) using 1
    simp
    ring
  have hwODE (t : ℝ) (_ : t∈Icc (0:ℝ) q) : deriv (deriv w) t+κ^2*w t=0 := by
    rw [show deriv w=(fun t=>-A*κ*Real.sin (κ*t)+B*κ*Real.cos (κ*t)) from funext (fun t=>(hwd t).deriv)]
    have he := (hasDerivAt_id t).const_mul κ
    have hd : HasDerivAt (fun x=>-A*κ*Real.sin (κ*x)+B*κ*Real.cos (κ*x))
        ((-A*κ)*(Real.cos (κ*t)*κ)+(B*κ)*(-Real.sin (κ*t)*κ)) t := by
      simpa [Function.comp_def] using ((((Real.hasDerivAt_sin (κ*t)).comp t he).const_mul (-A*κ)).add
        (((Real.hasDerivAt_cos (κ*t)).comp t he).const_mul (B*κ)))
    rw [hd.deriv]
    dsimp [w]
    ring
  have hσd (t : ℝ) : HasDerivAt σ (-ell*Real.sin (ell*(t-q/2))) t := by
    have he := ((hasDerivAt_id t).sub_const (q/2)).const_mul ell
    convert (Real.hasDerivAt_cos (ell*(t-q/2))).comp t he using 1
    simp
    ring
  have hσODE (t : ℝ) (ht : t∈Icc (0:ℝ) q) : deriv (deriv σ) t+κ^2*σ t<0 := by
    rw [show deriv σ=(fun t=>-ell*Real.sin (ell*(t-q/2))) from funext (fun t=>(hσd t).deriv)]
    have he := ((hasDerivAt_id t).sub_const (q/2)).const_mul ell
    have hd : HasDerivAt (fun x=>-ell*Real.sin (ell*(x-q/2))) (-ell*(Real.cos (ell*(t-q/2))*ell)) t := by
      simpa [Function.comp_def] using (((Real.hasDerivAt_sin (ell*(t-q/2))).comp t he).const_mul (-ell))
    rw [hd.deriv]
    have hneg := mul_neg_of_neg_of_pos (sub_neg.mpr ((sq_lt_sq₀ hκ.le hell0.le).mpr hell)) (hσPos t ht)
    change _+κ^2*σ t<0
    dsimp only [σ] at *
    nlinarith only [hneg]
  have hwC : ContDiff ℝ 2 w := by unfold w; fun_prop
  have hσC : ContDiff ℝ 2 σ := by unfold σ; fun_prop

  change w t ≤ u t
  have huw : ContinuousOn u (Icc 0 q) :=
    ((viscosity_line_concave I hIC _ (sq_nonneg κ) u hu hp hv).continuousOn hI).mono hSub
  exact viscosity_line_compare_harmonic I (κ^2) u w σ hv 0 q hq hSub huw hwC hσC
    hwODE hσODE hσPos (by rw [hw0,h0]) (hwq.trans_le (hp q (hSub ⟨hq.le,le_rfl⟩)).le) t ht

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem centered_weighted_distance_sq {ι : Type*} [Fintype ι]
    (a : ι→ℝ) (v : ι→E) (b x : E) (R : ℝ)
    (h1 : ∑ i,a i=1) (hb : ∑ i,a i • v i=b) (hR : ∀ i,‖v i-b‖=R) :
    ∑ i,a i*‖v i-x‖^2=R^2+‖x-b‖^2 := by
  classical
  have hb0 : ∑ i,a i • (v i-b)=0 := by
    simp_rw [smul_sub,Finset.sum_sub_distrib]
    rw [hb,← Finset.sum_smul,h1,one_smul,sub_self]
  have he (i : ι) : ‖v i-x‖^2=R^2-2*⟪v i-b,x-b⟫_ℝ+‖x-b‖^2 := by
    rw [show v i-x=(v i-b)-(x-b) by abel,norm_sub_sq_real,hR]
  have hint : ∑ i,a i*⟪v i-b,x-b⟫_ℝ=0 := by
    simp_rw [← real_inner_smul_left]
    rw [← sum_inner,hb0]
    simp
  simp_rw [he,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp_rw [mul_left_comm (a _) 2,← Finset.mul_sum,← Finset.sum_mul,hint,h1]
  ring

theorem strict_contact_angle_average_of_close {ι : Type*} [Fintype ι]
    (a : ι→ℝ) (v : ι→E) (b : E) (k R : ℝ)
    (hk : 0<k) (hR : 0<R) (hcrit : k*R=Real.pi/2)
    (ha : ∀ i,0≤a i) (h1 : ∑ i,a i=1) (hb : ∑ i,a i • v i=b) (hr : ∀ i,‖v i-b‖=R) :
    ∃ δ : ℝ, 0<δ ∧ ∀ x, x≠b → ‖x-b‖<δ →
       (∀ i, 0<‖v i-x‖ ∧ k*‖v i-x‖<Real.pi) ∧
       0<∑ i,a i*squaredRadiusComparison k (‖v i-x‖^2) := by
  classical
  obtain ⟨ε,hε,hm,hC,h0⟩ := squaredRadiusComparison_increasing_convex_near_critical k R hk hR hcrit
  let δ := min (R/2) (min 1 (ε/(2*(2*R+1))))
  have hδ : 0<δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,?_⟩
  intro x hne hx
  let d := ‖x-b‖
  have hd : 0<d := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hdR : d<R/2 := hx.trans_le (min_le_left ..)
  have hd1 : d<1 := hx.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hdε : d<ε/(2*(2*R+1)) := hx.trans_le ((min_le_right ..).trans (min_le_right ..))
  have hds : d*(2*R+d)<ε := by
    have h := (lt_div_iff₀ (by positivity : 0<2*(2*R+1))).mp hdε
    nlinarith only [h, hε, mul_le_mul_of_nonneg_left hd1.le hd.le]
  have hdif (i : ι) : |‖v i-x‖-R|≤d := by
    have h := abs_norm_sub_norm_le (v i-x) (v i-b)
    rw [hr i,show (v i-x)-(v i-b)= -(x-b) by abel,norm_neg] at h
    exact h
  have hside (i : ι) : 0<‖v i-x‖ ∧ ‖v i-x‖<2*R := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hdif i)
    constructor <;> linarith only [hl,hu,hdR,hR]
  refine ⟨fun i=>⟨(hside i).1,?_⟩,?_⟩
  · have hh := mul_lt_mul_of_pos_left (hside i).2 hk
    nlinarith only [hh,hcrit]
  let I := Icc (R^2-ε) (R^2+ε)
  have hmem (i : ι) : ‖v i-x‖^2∈I := by
    have ha0 : 0≤‖v i-x‖+R := by positivity
    have ha1 : ‖v i-x‖+R≤2*R+d := by
      have hh := (abs_le.mp (hdif i)).2
      linarith only [hh]
    have hbound := (mul_le_mul (hdif i) ha1 ha0 hd.le)
    have hlt : |‖v i-x‖^2-R^2|<ε := calc
      _ = |‖v i-x‖-R| * (‖v i-x‖+R) := by
        rw [← abs_of_nonneg ha0,← abs_mul]
        congr 1
        ring
      _ ≤ d*(2*R+d) := hbound
      _ < ε := hds
    obtain ⟨hl,hu⟩ := abs_lt.mp hlt
    constructor <;> linarith only [hl,hu]
  have hmean := hC.1.sum_mem (fun i (_ : i∈Finset.univ)=>ha i) h1
    (fun i (_ : i∈Finset.univ)=>hmem i)
  have hJ := hC.map_sum_le (fun i (_ : i∈Finset.univ)=>ha i) h1
    (fun i (_ : i∈Finset.univ)=>hmem i)
  have hbase : R^2∈I := by constructor <;> linarith only [hε]
  have he := centered_weighted_distance_sq a v b x R h1 hb hr
  simp only [smul_eq_mul] at hmean hJ
  have hlt : R^2<∑ i,a i*‖v i-x‖^2 := by rw [he]; linarith only [sq_pos_of_pos hd]
  have hstrict := hm hbase hmean hlt
  rw [h0] at hstrict
  exact hstrict.trans_le hJ

end
end Circumradius

namespace Circumradius
open Set Filter Metric
open scoped Topology BigOperators InnerProductSpace
noncomputable section

theorem strict_contact_shrink {ι : Type*} [Fintype ι] (a L : ι→ℝ) (k : ℝ)
    (hL : ∀ i,0<L i) (hK : ∀ i,k*L i<Real.pi) (hk : 0<k)
    (h : 0<∑ i,a i*squaredRadiusComparison k ((L i)^2)) :
    ∃ β : ℝ, 0<β ∧ β<1 ∧ 0<∑ i,a i*squaredRadiusComparison k ((β*L i)^2) := by
  classical
  let f := fun β:ℝ=>∑ i,a i*squaredRadiusComparison k ((β*L i)^2)
  have hf : ContinuousAt f 1 := by
    have H (i : ι) : ContinuousAt (fun β:ℝ=>a i*squaredRadiusComparison k ((β*L i)^2)) 1 := by
      have hs : Real.sin (k*Real.sqrt (((1:ℝ)*L i)^2))≠0 := by
        rw [one_mul,Real.sqrt_sq (hL i).le]
        exact ne_of_gt (Real.sin_pos_of_mem_Ioo ⟨mul_pos hk (hL i),hK i⟩)
      dsimp only [squaredRadiusComparison,minusAngleCotangent]
      exact continuousAt_const.mul ((by fun_prop : ContinuousAt (fun β:ℝ=>
           -(k*Real.sqrt ((β*L i)^2))*Real.cos (k*Real.sqrt ((β*L i)^2))) 1).div
          (by fun_prop) hs)
    have Hall (t : Finset ι) : ContinuousAt
        (fun β:ℝ=>∑ i ∈ t,a i*squaredRadiusComparison k ((β*L i)^2)) 1 := by
      induction t using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using (continuousAt_const : ContinuousAt (fun _ : ℝ=> (0:ℝ)) 1)
      | insert i u hi ih => simpa only [Finset.sum_insert hi] using (H i).add ih
    exact Hall Finset.univ
  have hpos : 0<f 1 := by simpa [f] using h
  have hh : ∀ᶠ β in 𝓝[<] (1:ℝ),0<f β :=
    (hf.tendsto.eventually (Ioi_mem_nhds hpos)).filter_mono nhdsWithin_le_nhds
  have H : ∀ᶠ β in 𝓝[<] (1:ℝ),0<f β ∧ β∈Ioo 0 1 :=
    hh.and (Ioo_mem_nhdsLT zero_lt_one)
  obtain ⟨β,hβ,h0,h1⟩ := H.exists
  exact ⟨β,h0,h1,hβ⟩

theorem weighted_ray_harmonic_initial_increase {ι : Type*} [Fintype ι]
    (a q : ι→ℝ) (k A : ℝ) (hk : 0<k) (hA : 0<A)
    (hq : ∀ i,0<q i) (hK : ∀ i,k*q i<Real.pi)
    (h1 : ∑ i,a i=1) (havg : 0<∑ i,a i*squaredRadiusComparison k ((q i)^2)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), A<∑ i,a i*(A*Real.cos (k*(s*q i))+
      ((-A*Real.cos (k*q i))/Real.sin (k*q i))*Real.sin (k*(s*q i))) := by
  classical
  let B := fun i=> (-A*Real.cos (k*q i))/Real.sin (k*q i)
  let w := fun i (s:ℝ)=>A*Real.cos (k*(s*q i))+B i*Real.sin (k*(s*q i))
  let W := fun s=>∑ i,a i*w i s
  have hw (i : ι) : HasDerivAt (w i) (A*squaredRadiusComparison k ((q i)^2)) 0 := by
    have hlin := (((hasDerivAt_id (0:ℝ)).mul_const (q i)).const_mul k)
    have hcos := ((Real.hasDerivAt_cos (k*((0:ℝ)*q i))).comp 0 hlin).const_mul A
    have hsin := ((Real.hasDerivAt_sin (k*((0:ℝ)*q i))).comp 0 hlin).const_mul (B i)
    convert hcos.add hsin using 1
    simp only [zero_mul,mul_zero,Real.sin_zero,neg_zero,Real.cos_zero,one_mul,add_zero,zero_add]
    unfold B squaredRadiusComparison minusAngleCotangent
    rw [Real.sqrt_sq (hq i).le]
    ring
  have hD : HasDerivAt W (A*(∑ i,a i*squaredRadiusComparison k ((q i)^2))) 0 := by
    have hh := HasDerivAt.fun_sum (A:=fun i s=>a i*w i s) (u:=Finset.univ)
      (fun i _=>(hw i).const_mul (a i))
    convert hh using 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hW : W 0=A := by
    simp only [W,w,zero_mul,mul_zero,Real.cos_zero,Real.sin_zero,mul_one,add_zero]
    rw [← Finset.sum_mul,h1,one_mul]
  have H := (hasDerivAt_iff_tendsto_slope_left_right.mp hD).2
    (Ioi_mem_nhds (mul_pos hA havg))
  filter_upwards [H,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with s hs hsg
  have hs' : 0<slope W 0 s := hs
  rw [slope_def_field,sub_zero] at hs'
  change A<W s
  rw [← hW]
  exact sub_pos.mp ((div_pos_iff_of_pos_right hsg).mp hs')

end
end Circumradius

namespace Circumradius
open Set Filter Metric
open scoped Topology BigOperators InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem critical_contact_ray_increase
    (Ω : Set E) (hΩ : IsOpen Ω) (hC : Convex ℝ Ω) (u : E→ℝ) (k : ℝ)
    (hk : 0<k) (hu : LowerSemicontinuousOn u Ω) (hp : ∀ x∈Ω,0<u x)
    (hv : LargestHessianViscositySuper Ω (k^2) u)
    {ι : Type*} [Fintype ι] (a : ι→ℝ) (v : ι→E) (b x : E)
    (hx : x∈Ω) (hV : ∀ i,v i∈closure Ω)
    (ha : ∀ i,0≤a i) (h1 : ∑ i,a i=1) (hb : ∑ i,a i • v i=b)
    (hL : ∀ i,0<‖v i-x‖ ∧ k*‖v i-x‖<Real.pi)
    (havg : 0<∑ i,a i*squaredRadiusComparison k (‖v i-x‖^2)) :
    ∃ α : ℝ, 0<α ∧ α<1 ∧ u x<u (x+α • (b-x)) := by
  classical
  let L := fun i=>‖v i-x‖
  obtain ⟨β,hβ,hβ1,hβavg⟩ := strict_contact_shrink a L k
    (fun i=>(hL i).1) (fun i=>(hL i).2) hk havg
  let q := fun i=>β*L i
  have hq : ∀ i,0<q i := fun i=>mul_pos hβ (hL i).1
  have hK : ∀ i,k*q i<Real.pi := by
    intro i
    exact (mul_lt_mul_of_pos_left (mul_lt_of_lt_one_left (hL i).1 hβ1) hk).trans (hL i).2
  have hS := weighted_ray_harmonic_initial_increase a q k (u x) hk (hp x hx) hq hK h1 hβavg
  obtain ⟨s,hs,hs0,hs1⟩ := (hS.and (Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1))).exists
  let α := s*β
  have hα : 0<α := mul_pos hs0 hβ
  have hα1 : α<1 := mul_lt_one_of_nonneg_of_lt_one_left hs0.le hs1 hβ1.le
  have hsegment (i : ι) (r : ℝ) (hr : 0≤r) (hr1 : r<1) : x+r • (v i-x)∈Ω := by
    have H := hC.combo_interior_closure_mem_interior (by simpa [hΩ.interior_eq] using hx) (hV i)
      (a:=1-r) (b:=r) (sub_pos.mpr hr1) hr (by ring)
    apply interior_subset
    convert H using 1
    module
  have H (i : ι) : u x*Real.cos (k*(s*q i))+
        ((-u x*Real.cos (k*q i))/Real.sin (k*q i))*Real.sin (k*(s*q i)) ≤
        u (x+α • (v i-x)) := by
    let e := (L i)⁻¹ • (v i-x)
    have hLi := (hL i).1
    have he : ‖e‖=1 := by
      dsimp only [e]
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hLi.le)]
      exact inv_mul_cancel₀ (ne_of_gt hLi)
    let I := axisPreimage Ω x e
    let f := fun t:ℝ=>u (x+t • e)
    have hSub : Icc (0:ℝ) (q i)⊆I := by
      intro t ht
      have ht0 : 0≤t*(L i)⁻¹ := mul_nonneg ht.1 (inv_nonneg.mpr hLi.le)
      have ht1 : t*(L i)⁻¹<1 := by
        have hle := mul_le_mul_of_nonneg_right ht.2 (inv_nonneg.mpr hLi.le)
        have heq : q i*(L i)⁻¹=β := by
          dsimp only [q]
          rw [mul_assoc,mul_inv_cancel₀ (ne_of_gt hLi),mul_one]
        rw [heq] at hle
        exact hle.trans_lt hβ1
      change x+t • e∈Ω
      rw [show t • e=(t*(L i)⁻¹) • (v i-x) by simp only [e,smul_smul]]
      exact hsegment i _ ht0 ht1
    have ht : s*q i∈Icc (0:ℝ) (q i) :=
      ⟨mul_nonneg hs0.le (hq i).le,mul_le_of_le_one_left (hq i).le hs1.le⟩
    have hLine := largest_hessian_viscosity_restrict_axis Ω hΩ (k^2) u hu hp hv x e he
    have hh := viscosity_line_zero_right_harmonic k (q i) hk (hq i) (hK i)
      I (axisPreimage_open Ω hΩ x e) (axisPreimage_convex Ω hC x e) hSub
      f (axisPreimage_lowerSemicontinuous Ω u hu x e) (fun t ht=>hp _ ht) hLine _ ht
    have heq : (s*q i) • e=α • (v i-x) := by
      simp only [e,smul_smul,q,α]
      rw [← mul_assoc s β (L i),mul_assoc,mul_inv_cancel₀ (ne_of_gt hLi),mul_one]
    simpa only [f,zero_smul,add_zero,heq] using hh
  have huC := largest_hessian_super_concave Ω hΩ hC (k^2) (sq_nonneg k) u hu hp hv
  have hJ := huC.le_map_sum (fun i (_:i∈Finset.univ)=>ha i) h1
    (fun i (_:i∈Finset.univ)=>hsegment i α hα.le hα1)
  have hexp : ∑ i,a i • (x+α • (v i-x))=x+α • (b-x) := by
    simp_rw [smul_add]
    rw [Finset.sum_add_distrib,← Finset.sum_smul,h1,one_smul]
    simp_rw [smul_comm (a _) α,← Finset.smul_sum,smul_sub,Finset.sum_sub_distrib,hb,
      ← Finset.sum_smul,h1,one_smul,smul_sub]
  rw [hexp] at hJ
  simp only [smul_eq_mul] at hJ
  exact ⟨α,hα,hα1,hs.trans_le ((Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (H i) (ha i))).trans hJ)⟩

theorem no_positive_critical_viscosity_supersolution_zero_trace_at_boundary_center [Nontrivial E]
    (Ω : Set E) (hΩ : IsOpen Ω) (hC : Convex ℝ Ω) (hN : Ω.Nonempty)
    (hK : IsCompact (closure Ω)) (b : E)
    (hb : ∀ d,enclosingRadiusAt (closure Ω) b≤enclosingRadiusAt (closure Ω) d)
    (hbc : b∈closure Ω) (hbo : b∉Ω) (u : E→ℝ)
    (hu : LowerSemicontinuousOn u Ω) (hp : ∀ x∈Ω,0<u x)
    (htrace : ContinuousWithinAt u (closure Ω) b) (h0 : u b=0) :
    ¬ LargestHessianViscositySuper Ω ((Real.pi/(2*enclosingRadiusAt (closure Ω) b))^2) u := by
  classical
  intro hv
  let R := enclosingRadiusAt (closure Ω) b
  have hNC : (closure Ω).Nonempty := hN.mono subset_closure
  have hR : 0<R := by
    obtain ⟨y,hy⟩ := hN
    exact (norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_of_not_mem hy hbo))).trans_le
      (enclosingRadiusAt_upper (closure Ω) hK hNC b y (subset_closure hy))
  let k := Real.pi/(2*R)
  have hk : 0<k := div_pos Real.pi_pos (by positivity)
  have hkR : k*R=Real.pi/2 := by dsimp [k]; field_simp [ne_of_gt hR]
  obtain ⟨ι,hι,a,v,ha,ha1,hvR,hvB⟩ := circumcenter_actual_finite_balance (closure Ω)
    hK (hN.mono subset_closure) b hb
  letI : Fintype ι := hι
  obtain ⟨δ,hδ,hClose⟩ := strict_contact_angle_average_of_close
    a v b k R hk hR hkR ha ha1 hvB (fun i=>(hvR i).2)
  obtain ⟨y,hy⟩ := hN
  let p := fun t:ℝ=>b+t • (y-b)
  have hpC : Continuous p := by unfold p; fun_prop
  let T := min (1/2) (δ/(2*(‖y-b‖+1)))
  have hT : 0<T := by dsimp [T]; positivity
  have hT1 : T<1 := (min_le_left ..).trans_lt (by norm_num)
  have hInside (t : ℝ) (ht0 : 0<t) (ht1 : t≤T) : p t∈Ω := by
    have H := hC.combo_interior_closure_mem_interior (by simpa [hΩ.interior_eq] using hy) hbc
      (a:=t) (b:=1-t) ht0 (sub_nonneg.mpr (ht1.trans hT1.le)) (by ring)
    apply interior_subset
    convert H using 1
    change b+t • (y-b)=_
    module
  have hPc : ∀ t∈Icc 0 T,p t∈closure Ω := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with he|hh
    · simpa [← he,p] using hbc
    · exact subset_closure (hInside t hh ht.2)
  have hCactual := (largest_hessian_super_concave Ω hΩ hC (k^2) (sq_nonneg k) u hu hp hv).continuousOn hΩ
  have hUC : ContinuousOn (u ∘ p) (Icc 0 T) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with he|hh
    · subst t
      have heq : p 0=b := by simp [p]
      exact (heq ▸ htrace).comp hpC.continuousAt.continuousWithinAt hPc
    · exact (hCactual.continuousAt (hΩ.mem_nhds (hInside t hh ht.2))).comp_continuousWithinAt
        hpC.continuousAt.continuousWithinAt
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨T,⟨hT.le,le_rfl⟩⟩ hUC
  have ht0 : 0<t := by
    by_contra! hh
    have he : t=0 := le_antisymm hh ht.1
    have hc := hmax (show T∈Icc 0 T from ⟨hT.le,le_rfl⟩)
    have hpos := hp _ (hInside T hT le_rfl)
    rw [he] at hc
    simp only [Function.comp_apply,p,zero_smul,add_zero,h0] at hc
    exact hpos.not_le hc
  let x := p t
  have hx : x∈Ω := hInside t ht0 ht.2
  have hdist : ‖x-b‖<δ := by
    dsimp only [x,p]
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht0]
    have ht' := ht.2.trans (min_le_right _ _)
    have ht'' := (le_div_iff₀ (by positivity : 0<2*(‖y-b‖+1))).mp ht'
    nlinarith only [ht'',ht0,hδ]
  obtain ⟨hL,havg⟩ := hClose x (ne_of_mem_of_not_mem hx hbo) hdist
  obtain ⟨α,hα,hα1,hbetter⟩ := critical_contact_ray_increase Ω hΩ hC u k hk hu hp hv a v b x
    hx (fun i=>(hvR i).1) ha ha1 hvB hL havg
  let t' := (1-α)*t
  have ht' : t'∈Icc 0 T :=
    ⟨mul_nonneg (sub_nonneg.mpr hα1.le) ht0.le,
      (mul_le_of_le_one_left ht0.le (sub_le_self _ hα.le)).trans ht.2⟩
  have heq : x+α • (b-x)=p t' := by
    dsimp only [x,p,t']
    module
  rw [heq] at hbetter
  exact hbetter.not_le (hmax ht')

end
end Circumradius

#print axioms Circumradius.no_positive_critical_viscosity_supersolution_zero_trace_at_boundary_center

namespace Circumradius
open Set
open scoped BigOperators
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

theorem critical_positive_zero_boundary_trace_requires_interior_center
    (Ω : Set E) (hΩ : IsOpen Ω) (hC : Convex ℝ Ω) (hN : Ω.Nonempty)
    (hK : IsCompact (closure Ω)) (b : E)
    (hb : ∀ d,enclosingRadiusAt (closure Ω) b≤enclosingRadiusAt (closure Ω) d)
    (u : E→ℝ) (hu : LowerSemicontinuousOn u Ω) (hp : ∀ x∈Ω,0<u x)
    (htrace : ∀ z∈frontier Ω,ContinuousWithinAt u (closure Ω) z ∧ u z=0)
    (hv : LargestHessianViscositySuper Ω ((Real.pi/(2*enclosingRadiusAt (closure Ω) b))^2) u) :
    b∈Ω := by
  classical
  obtain ⟨ι,hι,a,v,ha,h1,hvK,hEq⟩ := circumcenter_actual_finite_balance (closure Ω)
    hK (hN.mono subset_closure) b hb
  letI : Fintype ι := hι
  have hB : b∈closure Ω := by
    rw [← hEq]
    exact hC.closure.sum_mem (fun i (_:i∈Finset.univ)=>ha i) h1 (fun i (_:i∈Finset.univ)=>(hvK i).1)
  by_contra hB'
  have hFr : b∈frontier Ω := by
    rw [frontier,hΩ.interior_eq]
    exact ⟨hB,hB'⟩
  have ht := htrace b hFr
  exact no_positive_critical_viscosity_supersolution_zero_trace_at_boundary_center Ω hΩ hC hN hK b hb
    hB hB' u hu hp ht.1 ht.2 hv

end
end Circumradius

#print axioms Circumradius.critical_positive_zero_boundary_trace_requires_interior_center
