import VBIsoUniform
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal Topology ContDiff
noncomputable section
namespace VirasoroFull
open VirasoroDistance

def vbIsoStep (f : SmoothLift) (t δ : ℝ) (ht : t∈Icc (0:ℝ) 1) (hδ : t+δ∈Icc (0:ℝ) 1) : SmoothLift :=
  (vbIsoLift f (t+δ) hδ).rightComp (VirasoroCritical.SmoothLift.inverse (vbIsoLift f t ht))

theorem vb_iso_step_apply (f : SmoothLift) (t δ : ℝ) (ht : t∈Icc (0:ℝ) 1) (hδ : t+δ∈Icc (0:ℝ) 1) (x : ℝ) :
    (vbIsoStep f t δ ht hδ).f x=x+δ*vbIsoVelocity f t ht x := by
  let g := vbIsoLift f t ht
  let y := g.inv x
  change (vbIsoLift f (t+δ) hδ).f y=x+δ*vbDisp f y
  have H := vb_iso_f f t ht y
  change g.f (g.inv x)=_ at H
  rw [g.rightInv] at H
  rw [vb_iso_f]
  linarith only [H]

theorem vb_iso_step_deriv (f : SmoothLift) (t δ : ℝ) (ht : t∈Icc (0:ℝ) 1) (hδ : t+δ∈Icc (0:ℝ) 1) (x : ℝ) :
    deriv (vbIsoStep f t δ ht hδ).f x=1+δ*deriv (vbIsoVelocity f t ht) x := by
  rw [show (vbIsoStep f t δ ht hδ).f=(fun x=>x+δ*vbIsoVelocity f t ht x) from funext (vb_iso_step_apply f t δ ht hδ)]
  exact ((hasDerivAt_id x).add (((vb_iso_velocity_smooth f t ht).differentiable (by simp) x).hasDerivAt.const_mul δ)).deriv

theorem vb_iso_step_comp (f : SmoothLift) (t δ : ℝ) (ht : t∈Icc (0:ℝ) 1) (hδ : t+δ∈Icc (0:ℝ) 1) :
    (vbIsoStep f t δ ht hδ).rightComp (vbIsoLift f t ht)=vbIsoLift f (t+δ) hδ := by
  apply SmoothLift.ext_f
  funext x
  change (vbIsoLift f (t+δ) hδ).f ((vbIsoLift f t ht).inv ((vbIsoLift f t ht).f x))=_
  rw [(vbIsoLift f t ht).leftInv]

theorem vb_iso_step_cost (f : SmoothLift) (hpos : ∀ x,0<vbDisp f x) :
    ∃ C D : ℝ,0<C ∧ 0≤D ∧
      ∀ t δ (ht : t∈Icc (0:ℝ) 1) (hδ : t+δ∈Icc (0:ℝ) 1), 0≤δ → δ≤C →
      smoothBaseDistance (1/2) (vbIsoLift f t ht) (vbIsoLift f (t+δ) hδ) ≤ ENNReal.ofReal (D*δ^2) := by
  obtain ⟨m,B,hm,hB,hU⟩ := vb_iso_uniform f hpos
  have hBp : 0<B := by linarith
  let C := (2*B)⁻¹
  let M := min (1/2:ℝ) (m/B)
  have hM : 0<M := by dsimp [M]; positivity
  let K := B^2+2*B^3/m
  have hK : 0≤K := by dsimp [K]; positivity
  let D := 2*Real.pi*(1+M⁻¹)*K
  have hD : 0≤D := by dsimp [D]; positivity
  refine ⟨C,D,by dsimp [C]; positivity,hD,?_⟩
  intro t δ ht hδ hδ0 hδC
  let v := vbIsoVelocity f t ht
  have hs := vb_iso_velocity_smooth f t ht
  have hp := vb_iso_velocity_pos f hpos t ht
  have hper := vb_iso_velocity_periodic f t ht
  let g := vbIsoLift f t ht
  let a := vbAutLift hs hp hper δ
  let b := vbIsoStep f t δ ht hδ
  have ha : smoothBaseDistance (1/2) g (a.rightComp g)=0 :=
    vb_right_zero _ a g (vb_aut_zero_distance hs hp hper hδ0)
  have h0 (x : ℝ) : |b.f x-a.f x|≤K*δ^2 := by
    rw [show b.f x=x+δ*v x from vb_iso_step_apply f t δ ht hδ x]
    rw [abs_sub_comm]
    have H := vb_aut_value_error hs hp hper hBp.le (fun x=>(hU t ht x).2.1) (fun x=>(hU t ht x).2.2.1) hδ0 x
    exact H.trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith only [show 0≤2*B^3/m by positivity]) (sq_nonneg _))
  have h1 (x : ℝ) : |deriv b.f x-deriv a.f x|≤K*δ^2 := by
    rw [show deriv b.f x=1+δ*deriv v x from vb_iso_step_deriv f t δ ht hδ x,abs_sub_comm]
    have H := vb_aut_derivative_error hs hp hper hm hBp.le (fun x=>(hU t ht x).1) (fun x=>(hU t ht x).2.1) (fun x=>(hU t ht x).2.2.1) (fun x=>(hU t ht x).2.2.2) hδ0 x
    exact H.trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith only [sq_nonneg B]) (sq_nonneg _))
  have hja (x : ℝ) : M≤deriv a.f x := by
    change M≤deriv (vbAutFlow hs hp hper δ) x
    rw [(vb_aut_space hs hp hper δ x).deriv]
    have H : v x≤B := (le_abs_self _).trans (hU t ht x).2.1
    apply (min_le_right _ _).trans
    exact (div_le_div_of_nonneg_left hm.le (hp x) H).trans
      (div_le_div_of_nonneg_right (hU t ht _).1 (hp x).le)
  have hjb (x : ℝ) : M≤deriv b.f x := by
    rw [show deriv b.f x=1+δ*deriv v x from vb_iso_step_deriv f t δ ht hδ x]
    apply (min_le_left _ _).trans
    have hA : δ*B≤1/2 := by
      have H := (le_div_iff₀ (show 0<2*B by positivity)).mp (show δ≤1/(2*B) by simpa [C,one_div] using hδC)
      linarith
    have hh := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (hU t ht x).2.2.1) hδ0
    linarith
  have hr := vb_blend_distance_bound a b hM (mul_nonneg hK (sq_nonneg _)) hja hjb h0 h1
  have H := vb_distance_triangle (1/2) g (a.rightComp g) (b.rightComp g)
  rw [ha,zero_add] at H
  rw [←vb_iso_step_comp f t δ ht hδ]
  apply H.trans ((vb_distance_right_le (1/2) a b g).trans (hr.trans _))
  dsimp [D]
  ring_nf
  exact le_rfl

#print axioms vb_iso_step_cost
end VirasoroFull
