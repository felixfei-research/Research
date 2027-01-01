import RobinSliceEvenGround
import RobinMollifierStrong
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology Interval
namespace RobinFull
open RobinInterval
set_option maxHeartbeats 850000
theorem oddRoot_nonneg_spec {η : ℝ} (hη : 0≤η) :
    oddRoot η∈Ico (π/2) π ∧ oddCurve (oddRoot η)=η := by
  rcases hη.eq_or_lt with h|h
  · rw [←h,oddRoot_zero,oddCurve_half_pi]
    exact ⟨⟨le_rfl,by linarith [Real.pi_pos]⟩,rfl⟩
  · obtain ⟨hR,hE⟩:=oddRoot_pos_spec h
    exact ⟨⟨hR.1.le,hR.2⟩,hE⟩
theorem slice_cot_riccati (k d x : ℝ) (h : sin (k*(x+d))≠0) :
    HasDerivAt (fun t=> k*cos (k*(t+d))/sin (k*(t+d)))
      (-(k^2)-(k*cos (k*(x+d))/sin (k*(x+d)))^2) x := by
  have hD : HasDerivAt (fun t : ℝ=>k*(t+d)) k x := by
    simpa using ((hasDerivAt_id x).add_const d).const_mul k
  have H := (hD.cos.const_mul k).div hD.sin h
  convert H using 1
  field_simp
theorem slice_odd_half_lower {a β : ℝ} (ha : 0<a) (hβ : 0≤β)
    (f : ℝ→ℝ) (hf : ContDiff ℝ 1 f) (hf0 : f 0=0) :
    ((oddRoot (a*β)/a)^2)*sliceMass 0 a f≤(∫ x in 0..a,(deriv f x)^2)+β*(f a)^2 := by
  let k:=oddRoot (a*β)/a
  obtain ⟨hr,hEq⟩:=oddRoot_nonneg_spec (mul_nonneg ha.le hβ)
  have hk : 0<k:=div_pos ((by positivity : 0<π/2).trans_le hr.1) ha
  have hka : k*a=oddRoot (a*β):=div_mul_cancel₀ _ ha.ne'
  let d:= (π-oddRoot (a*β))/(2*k)
  have hd : 0<d:=div_pos (sub_pos.mpr hr.2) (by positivity)
  have hkd : k*(a+d)<π := by
    have H : k*d=(π-oddRoot (a*β))/2 := by dsimp [d]; field_simp
    rw [mul_add,hka,H]
    linarith [hr.2]
  let δ (n : ℕ):=robinMollRadius d n
  have hδ n : 0<δ n:=robin_moll_radius_pos hd n
  have hδd n : δ n≤d:=robin_moll_radius_le hd n
  have hSin (n : ℕ) (x : ℝ) (hx : x∈Icc 0 a) : 0<sin (k*(x+δ n)) :=
    sin_pos_of_pos_of_lt_pi (mul_pos hk (add_pos_of_nonneg_of_pos hx.1 (hδ n)))
      ((mul_le_mul_of_nonneg_left (add_le_add hx.2 (hδd n)) hk.le).trans_lt hkd)
  let R (n : ℕ):=fun x=>k*cos (k*(x+δ n))/sin (k*(x+δ n))
  have hR (n : ℕ) : ContinuousOn (R n) (Icc 0 a) :=
    (continuousOn_const.mul (continuous_cos.comp (by fun_prop : Continuous (fun x:ℝ=>k*(x+δ n)))).continuousOn).div
      ((continuous_sin.comp (by fun_prop : Continuous (fun x:ℝ=>k*(x+δ n)))).continuousOn)
      (fun x hx=>(hSin n x hx).ne')
  have H (n : ℕ) := slice_riccati_lower ha.le f (R n) hf (hR n) (fun x hx=>slice_cot_riccati k (δ n) x (hSin n x hx).ne')
  have hL : Tendsto δ atTop (𝓝 0):=robin_moll_radius_tendsto d
  have hS : sin (k*a)≠0 := by
    rw [hka]
    exact (sin_pos_of_pos_of_lt_pi ((by positivity : 0<π/2).trans_le hr.1) hr.2).ne'
  have hlim : Tendsto (fun n=>R n a) atTop (𝓝 (-β)) := by
    have hArg : Tendsto (fun n=>k*(a+δ n)) atTop (𝓝 (k*a)) := by
      simpa using (tendsto_const_nhds.add hL).const_mul k
    have H := ((continuous_cos.continuousAt.tendsto.comp hArg).const_mul k).div
      (continuous_sin.continuousAt.tendsto.comp hArg) hS
    have hE : k*cos (k*a)/sin (k*a)= -β := by
      rw [hka]
      change -oddRoot (a*β)*cos (oddRoot (a*β))/sin (oddRoot (a*β))=a*β at hEq
      unfold k
      have hsin:=hS
      rw [hka] at hsin
      field_simp at hEq ⊢
      linarith
    simpa [R,hE] using H
  have hineq : k^2*sliceMass 0 a f+(-β)*(f a)^2≤∫ x in 0..a,(deriv f x)^2 := by
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds.add (hlim.mul_const ((f a)^2))) tendsto_const_nhds
    filter_upwards with n
    simpa [hf0] using H n
  linarith
#print axioms oddRoot_nonneg_spec
#print axioms slice_cot_riccati
#print axioms slice_odd_half_lower
end RobinFull
