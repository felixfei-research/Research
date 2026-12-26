import KleinGordonGlobalRayIntegrability

open scoped ENNReal NNReal
open Set Filter
namespace KGActual
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 300000
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

abbrev RayOperatorFamily (a b : ℝ) := C(Icc a b,Wiener→L[ℂ] Wiener)

noncomputable def rayResolventFamily (a b : ℝ) (ha : 0<a) (hab : a≤b) (p : ℂ) : RayOperatorFamily a b :=
  if hp : p.im≠0 then
    ⟨fun t=>rayInverseCLM p t a ha t.2.1 hp,rayInverse_continuous p a b ha hab hp⟩
  else 0

theorem rayResolventFamily_apply (a b : ℝ) (ha : 0<a) (hab : a≤b) (p : ℂ) (hp : p.im≠0) (t : Icc a b) :
    rayResolventFamily a b ha hab p t=rayInverseCLM p t a ha t.2.1 hp := by
  simp [rayResolventFamily,hp]

/-- Resolvent identity in the Banach algebra of continuous operator families
on the whole compact real parameter segment, not merely separate scalar
coordinate analyticity. -/
theorem rayResolventFamily_identity (a b : ℝ) (ha : 0<a) (hab : a≤b) (p0 p : ℂ)
    (hp0 : p0.im≠0) (hp : p.im≠0) :
    let R0 := rayResolventFamily a b ha hab p0
    let R := rayResolventFamily a b ha hab p
    let H : RayOperatorFamily a b := ⟨fun t=>((t:ℝ):ℂ)^2 • R0 t,by fun_prop⟩
    (1-((p0^2-p^2) • H))*R=R0 := by
  dsimp only
  apply ContinuousMap.ext
  intro t
  rw [ContinuousMap.mul_apply,ContinuousMap.sub_apply,ContinuousMap.one_apply,ContinuousMap.smul_apply]
  change (1-((p0^2-p^2) • (((t:ℝ):ℂ)^2 • rayResolventFamily a b ha hab p0 t)))*rayResolventFamily a b ha hab p t=rayResolventFamily a b ha hab p0 t
  rw [rayResolventFamily_apply _ _ _ _ p0 hp0 t,rayResolventFamily_apply _ _ _ _ p hp t]
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext n
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply]
  simp only [lp.coeFn_sub,lp.coeFn_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [rayInverseCLM_apply,rayInverseCLM_apply,rayInverseCLM_apply]
  let r0 := rayInverseMultiplier (p0*((t:ℝ):ℂ)) n
  let r := rayInverseMultiplier (p*((t:ℝ):ℂ)) n
  change r*v n-(p0^2-p^2)*((((t:ℝ):ℂ)^2)*(r0*(r*v n)))=r0*v n
  by_cases hn : n%2=1
  · let d0 := (p0*((t:ℝ):ℂ))^2-((n:ℂ)^2-1)
    let d := (p*((t:ℝ):ℂ))^2-((n:ℂ)^2-1)
    have h0 : d0*r0=1 := rayInverseMultiplier_exact p0 t (ha.trans_le t.2.1) hp0 n hn
    have h : d*r=1 := rayInverseMultiplier_exact p t (ha.trans_le t.2.1) hp n hn
    have hd : (p0^2-p^2)*((t:ℝ):ℂ)^2=d0-d := by dsimp [d0,d];ring
    calc
      _ = (r-(d0-d)*r0*r)*v n := by rw [←hd];ring
      _ = ((1-d0*r0)*r+(d*r)*r0)*v n := by ring
      _ = _ := by rw [h0,h];ring
  · have hr0 : r0=0 := by simp [r0,rayInverseMultiplier,hn]
    have hr : r=0 := by simp [r,rayInverseMultiplier,hn]
    rw [hr0,hr]
    ring

/-- The exact nonreal diagonal inverse is holomorphic as a map of
complex direction into the complete sup-norm space of continuous resolvent
operator families. This establishes transverse, uniform-in-time holomorphy
of the physical linear inverse. -/
theorem actual_rayResolventFamily_analyticAt (a b : ℝ) (ha : 0<a) (hab : a≤b) (p0 : ℂ) (hp0 : p0.im≠0) :
    AnalyticAt ℂ (rayResolventFamily a b ha hab) p0 := by
  let R0 := rayResolventFamily a b ha hab p0
  let H : RayOperatorFamily a b := ⟨fun t=>((t:ℝ):ℂ)^2 • R0 t,by fun_prop⟩
  let D : ℂ→RayOperatorFamily a b := fun p=>1-((p0^2-p^2) • H)
  have hZ : AnalyticAt ℂ (fun p:ℂ=>p0^2-p^2) p0 := by fun_prop
  have hH : AnalyticAt ℂ (fun p:ℂ=>(p0^2-p^2) • H) p0 := hZ.smul (analyticAt_const (v:=H))
  have hD : AnalyticAt ℂ D p0 := (analyticAt_const (v:=(1:RayOperatorFamily a b))).sub hH
  have hD0 : D p0=1 := by
    change 1-(p0^2-p0^2) • H=1
    rw [sub_self]
    have hzero : (0:ℂ) • H=0 := zero_smul ℂ H
    rw [hzero,sub_zero]
  have hInv : AnalyticAt ℂ Ring.inverse (D p0) := by
    rw [hD0]
    exact analyticAt_inverse (𝕜:=ℂ) (A:=RayOperatorFamily a b) (1 : (RayOperatorFamily a b)ˣ)
  have hInvD : AnalyticAt ℂ (fun p=>Ring.inverse (D p)) p0 := hInv.comp hD
  have hA : AnalyticAt ℂ (fun p=>Ring.inverse (D p)*R0) p0 :=
    show AnalyticAt ℂ ((fun p:ℂ=>Ring.inverse (D p)) * (fun _=>R0)) p0 from
      AnalyticAt.mul (𝕜:=ℂ) (A:=RayOperatorFamily a b) (f:=fun p:ℂ=>Ring.inverse (D p)) (g:=fun _=>R0) hInvD (analyticAt_const (v:=R0))
  apply hA.congr
  have hnr : ∀ᶠ p in nhds p0,p.im≠0 := by
    exact (Complex.continuous_im.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hp0))
  have hsmall : ∀ᶠ p in nhds p0,‖(p0^2-p^2) • H‖<1 := by
    have hcont : ContinuousAt (fun p:ℂ=>‖(p0^2-p^2) • H‖) p0 := ContinuousAt.norm (f:=fun p:ℂ=>(p0^2-p^2) • H) hH.continuousAt
    change (fun p:ℂ=>‖(p0^2-p^2) • H‖) ⁻¹' (Iio 1) ∈ nhds p0
    apply hcont.preimage_mem_nhds
    apply isOpen_Iio.mem_nhds
    change ‖(p0^2-p0^2) • H‖<1
    rw [sub_self,show (0:ℂ) • H=0 from zero_smul ℂ H]
    exact (show ‖(0:RayOperatorFamily a b)‖=0 from @norm_zero (RayOperatorFamily a b) _).trans_lt zero_lt_one
  filter_upwards [hnr,hsmall] with p hp hsmall
  have hUnit : IsUnit (D p) := isUnit_one_sub_of_norm_lt_one (x:=(p0^2-p^2) • H) hsmall
  have he : D p*rayResolventFamily a b ha hab p=R0 := rayResolventFamily_identity a b ha hab p0 p hp0 hp
  rw [←he]
  calc
    _ = (Ring.inverse (D p)*D p)*rayResolventFamily a b ha hab p := (mul_assoc (Ring.inverse (D p)) (D p) (rayResolventFamily a b ha hab p)).symm
    _ = _ := by rw [Ring.inverse_mul_cancel (D p) hUnit,one_mul]

end KGActual
#print axioms KGActual.rayResolventFamily_identity
#print axioms KGActual.actual_rayResolventFamily_analyticAt
