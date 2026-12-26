import KleinGordonDiskResolventFamily

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

noncomputable def physicalDiskRayStep (p : ℂ) (a b : ℝ) (hp : diskRayGood b p) (ha : 0<a) (hab : a≤b)
    (G : RayFunctions a b) : RayFunctions a b :=
  ⟨fun t=>diskRayInverseCLM p a b ha t hp (G t),
    (diskRayInverse_continuous p a b ha hab hp).clm_apply G.continuous⟩

/-- Any actual Volterra source solution for the known nonlinear history gives
the joined full nonlinear ray state, including the exact matching endpoint.
No additional smallness or uniqueness of that source solution is assumed. -/
theorem rayState_from_disk_volterra (c : ℕ→ℂ) (p : ℂ)
    (a b : ℝ) (hp : diskRayGood b p) (ha : 0<a) (hab : a≤b) (hb2 : b≤2*a)
    (g : ℝ→Wiener) (hg : RayState c p a g)
    (L : ℝ) (hL : 1≤L) (hcoef : ∀ n,‖c n‖≤L^(n+1)) (hodd : ∀ n,¬Odd (n+3)→c n=0)
    (G : RayFunctions a b)
    (hG : ∀ t : Icc a b, G t=rayNonlinear c g t+
      ∫ s in a..(t:ℝ),wienerConvolution (rayDerivativeKernel c g ((t:ℝ)-s))
        (diskRayInverseCLM p a b ha (clampInterval a b hab s) hp (G (clampInterval a b hab s)))) :
    let v := physicalDiskRayStep p a b hp ha hab G
    RayState c p b (extendRay g a b hab v) ∧ AgreeThrough (extendRay g a b hab v) g a ∧
      v ⟨a,le_rfl,hab⟩=g a := by
  let v := physicalDiskRayStep p a b hp ha hab G
  let ta : Icc a b := ⟨a,le_rfl,hab⟩
  have hGa : G ta=rayNonlinear c g a := by
    have h := hG ta
    change G ta=rayNonlinear c g a+∫ s in a..a,_ at h
    simpa using h
  have hvA : v ta=g a := by
    ext n
    change diskRayInverseCLM p a b ha ta hp (G ta) n=g a n
    rw [hGa]
    by_cases hn : n%2=1
    · rw [diskRayInverseCLM_apply,←hg.equation a ⟨ha.le,le_rfl⟩ n,←mul_assoc,mul_comm (rayInverseMultiplier (p*(a:ℂ)) n)]
      rw [disk_ray_inverse_exact p a b a ha ta.2 hp n hn,one_mul]
    · rw [diskRayInverseCLM_even_zero p a b ha ta hp _ n hn,hg.odd a n hn]
  have hvOdd : ∀ t,WienerParity (v t) 1 := by
    intro t n hn
    exact diskRayInverseCLM_even_zero p a b ha t hp (G t) n hn
  let f := extendRay g a b hab v
  have hfB := extendRay_boundedIntegrable g a b hab v hg.bounded
  have hfC := extendRay_causal g a b hab ha.le v hg.causal
  have hfO := extendRay_odd g a b hab v hg.odd hvOdd
  have hfA := extendRay_old g a b hab v
  have hfS := extendRay_step g a b hab v hg.cutoff hvA
  have hfH : rayHistory f a=g := extendRay_history_eq g a b hab v hg.cutoff
  have hfEqOld := rayNonlinear_agreeThrough c f g a hfC hg.causal hfA
  obtain ⟨hi,F0,hF0,hfb⟩ := hfB
  let M := max L (max F0 b)
  have hM : 1≤M := hL.trans (le_max_left _ _)
  have hFM : F0≤M := (le_max_left _ _).trans (le_max_right _ _)
  have hbM : b≤M := (le_max_right _ _).trans (le_max_right _ _)
  have hLM : L≤M := le_max_left _ _
  have hcoefM : ∀ n,‖c n‖≤M^(n+1) :=
    fun n=>(hcoef n).trans (pow_le_pow_left₀ (by linarith) hLM _)
  have hbound : ∀ t∈Icc 0 M, ‖f t‖≤M := fun t _=>(hfb t).trans hFM
  have hGactual : ∀ t : Icc a b, rayNonlinear c f t=G t := by
    intro t
    have htM : (t:ℝ)∈Icc a M := ⟨t.2.1,t.2.2.trans hbM⟩
    have hsplit := actual_ray_known_history_forcing f ⟨hi,F0,hF0,hfb⟩ hfC a M ha.le hM hbound c hcoefM t htM (t.2.2.trans hb2)
    rw [hfH] at hsplit
    rw [hsplit,hG t]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le t.2.1] at hs
    have hs' : s∈Icc a b := ⟨hs.1,hs.2.trans t.2.2⟩
    have hfs : f s=v ⟨s,hs'⟩ := hfS ⟨s,hs'⟩
    dsimp only
    rw [hfs,clampInterval_of_mem a b hab s hs',wienerConvolution_comm]
    rfl
  refine ⟨⟨⟨hi,F0,hF0,hfb⟩,hfC,extendRay_zero_after g a b hab v hg.cutoff,
    extendRay_continuous g a b hab v hg.continuous hg.cutoff hvA,hfO,?_⟩,hfA,hvA⟩
  intro t ht n
  change ((p*(t:ℂ))^2-((n:ℂ)^2-1))*f t n=rayNonlinear c f t n
  by_cases hta : t≤a
  · have hfo : f t=g t := hfA t hta
    rw [hfo,hfEqOld t hta]
    exact hg.equation t ⟨ht.1,hta⟩ n
  · have hta' : t∈Icc a b := ⟨le_of_not_ge hta,ht.2⟩
    let tt : Icc a b := ⟨t,hta'⟩
    by_cases hn : n%2=1
    · have hsol : ((p*(t:ℂ))^2-((n:ℂ)^2-1))*f t n=G tt n := by
        rw [show f t=v tt from hfS tt]
        exact diskRayInverseCLM_exact p a b ha tt hp (G tt) n hn
      rw [hsol,←hGactual tt]
    · rw [hfO t n hn,mul_zero]
      have hs := actual_rayNonlinear_odd f ⟨hi,F0,hF0,hfb⟩ hfC hfO c hodd M hM hbound hcoefM t ⟨ht.1,ht.2.trans hbM⟩ n hn
      rw [hs]

end KGActual
#print axioms KGActual.rayState_from_disk_volterra
