import RobinLocalScalarWeak
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
namespace RobinFull
open FermionicReservoir
set_option maxHeartbeats 1400000
theorem interval_weak_cutoff_derivative {I : Set ℝ} {u j η : ℝ→ℝ}
    (hu : IntervalLocalIntegral I u) (hj : IntervalLocalIntegral I j)
    (hw : IntervalWeakDerivative I u j) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    {a b : ℝ} (hS : tsupport η⊆Icc a b) (hI : Icc a b⊆I) :
    ScalarWeakDerivative (fun x=>η x*u x) (fun x=>η x*j x+deriv η x*u x) := by
  intro φ hφ hφc
  have hφS : tsupport (fun x=>η x*φ x)⊆tsupport η:=by
    apply closure_mono
    intro x hx
    by_contra hh
    exact hx (by dsimp;rw [Function.notMem_support.mp hh,zero_mul])
  have H:=hw (fun x=>η x*φ x) (hη.mul hφ) hc.mul_right (hφS.trans (hS.trans hI))
  have hηD:=hη.continuous_deriv (by simp)
  have hφD:=hφ.continuous_deriv (by simp)
  have hSη : tsupport (deriv η)⊆Icc a b:=(closure_minimal support_deriv_subset isClosed_closure).trans hS
  have h1:=local_integral_mul_cutoff hu (hηD.mul hφ.continuous) (a:=a) (b:=b) (by
    apply (show tsupport (fun x=>deriv η x*φ x)⊆tsupport (deriv η) from closure_mono (by
      intro x hx;by_contra hh;exact hx (by dsimp;rw [Function.notMem_support.mp hh,zero_mul]))).trans hSη) hI
  have h2:=local_integral_mul_cutoff hu (hη.continuous.mul hφD) (a:=a) (b:=b) (by
    apply (show tsupport (fun x=>η x*deriv φ x)⊆tsupport η from closure_mono (by
      intro x hx;by_contra hh;exact hx (by dsimp;rw [Function.notMem_support.mp hh,zero_mul]))).trans hS) hI
  have hD : ∀ x,deriv (fun t=>η t*φ t) x=deriv η x*φ x+η x*deriv φ x:=by
    intro x
    exact (((hη.differentiable (by simp) x).hasDerivAt).mul ((hφ.differentiable (by simp) x).hasDerivAt)).deriv
  simp_rw [hD,add_mul] at H
  rw [integral_add h1 h2] at H
  have h3:=local_integral_mul_cutoff hj (hη.continuous.mul hφ.continuous) (a:=a) (b:=b) (hφS.trans hS) hI
  have hL : (∫ x,deriv φ x*(η x*u x))=∫ x,(η x*deriv φ x)*u x:=by
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by ring
  have hR : (∫ x,φ x*(η x*j x+deriv η x*u x))=
      (∫ x,(η x*φ x)*j x)+(∫ x,(deriv η x*φ x)*u x):=by
    rw [←integral_add h3 h1]
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by ring
  rw [hL,hR]
  linarith
theorem interval_local_continuous_rep {I : Set ℝ} {u j : ℝ→ℝ}
    (hm : Measurable u) (hjm : Measurable j) (hu : IntervalLocalIntegral I u) (hj : IntervalLocalIntegral I j)
    (hw : IntervalWeakDerivative I u j) {a b c d : ℝ} (hI : Icc a b⊆I) (hac : a<c) (hdb : d<b) :
    ∃ U : ℝ→ℝ,Continuous U ∧ u=ᵐ[volume.restrict (Icc c d)] U ∧
      ∀ x y : ℝ, x∈Ioo c d→y∈Ioo c d→U y-U x=∫ t in x..y,j t := by
  obtain ⟨η,hη,hηC,hηS,hηOne⟩:=smooth_interval_cutoff hac hdb
  let F:=fun x=>η x*u x
  let G:=fun x=>η x*j x+deriv η x*u x
  have hFI:=local_integral_mul_cutoff hu hη.continuous hηS hI
  have hGI : Integrable G volume:=(local_integral_mul_cutoff hj hη.continuous hηS hI).add
    (local_integral_mul_cutoff hu (hη.continuous_deriv (by simp)) ((closure_minimal support_deriv_subset isClosed_closure).trans hηS) hI)
  have hWeak:=interval_weak_cutoff_derivative hu hj hw hη hηC hηS hI
  obtain ⟨C,hC⟩:=scalarWeakDerivative_continuous_representative F G
    (hη.continuous.measurable.mul hm) hFI.locallyIntegrable hGI hWeak
  let U:=fun x=>weakPrimitive G x+C
  refine ⟨U,(weakPrimitive_continuous hGI).add continuous_const,?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae (s:=Icc c d) hC] with x hx hh
    change η x*u x=U x at hh
    rwa [hηOne x hx,one_mul] at hh
  · intro x y hx hy
    change weakPrimitive G y+C-(weakPrimitive G x+C)=_
    rw [show weakPrimitive G y+C-(weakPrimitive G x+C)=weakPrimitive G y-weakPrimitive G x by ring]
    unfold weakPrimitive
    rw [intervalIntegral.integral_Iic_sub_Iic hGI.integrableOn hGI.integrableOn]
    apply intervalIntegral.integral_congr
    intro t ht
    have hT : t∈Ioo c d := by
      rw [uIcc] at ht
      exact ⟨(lt_min hx.1 hy.1).trans_le ht.1,ht.2.trans_lt (max_lt hx.2 hy.2)⟩
    have hEq : η =ᶠ[𝓝 t] (fun _=>1) := by
      filter_upwards [Ioo_mem_nhds hT.1 hT.2] with z hz
      exact hηOne z ⟨hz.1.le,hz.2.le⟩
    have hDer : deriv η t=0:=by rw [hEq.deriv_eq];simp
    simp [G,hηOne t ⟨hT.1.le,hT.2.le⟩,hDer]
#print axioms interval_weak_cutoff_derivative
#print axioms interval_local_continuous_rep
end RobinFull
