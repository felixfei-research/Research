import ChasmanActualDilationWeakGraph

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 3000000

lemma plate_scaledDomain_cancel {d:ℕ}{a:ℝ}(ha:0<a)(Ω:Set (Fin d→ℝ)):
    plateScaledDomain a⁻¹ (plateScaledDomain a Ω)=Ω:=by
  ext x
  change a•(a⁻¹•x)∈Ω ↔ x∈Ω
  rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]

lemma plate_weak_energy_dilation {d:ℕ}(a σ τ:ℝ)
    (G:Fin d→(Fin d→ℝ)→ℝ)(H:Fin d→Fin d→(Fin d→ℝ)→ℝ)(x:Fin d→ℝ):
    plateWeakEnergy σ (a^2*τ) (fun j z=>a*G j (a•z))
      (fun j k z=>a^2*H j k (a•z)) x=
      a^4*plateWeakEnergy σ τ G H (a•x):=by
  simp only [plateWeakEnergy,mul_pow,←Finset.mul_sum]
  ring

/-- Exact scaling of the physical bending/tension Rayleigh quotient.
The tension in length-normalized coordinates is a² τ. -/
theorem plate_dilation_rayleigh_quotient {d:ℕ}{a:ℝ}(ha:0<a){Ω:Set (Fin d→ℝ)}
    (hΩ:MeasurableSet Ω)(σ τ:ℝ)
    (F:(Fin d→ℝ)→ℝ)(G:Fin d→(Fin d→ℝ)→ℝ)(H:Fin d→Fin d→(Fin d→ℝ)→ℝ):
    (∫x in plateScaledDomain a Ω,plateWeakEnergy σ (a^2*τ)
      (fun j z=>a*G j (a•z)) (fun j k z=>a^2*H j k (a•z)) x) /
      (∫x in plateScaledDomain a Ω,(F (a•x))^2)=
      a^4*((∫y in Ω,plateWeakEnergy σ τ G H y)/(∫y in Ω,(F y)^2)):=by
  simp_rw [plate_weak_energy_dilation]
  rw [integral_const_mul,plate_dilation_integral ha hΩ (fun y=>plateWeakEnergy σ τ G H y),
    plate_dilation_integral ha hΩ (fun y=>(F y)^2)]
  have hS:((a^d)⁻¹:ℝ)≠0:=inv_ne_zero (pow_ne_zero _ ha.ne')
  rw [←mul_assoc,mul_comm (a^4) ((a^d)⁻¹),mul_assoc,mul_div_mul_left _ _ hS,mul_div_assoc]

/-- Every genuine admissible positive-mass mean-zero Rayleigh witness
pulls back to an admissible normalized witness. -/
theorem plate_rayleigh_dilation_mem {d:ℕ}{a:ℝ}(ha:0<a){Ω:Set (Fin d→ℝ)}
    (hΩ:MeasurableSet Ω){σ τ q:ℝ}(hq:q∈plateRayleighSet Ω σ τ):
    a^4*q∈plateRayleighSet (plateScaledDomain a Ω) σ (a^2*τ):=by
  obtain ⟨F,G,H,hH,hmean,hm,rfl⟩:=hq
  refine ⟨fun x=>F (a•x),fun j x=>a*G j (a•x),fun j k x=>a^2*H j k (a•x),
    plate_weakH2_dilation ha hΩ hH,?_,?_,?_⟩
  · rw [plate_dilation_integral ha hΩ F,hmean,mul_zero]
  · rw [plate_dilation_integral ha hΩ (fun y=>F y^2)]
    exact mul_pos (inv_pos.mpr (pow_pos ha _)) hm
  · exact (plate_dilation_rayleigh_quotient ha hΩ σ τ F G H).symm

/-- Exact equality of actual weak-H² Rayleigh sets, from the forward
and inverse changes of variable. No classical eigenfunction or
Sobolev spectral identification is assumed. -/
theorem plate_rayleighSet_dilation {d:ℕ}{a:ℝ}(ha:0<a){Ω:Set (Fin d→ℝ)}
    (hΩ:MeasurableSet Ω)(σ τ:ℝ):
    plateRayleighSet (plateScaledDomain a Ω) σ (a^2*τ)=
      (fun q:ℝ=>a^4*q) '' plateRayleighSet Ω σ τ := by
  apply subset_antisymm
  · intro q hq
    have hP:=plate_rayleigh_dilation_mem (inv_pos.mpr ha) (plate_scaledDomain_measurable hΩ) hq
    rw [plate_scaledDomain_cancel ha] at hP
    have E:(a⁻¹)^2*(a^2*τ)=τ:=by rw [←mul_assoc,←mul_pow,inv_mul_cancel₀ ha.ne'];norm_num
    rw [E] at hP
    refine ⟨(a⁻¹)^4*q,hP,?_⟩
    change a^4*((a⁻¹)^4*q)=q
    rw [←mul_assoc,←mul_pow,mul_inv_cancel₀ ha.ne'];norm_num
  · rintro q ⟨r,hr,rfl⟩
    exact plate_rayleigh_dilation_mem ha hΩ hr

/-- Exact actual infimum scaling on any measurable domain in the
admissible parameter range, including the empty-set convention. -/
theorem plate_firstRayleigh_dilation {d:ℕ}{a:ℝ}(ha:0<a){Ω:Set (Fin d→ℝ)}
    (hΩ:MeasurableSet Ω){σ τ:ℝ}(hτ:0≤τ)(hσ:σ<1)(hσ':0<1+((d:ℝ)-1)*σ):
    plateFirstRayleigh (plateScaledDomain a Ω) σ (a^2*τ)=a^4*plateFirstRayleigh Ω σ τ := by
  unfold plateFirstRayleigh
  rw [plate_rayleighSet_dilation ha hΩ]
  by_cases hS:(plateRayleighSet Ω σ τ).Nonempty
  · exact ((OrderIso.mulLeft₀ (a^4) (pow_pos ha _)).map_csInf' hS
      (plateRayleighSet_bddBelow Ω hτ hσ hσ')).symm
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    rw [hS,Set.image_empty,Real.sInf_empty,mul_zero]

#print axioms plate_rayleighSet_dilation
#print axioms plate_firstRayleigh_dilation
end
end ChasmanFreePlate
