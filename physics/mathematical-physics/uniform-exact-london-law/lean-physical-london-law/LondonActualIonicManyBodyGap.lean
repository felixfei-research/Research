import LondonActualPhysicalPauliSlots
import LondonActualAtomicNormalizedCoreGap
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 24000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S]
variable {I:Type*} [Fintype I] [DecidableEq I]

lemma london_site_update_contDiff (x:S→E)(i:S):ContDiff ℝ 1 (fun t:E=>Function.update x i t):=by
  apply contDiff_pi.2
  intro k
  by_cases hk:k=i
  · subst k
    simpa only [Function.update_self] using (contDiff_id (𝕜:=ℝ) (n:=1) (E:=E))
  · simpa only [Function.update_of_ne hk] using (contDiff_const (𝕜:=ℝ) (n:=1) (c:=x k) (E:=E))

/-- Exact physical excitation lower bound for every coordinate of
an arbitrary compact C¹ many-electron real spatial component on the
actual product Haar measure. The projection is the literal integral
contraction, not an occupation variable. -/
theorem actual_london_manybody_coordinate_gap_from_atomic (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (γ:ℝ)(hγ:0<γ)
    (hGap:∀(f:E→ℝ),ContDiff ℝ 1 f→∀T:ℝ,0<T→(∀x:E,T≤‖x‖→f x=0)→
      γ*((∫x:E,(f x)^2 ∂μ)-(∫x:E,londonHydrogenOrbital μ x*f x ∂μ)^2)≤londonAtomicForm μ b f):
    ∀F:(S→E)→ℝ,ContDiff ℝ 1 F→londonGroupFormAdmissible μ b F→∀T:ℝ,0<T→
      (∀x:S→E,∀i:S,T≤‖x i‖→F x=0)→∀i:S,
      γ*((∫x:S→E,(F x)^2 ∂Measure.pi (fun _:S=>μ))-
        (∫x:S→E,(londonCoordinateGroundProj μ (londonHydrogenOrbital μ) F i x)^2 ∂Measure.pi (fun _:S=>μ)))≤
      ∫x:S→E,londonOneBodySiteDensity b F x i ∂Measure.pi (fun _:S=>μ):=by
  intro F hFM hAd T hT hSupp i
  let g:=londonHydrogenOrbital μ
  let e:=londonSingleCoordinateSplit (X:=E) i
  let ν:=Measure.pi (fun _:LondonExceptOne i=>μ)
  let mPi:=Measure.pi (fun _:S=>μ)
  have hE:MeasurePreserving e mPi (μ.prod ν):=london_single_coordinate_split_preserving μ i
  let G:=F ∘ e.symm
  let P:=londonCoordinateGroundProj μ g F i
  let Q:=londonFiberGroundProj μ g G
  let c:=londonFiberGroundCoeff μ g G
  have hgM:Measurable g:=by unfold g londonHydrogenOrbital londonHydrogenRaw;fun_prop
  have hg:MemLp g 2 μ:=londonAtomicGroundMemLp μ hDim
  have hGN:(∫x:E,(g x)^2 ∂μ)=1:=(actual_london_hydrogen_normalized_density μ hDim).2.1
  have hGM:Measurable G:=hFM.continuous.measurable.comp e.symm.measurable
  have hG:MemLp G 2 (μ.prod ν):=hAd.1.comp_measurePreserving (MeasurePreserving.symm e hE)
  have H:=actual_london_ground_fiber_projection μ ν g hgM hg hGN G hGM hG
  have hCi:Integrable (fun z:LondonExceptOne i→E=>(c z)^2) ν:=H.2.1.integrable_sq
  have hEq:P=Q ∘ e:=by
    funext x
    unfold P londonCoordinateGroundProj Q londonFiberGroundProj londonFiberGroundCoeff G
    rw [Function.comp_apply]
    have h1:(e x).1=x i:=rfl
    rw [h1]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with t
    rw [Function.comp_apply,london_single_coordinate_split_symm_update (X:=E) i x t]
  have hPRead:(∫x:S→E,(P x)^2 ∂mPi)=(∫z:LondonExceptOne i→E,(c z)^2 ∂ν):=by
    rw [hEq]
    exact (hE.integral_comp' (fun p=>(Q p)^2)).trans H.2.2.2.1
  have hMassRead:(∫x:S→E,(F x)^2 ∂mPi)=(∫p:E×(LondonExceptOne i→E),(G p)^2 ∂μ.prod ν):=(MeasurePreserving.symm e hE).integral_comp' (fun x=>(F x)^2) |>.symm
  let A:=fun x:S→E=>londonOneBodySiteDensity b F x i
  let D:=A ∘ e.symm
  have hAi:Integrable A mPi:=by
    have hKi:Integrable (fun x:S→E=>∑j:I,(londonSiteSlope F x i (b j))^2) mPi:=integrable_finset_sum Finset.univ (fun j _=>(hAd.2.1 i j).integrable_sq)
    have hVi:Integrable (fun x:S→E=>(1-2*‖x i‖⁻¹)*(F x)^2) mPi:=by
      apply (hAd.2.2 i).mono' ((show Measurable (fun x:S→E=>1-2*‖x i‖⁻¹) by measurability).aestronglyMeasurable.mul hAd.1.integrable_sq.1)
      filter_upwards [] with x
      change |(1-2*‖x i‖⁻¹)*(F x)^2|≤_
      rw [abs_mul,abs_of_nonneg (sq_nonneg (F x))]
    exact (hKi.add hVi).const_mul _
  have hDi:Integrable D (μ.prod ν):=(MeasurePreserving.symm e hE).integrable_comp_of_integrable hAi
  have hLocal(z:LondonExceptOne i→E):γ*((∫t:E,(G (t,z))^2 ∂μ)-(c z)^2)≤∫t:E,D (t,z) ∂μ:=by
    let x0:=e.symm (0,z)
    have h0:e x0=(0,z):=e.apply_symm_apply (0,z)
    have hUpd(t:E):e.symm (t,z)=Function.update x0 i t:=by
      rw [←show (e x0).2=z from congrArg Prod.snd h0]
      exact london_single_coordinate_split_symm_update (X:=E) i x0 t
    let f:=fun t:E=>G (t,z)
    have hf:ContDiff ℝ 1 f:=by
      have H:f=fun t:E=>F (Function.update x0 i t):=by funext t;unfold f G;rw [Function.comp_apply,hUpd]
      rw [H]
      exact hFM.comp (london_site_update_contDiff x0 i)
    have hfs:∀t:E,T≤‖t‖→f t=0:=by
      intro t ht
      unfold f G
      rw [Function.comp_apply,hUpd]
      exact hSupp _ i (by simpa [Function.update_self] using ht)
    have hL:=hGap f hf T hT hfs
    have hSl(t v:E):londonAtomicSlope f t v=londonSiteSlope F (e.symm (t,z)) i v:=by
      unfold londonAtomicSlope londonSiteSlope londonSiteLine f G
      have H:(e.symm (t,z)) i=t:=by
        have H:=e.apply_symm_apply (t,z)
        exact congrArg Prod.fst H
      have hR:(e (e.symm (t,z))).2=z:=congrArg Prod.snd (e.apply_symm_apply (t,z))
      congr 1
      funext a
      rw [Function.comp_apply,H]
      have HH:=london_single_coordinate_split_symm_update (X:=E) i (e.symm (t,z)) (t+a•v)
      change e.symm (t+a•v,(e (e.symm (t,z))).2)=_ at HH
      rw [hR] at HH
      rw [HH]
    have hRead:(fun t:E=>londonAtomicFormDensity b f t)=fun t:E=>D (t,z):=by
      funext t
      unfold londonAtomicFormDensity D A londonOneBodySiteDensity
      change _=(1/2:ℝ)*((∑j:I,(londonSiteSlope F (e.symm (t,z)) i (b j))^2)+(1-2*‖(e.symm (t,z)) i‖⁻¹)*(F (e.symm (t,z)))^2)
      have H:(e.symm (t,z)) i=t:=congrArg Prod.fst (e.apply_symm_apply (t,z))
      rw [H]
      simp_rw [hSl]
      rfl
    unfold londonAtomicForm at hL
    rw [show (fun t:E=>londonAtomicFormDensity b f t)=fun t:E=>D (t,z) from hRead] at hL
    exact hL
  have hI:=integral_mono ((hG.integrable_sq.integral_prod_right.sub hCi).const_mul γ) hDi.integral_prod_right hLocal
  change (∫z:LondonExceptOne i→E,γ*((∫t:E,(G (t,z))^2 ∂μ)-(c z)^2) ∂ν)≤_ at hI
  rw [integral_const_mul,integral_sub hG.integrable_sq.integral_prod_right hCi,←integral_prod_symm _ hG.integrable_sq,←integral_prod_symm _ hDi] at hI
  have hDRead:(∫p:E×(LondonExceptOne i→E),D p ∂μ.prod ν)=(∫x:S→E,A x ∂mPi):=(MeasurePreserving.symm e hE).integral_comp' A
  rw [←hMassRead,←hPRead,hDRead] at hI
  exact hI

/-- Arbitrary occupancy, actual fermionic two-spin exclusion:
the physical shifted one-body form is at least γ(n−2) times
mass for n≥3. This is the nonsharp version sufficient for
ionic localization. -/
theorem actual_london_manybody_pauli_atomic_gap_from_atomic (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (γ:ℝ)(hγ:0<γ)
    (hAtomic:∀(f:E→ℝ),ContDiff ℝ 1 f→∀T:ℝ,0<T→(∀x:E,T≤‖x‖→f x=0)→
      γ*((∫x:E,(f x)^2 ∂μ)-(∫x:E,londonHydrogenOrbital μ x*f x ∂μ)^2)≤londonAtomicForm μ b f):
    ∀F:(S→E)→ℝ,ContDiff ℝ 1 F→londonGroupFormAdmissible μ b F→∀T:ℝ,0<T→
      (∀x:S→E,∀i:S,T≤‖x i‖→F x=0)→∀σ:S→Fin 2,
      (∀i j:S,i≠j→σ i=σ j→∀x:S→E,F (fun k:S=>x (Equiv.swap i j k))= -F x)→
      γ*((Fintype.card S:ℝ)-2)*(∫x:S→E,(F x)^2 ∂Measure.pi (fun _:S=>μ))≤londonOneBodyForm μ b F:=by
  have hGap:=actual_london_manybody_coordinate_gap_from_atomic (S:=S) μ hDim b γ hγ hAtomic
  intro F hFM hAd T hT hSupp σ hAnti
  let g:=londonHydrogenOrbital μ
  let mPi:=Measure.pi (fun _:S=>μ)
  let m:=∫x:S→E,(F x)^2 ∂mPi
  let p:=fun i:S=>∫x:S→E,(londonCoordinateGroundProj μ g F i x)^2 ∂mPi
  let A:=fun i:S=>fun x:S→E=>londonOneBodySiteDensity b F x i
  have hgM:Measurable g:=by unfold g londonHydrogenOrbital londonHydrogenRaw;fun_prop
  have hg:MemLp g 2 μ:=londonAtomicGroundMemLp μ hDim
  have hGN:(∫x:E,(g x)^2 ∂μ)=1:=(actual_london_hydrogen_normalized_density μ hDim).2.1
  have hP:=actual_london_two_spin_pauli_occupation μ g hgM hg hGN F hFM.continuous.measurable hAd.1 σ hAnti
  change (∑i:S,p i)≤2*m at hP
  have hSite(i:S):γ*(m-p i)≤∫x:S→E,A i x ∂mPi:=hGap F hFM hAd T hT hSupp i
  have hAi(i:S):Integrable (A i) mPi:=by
    have hKi:Integrable (fun x:S→E=>∑j:I,(londonSiteSlope F x i (b j))^2) mPi:=integrable_finset_sum Finset.univ (fun j _=>(hAd.2.1 i j).integrable_sq)
    have hVi:Integrable (fun x:S→E=>(1-2*‖x i‖⁻¹)*(F x)^2) mPi:=by
      apply (hAd.2.2 i).mono' ((show Measurable (fun x:S→E=>1-2*‖x i‖⁻¹) by measurability).aestronglyMeasurable.mul hAd.1.integrable_sq.1)
      filter_upwards [] with x
      change |(1-2*‖x i‖⁻¹)*(F x)^2|≤_
      rw [abs_mul,abs_of_nonneg (sq_nonneg (F x))]
    exact (hKi.add hVi).const_mul _
  have hSum:=Finset.sum_le_sum (s:=(Finset.univ:Finset S)) (fun i _=>hSite i)
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hSum
  have hRead:londonOneBodyForm μ b F=∑i:S,∫x:S→E,A i x ∂mPi:=by
    unfold londonOneBodyForm
    simp_rw [london_form_density_site_sum]
    exact integral_finset_sum Finset.univ (fun i _=>hAi i)
  rw [hRead]
  have H:=mul_le_mul_of_nonneg_left hP hγ.le
  change γ*((Fintype.card S:ℝ)-2)*m≤_
  nlinarith only [hSum,H]

/-- One common strictly positive hydrogen gap serves every finite
particle count. The quantifier order is essential for uniform ionic bounds. -/
theorem actual_london_manybody_pauli_atomic_gap_uniform (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E):
    ∃γ:ℝ,0<γ ∧ ∀n:ℕ,∀F:(Fin n→E)→ℝ,ContDiff ℝ 1 F→londonGroupFormAdmissible μ b F→∀T:ℝ,0<T→
      (∀x:Fin n→E,∀i:Fin n,T≤‖x i‖→F x=0)→∀σ:Fin n→Fin 2,
      (∀i j:Fin n,i≠j→σ i=σ j→∀x:Fin n→E,F (fun k:Fin n=>x (Equiv.swap i j k))= -F x)→
      γ*((n:ℝ)-2)*(∫x:Fin n→E,(F x)^2 ∂Measure.pi (fun _:Fin n=>μ))≤londonOneBodyForm μ b F:=by
  obtain ⟨γ,hγ,hA⟩:=actual_london_normalized_core_full_gap μ hDim b
  refine ⟨γ,hγ,?_⟩
  intro n F hFM hAd T hT hSupp σ hAnti
  have H:=actual_london_manybody_pauli_atomic_gap_from_atomic (S:=Fin n) μ hDim b γ hγ hA F hFM hAd T hT hSupp σ hAnti
  simpa using H

#print axioms actual_london_manybody_coordinate_gap_from_atomic
#print axioms actual_london_manybody_pauli_atomic_gap_from_atomic
#print axioms actual_london_manybody_pauli_atomic_gap_uniform
end
end LondonLower
