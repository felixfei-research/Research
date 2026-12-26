import LondonActualMovingDefectMeasurable
import LondonActualNeutralSpectatorProjectionFubini
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 40000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {J S T:Type*}[Fintype J][DecidableEq J][Fintype S][DecidableEq S][Fintype T][DecidableEq T]
variable {K:Type*}[Fintype K]

/-- The full smooth defect field may depend on all spectator particle
coordinates. Conditioning the literal physical wave, applying the
actual fixed-source theorem, and integrating gives the same common
field-energy budget and coordinate excitation cost. Absolute
integrability, measurability, and the spectator-dependent projection
readout are proved, not supplied. Remote separation is needed only
on fibers that can have nonzero wave mass. -/
theorem actual_london_moving_defect_fubini (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis K ℝ E)
    (p:LondonRadialNormalizedBlob μ)(external:Finset J)
    (z:J→(T→E)→E)(hz:∀j,Measurable (z j))(r w:J→ℝ)(hr:∀j,0<r j)
    (y:S→E)(s ell:S→ℝ)(hs:∀i,0<s i)
    (hsep:∀i j,i≠j→s i≤dist (y i) (y j))
    {L M β AExt:ℝ}(hL:0<L)(hM:0<M)(hβ:0<β)(hAExt:0≤AExt)
    (hEll:∀i,L≤ell i)(hsmall:∀i,M*ell i+ell i+M*L≤s i/100)
    (hExtBound:∀j∈external,|w j| *(r j)⁻¹*(1+(8/3:ℝ)*p.B*μ.real (closedBall (0:E) 1))≤AExt)
    (u:S→LondonAtomicH1Graph μ)(hu:∀i,u i∈londonAtomicDirichlet μ (ell i))(hMu:∀i,‖(u i).1‖=1)
    (hRot:∀i(A:E≃ₗᵢ[ℝ] E),londonAtomicRotateGraph μ A (u i)=u i)
    (F:((S⊕T)→E)→ℝ)(hFM:Measurable F)(hF:MemLp F 2 (londonManyMeasure μ (S⊕T)))
    (hFS:∀q i,ell i≤‖q (Sum.inl i)‖→F q=0)
    (hGeom:∀v:T→E,(∀x:S→E,londonNeutralSpectatorSlice F v x=0)∨
      (∀i j,j∉external∨z j v∉ball (y i) (M*ell i+ell i+M*L)→
        r j +M*ell i+ell i≤dist (y i) (z j v)))
    (hVolume:μ.real (ball (0:E) 1)=4*Real.pi/3):
    let ν:=londonManyMeasure μ (S⊕T)
    let sp:=londonNeutralSpectatorSplit (E:=E) S T
    let mass:=∫q:(S⊕T)→E,(F q)^2 ∂ν
    let P:=fun i=>londonCoordinateGroundProj μ ((u i).1:E→ℝ) F (Sum.inl i)
    let ρ:=fun v:T→E=>londonSignedDensity p.ζ w (fun j=>z j v) r Finset.univ
    let Φ:=fun v:T→E=>londonChargePotential μ (ρ v)
    let D:=fun v:T→E=>londonCoulombEnergy μ (ρ v)
    let W:=fun i v=>londonPhysicalDefectPotential μ p.ζ (Φ v) (M*ell i) (y i)
    let DE:=∫q:(S⊕T)→E,D (sp q).2*(F q)^2 ∂ν
    (Integrable (fun q:(S⊕T)→E=>D (sp q).2*(F q)^2) ν) ∧
    (∀i:S,Integrable (fun q:(S⊕T)→E=>W i (sp q).2 (q (Sum.inl i))*(F q)^2) ν) ∧
    -β*(∑i:S,(mass-(∫q:(S⊕T)→E,(P i q)^2 ∂ν)))-
      (2*AExt*(external.card:ℝ))*mass-
      (9/(4*β)*(8*Real.pi*(∫x,(p.ζ x)^2 ∂μ)/(M^3*L)))*DE≤
      ∑i:S,∫q:(S⊕T)→E,W i (sp q).2 (q (Sum.inl i))*(F q)^2 ∂ν:=by
  intro ν sp mass P ρ Φ D W DE
  let νN:=londonManyMeasure μ S
  let νT:=londonManyMeasure μ T
  let m:=fun v:T→E=>∫x:S→E,(londonNeutralSpectatorSlice F v x)^2 ∂νN
  let proj:=fun i v=>∫x:S→E,(londonCoordinateGroundProj μ ((u i).1:E→ℝ) (londonNeutralSpectatorSlice F v) i x)^2 ∂νN
  let V:=fun i q=>W i (sp q).2 (q (Sum.inl i))*(F q)^2
  let U:=fun q=>D (sp q).2*(F q)^2
  let a:=fun j=>|w j| *(r j)⁻¹*(1+(8/3:ℝ)*p.B*μ.real (closedBall (0:E) 1))
  let boundD:ℝ:=(1/2:ℝ)*(∑j:J,|w j|)*(∑j:J,a j)
  let boundW:ℝ:=2*(∑j:J,a j)
  have hAi(j:J):0≤a j:=by unfold a;have :=hr j;have :=p.Bnonnegative;positivity
  have hBD0:0≤boundD:=mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg (fun j _=>abs_nonneg _))) (Finset.sum_nonneg (fun j _=>hAi j))
  have hBW0:0≤boundW:=mul_nonneg (by norm_num) (Finset.sum_nonneg (fun j _=>hAi j))
  have hBD(v:T→E):|D v|≤boundD:=
    (actual_london_moving_defect_uniform_bounds μ hDim p (fun j=>z j v) r w hr 1 one_pos (0:E)).1
  have hBW(i:S)(v:T→E)(x:E):|W i v x|≤boundW:=
    (actual_london_moving_defect_uniform_bounds μ hDim p (fun j=>z j v) r w hr (M*ell i)
      (mul_pos hM (hL.trans_le (hEll i))) (y i)).2 x
  have hD:Measurable D:=(actual_london_moving_defect_measurable μ p.ζ p.continuousζ.measurable z hz r w 1 (0:E)).2.2.1
  have hW(i:S):Measurable (fun x:(T→E)×E=>W i x.1 x.2):=
    (actual_london_moving_defect_measurable μ p.ζ p.continuousζ.measurable z hz r w (M*ell i) (y i)).2.2.2
  have hUI:Integrable U ν:=by
    apply (hF.integrable_sq.const_mul boundD).mono' ((hD.comp (measurable_snd.comp sp.measurable)).aestronglyMeasurable.mul hF.integrable_sq.1)
    filter_upwards [] with q
    change |D (sp q).2*(F q)^2|≤boundD*(F q)^2
    rw [abs_mul,abs_of_nonneg (sq_nonneg (F q))]
    exact mul_le_mul_of_nonneg_right (hBD _) (sq_nonneg _)
  have hVI(i:S):Integrable (V i) ν:=by
    apply (hF.integrable_sq.const_mul boundW).mono' (((hW i).comp ((measurable_snd.comp sp.measurable).prodMk (measurable_pi_apply (Sum.inl i)))).aestronglyMeasurable.mul hF.integrable_sq.1)
    filter_upwards [] with q
    change |W i (sp q).2 (q (Sum.inl i))*(F q)^2|≤boundW*(F q)^2
    rw [abs_mul,abs_of_nonneg (sq_nonneg (F q))]
    exact mul_le_mul_of_nonneg_right (hBW i _ _) (sq_nonneg _)
  refine ⟨hUI,hVI,?_⟩
  have hMF:=london_neutral_spectator_fubini μ (fun q=>(F q)^2) hF.integrable_sq
  have hMI:Integrable m νT:=hMF.2.1
  have hMRead:(∫v:T→E,m v ∂νT)=mass:=hMF.2.2
  have hNorm(i:S):(∫x:E,((u i).1 x)^2 ∂μ)=1:=by
    simp_rw [pow_two]
    rw [london_l2_mass_pairing μ,real_inner_self_eq_norm_sq,hMu i,one_pow]
  have hPF(i:S):=actual_london_neutral_spectator_projection_fubini μ ((u i).1:E→ℝ)
    (Lp.stronglyMeasurable (u i).1).measurable (Lp.memLp (u i).1) (hNorm i) F hFM hF i
  have hPI(i:S):Integrable (proj i) νT:=(hPF i).1
  have hPrRead(i:S):(∫v:T→E,proj i v ∂νT)=∫q:(S⊕T)→E,(P i q)^2 ∂ν:=(hPF i).2
  have hUF:=london_neutral_spectator_fubini μ U hUI
  have hVF(i:S):=london_neutral_spectator_fubini μ (V i) (hVI i)
  have hURead(v:T→E):(∫x:S→E,U (sp.symm (x,v)) ∂νN)=D v*m v:=by
    unfold U m londonNeutralSpectatorSlice
    simp_rw [sp.apply_symm_apply]
    rw [integral_const_mul]
  have hVRead(i:S)(v:T→E):(∫x:S→E,V i (sp.symm (x,v)) ∂νN)=
      ∫x:S→E,W i v (x i)*(londonNeutralSpectatorSlice F v x)^2 ∂νN:=by
    apply integral_congr_ae
    filter_upwards [] with x
    unfold V londonNeutralSpectatorSlice
    rw [sp.apply_symm_apply]
    rfl
  let vI:=fun i v=>∫x:S→E,W i v (x i)*(londonNeutralSpectatorSlice F v x)^2 ∂νN
  have hDI:Integrable (fun v:T→E=>D v*m v) νT:=by
    have H:Integrable (fun v:T→E=>∫x:S→E,U (sp.symm (x,v)) ∂νN) νT:=hUF.2.1
    simp_rw [hURead] at H
    exact H
  have hDRead:(∫v:T→E,D v*m v ∂νT)=DE:=by
    have H:(∫v:T→E,∫x:S→E,U (sp.symm (x,v)) ∂νN ∂νT)=DE:=hUF.2.2
    simp_rw [hURead] at H
    exact H
  have hvI(i:S):Integrable (vI i) νT:=by
    have H:Integrable (fun v:T→E=>∫x:S→E,V i (sp.symm (x,v)) ∂νN) νT:=(hVF i).2.1
    simp_rw [hVRead] at H
    exact H
  have hvRead(i:S):(∫v:T→E,vI i v ∂νT)=∫q:(S⊕T)→E,V i q ∂ν:=by
    have H:(∫v:T→E,∫x:S→E,V i (sp.symm (x,v)) ∂νN ∂νT)=(∫q:(S⊕T)→E,V i q ∂ν):=(hVF i).2.2
    simp_rw [hVRead] at H
    exact H
  let α:ℝ:=2*AExt*(external.card:ℝ)
  let κ:ℝ:=9/(4*β)*(8*Real.pi*(∫x,(p.ζ x)^2 ∂μ)/(M^3*L))
  have hLocal:∀ᵐv:T→E ∂νT,-β*(∑i:S,(m v-proj i v))-α*m v-κ*(D v*m v)≤∑i:S,vI i v:=by
    filter_upwards [hMF.1] with v hv
    let f:=londonNeutralSpectatorSlice F v
    have hfM:Measurable f:=hFM.comp (sp.symm.measurable.comp (measurable_id.prodMk measurable_const))
    have hf:MemLp f 2 νN:=(memLp_two_iff_integrable_sq hfM.aestronglyMeasurable).2 hv
    have hSup(x:S→E)(i:S)(hi:ell i≤‖x i‖):f x=0:=hFS _ i hi
    rcases hGeom v with hZero|hGeo
    · have h0f(x:S→E):f x=0:=hZero x
      have hP0(i:S)(x:S→E):londonCoordinateGroundProj μ ((u i).1:E→ℝ) f i x=0:=by
        unfold londonCoordinateGroundProj
        simp_rw [h0f,mul_zero,integral_zero]
        simp
      have hM0:m v=0:=by simp [m,hZero]
      have hPr0(i:S):proj i v=0:=by
        change (∫x:S→E,(londonCoordinateGroundProj μ ((u i).1:E→ℝ) f i x)^2 ∂νN)=0
        simp [hP0 i]
      have hv0(i:S):vI i v=0:=by simp [vI,hZero]
      simp [hM0,hPr0,hv0]
    · have H:=actual_london_assembled_fixed_defect_field μ hDim b p external (fun j=>z j v) r w hr y s ell hs hsep
        hL hM hβ hAExt hEll hsmall hExtBound hGeo u hu hMu hRot (id:S→S) f hfM hf
        (fun q i h=>hSup q i h) hVolume
      have H2:=H.2.2
      change -β*(∑i:S,(m v-proj i v))-(α+κ*D v)*m v≤∑i:S,vI i v at H2
      linarith only [H2]
  have hEI:Integrable (fun v:T→E=>∑i:S,(m v-proj i v)) νT:=
    integrable_finset_sum _ (fun i _=>hMI.sub (hPI i))
  have hLeftI:Integrable (fun v:T→E=> -β*(∑i:S,(m v-proj i v))-α*m v-κ*(D v*m v)) νT:=
    ((hEI.const_mul (-β)).sub (hMI.const_mul α)).sub (hDI.const_mul κ)
  have hRightI:Integrable (fun v:T→E=>∑i:S,vI i v) νT:=integrable_finset_sum _ (fun i _=>hvI i)
  have H:=integral_mono_ae hLeftI hRightI hLocal
  have h1:=integral_sub ((hEI.const_mul (-β)).sub (hMI.const_mul α)) (hDI.const_mul κ)
  have h2:=integral_sub (hEI.const_mul (-β)) (hMI.const_mul α)
  simp only [Pi.sub_apply,Pi.mul_apply,Pi.neg_apply] at h1 h2
  rw [h1,h2,integral_const_mul,integral_const_mul,integral_const_mul,hDRead,hMRead,integral_finset_sum _ (fun i _=>hvI i)] at H
  have hEE:(∫v:T→E,∑i:S,(m v-proj i v) ∂νT)=∑i:S,(mass-∫q:(S⊕T)→E,(P i q)^2 ∂ν):=by
    have HSum:=integral_finset_sum (μ:=νT) Finset.univ (fun i _=>show Integrable (fun v:T→E=>m v-proj i v) νT from hMI.sub (hPI i))
    rw [HSum]
    apply Finset.sum_congr rfl;intro i _
    have HS:=integral_sub hMI (hPI i)
    change (∫v:T→E,m v-proj i v ∂νT)=(∫v:T→E,m v ∂νT)-(∫v:T→E,proj i v ∂νT) at HS
    rw [HS,hMRead,hPrRead i]
  rw [hEE] at H
  simp_rw [hvRead] at H
  exact H
#print axioms actual_london_moving_defect_fubini
end
end LondonLower
