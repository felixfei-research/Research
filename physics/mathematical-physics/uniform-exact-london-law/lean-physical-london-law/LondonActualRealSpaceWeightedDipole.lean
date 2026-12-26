import LondonActualRealSpaceFieldNorm
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 28000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*}[Fintype S][DecidableEq S]

/-- Complete actual real-space weighted negative Coulomb Hessian bound.
The previously explicit Fourier/Plancherel/harmonic interface is now replaced
by actual electrostatic Green energy and exact separated radial derivative
charges, with physical volume normalization only. The constant is identical. -/
theorem actual_london_real_space_weighted_dipole (hDim:Module.finrank ℝ E=3)
    (hVolume:μ.real (ball (0:E) 1)=4*Real.pi/3)(b:OrthonormalBasis (Fin 3) ℝ E)
    (ζ:E→ℝ)(hζ:ContDiff ℝ 2 ζ)(hMass:(∫x,ζ x ∂μ)=1)(hPos:∀z,0≤ζ z)
    (hSupp:∀z:E,1/2≤‖z‖→ζ z=0)(hRad:∀z w:E,‖z‖=‖w‖→ζ z=ζ w)
    (y:S→E)(s:S→ℝ)(hs:∀i,0<s i)(hSep:∀i j,i≠j→s i≤dist (y i) (y j))
    (p q:S×Fin 3→ℝ):
    |tensorPair (londonHessianTensor (fun x k=>⟪b k,x⟫_ℝ) y) p q|≤
      (256*Real.pi*(∫x,(ζ x)^2 ∂μ))*Real.sqrt (weightedSq (fun u:S×Fin 3=>(s u.1^3)⁻¹) p)*
      Real.sqrt (weightedSq (fun u:S×Fin 3=>(s u.1^3)⁻¹) q):=by
  classical
  let C:=(2*Real.pi)*(64*(∫x,(ζ x)^2 ∂μ))
  let w:=fun u:S×Fin 3=>(s u.1^3)⁻¹
  let T:=londonHessianTensor (fun x k=>⟪b k,x⟫_ℝ) y
  let f:=fun i=>londonBlob ζ (y i) (s i/4)
  let G:=fun i=>londonAtomicGradient (f i)
  let d:=fun p:S×Fin 3→ℝ=>londonDipoleDirection b p
  let ρ:=fun (p:S×Fin 3→ℝ) (i:S) (x:E)=>inner ℝ (d p i) (G i x)
  let D:=fun p=>londonPolarizationEnergy μ (londonPolarizationCharge G (d p))
  let self:=fun p=>∑i,londonPolarizationEnergy μ (ρ p i)
  let R:=1+∑i, (‖y i‖+s i/4)
  have hR:0<R:=by
    unfold R;have H:0≤∑i, (‖y i‖+s i/4):=Finset.sum_nonneg (fun i _=>add_nonneg (norm_nonneg _) (div_nonneg (hs i).le (by norm_num)));linarith
  have hRi(i:S):‖y i‖+s i/4<R:=by
    have H:=Finset.single_le_sum (f:=fun j:S=>‖y j‖+s j/4) (fun j (_:j∈Finset.univ)=>add_nonneg (norm_nonneg _) (div_nonneg (hs j).le (by norm_num))) (Finset.mem_univ i)
    unfold R;linarith
  have hζS(z:E)(hz:1≤‖z‖):ζ z=0:=hSupp z (by linarith)
  have hInt:Integrable (fun x=>(ζ x)^2) μ:=actual_london_compact_scalar_integrable μ _ (hζ.continuous.pow 2) (R:=1) (fun x hx=>by simp [hζS x hx])
  have hf2(i:S):ContDiff ℝ 2 (f i):=london_blob_contDiff_two ζ hζ _ _
  have hf1(i:S):ContDiff ℝ 1 (f i):=(hf2 i).of_le (by norm_num)
  have hfS(i:S)(x:E)(hx:s i/4≤dist x (y i)):f i x=0:=
    actual_london_blob_support ζ (y i) (div_pos (hs i) (by norm_num)) hζS x (fun h=>(not_lt_of_ge hx) (mem_ball.mp h))
  have hfG(i:S)(x:E)(hx:R≤‖x‖):f i x=0:=london_centered_support_global (f i) (y i) (hfS i) x ((hRi i).le.trans hx)
  have hρC(p:S×Fin 3→ℝ)(i:S):ContDiff ℝ 1 (ρ p i):=london_directional_charge_regular (f i) (hf2 i) (d p i)
  have hρS(p:S×Fin 3→ℝ)(i:S)(x:E)(hx:R≤‖x‖):ρ p i x=0:=by
    have hd:s i/4<dist x (y i):=by
      rw [dist_eq_norm];have H:=norm_add_le (x-y i) (y i);rw [sub_add_cancel] at H;linarith only [H,hRi i,hx]
    unfold ρ G;rw [london_centered_support_grad (f i) (hf1 i) (y i) (hfS i) x hd,inner_zero_right]
  have hG(i:S):Continuous (G i):=(london_atomic_gradient_actual (f i) (hf1 i)).1
  have hGD(i:S)(x:E):HasFDerivAt (f i) (innerSL ℝ (G i x)) x:=(london_atomic_gradient_actual (f i) (hf1 i)).2 x
  have hC:0≤C:=by unfold C;have H:=integral_nonneg (fun x=>sq_nonneg (ζ x)) (μ:=μ);positivity
  have hW:∀u,0<w u:=fun u=>inv_pos.mpr (pow_pos (hs u.1) _)
  have hFull(p:S×Fin 3→ℝ):0≤D p ∧ D p≤C*weightedSq w p:=by
    have hAll:ContDiff ℝ 1 (londonPolarizationCharge G (d p)):=ContDiff.sum (fun i _=>hρC p i)
    have H:=actual_london_polarization_green_bound μ hDim f G (d p) (fun i=>(hf1 i).continuous) hG hGD hR hfG hAll
    rw [hVolume,show 3*(4*Real.pi/3)/2=2*Real.pi by ring] at H
    have hN:=actual_london_real_space_field_norm μ hDim b ζ y s p hs hSep hζS hInt
    change (∫x,‖londonPolarization f (d p) x‖^2 ∂μ)=64*(∫x,(ζ x)^2 ∂μ)*weightedSq w p at hN
    rw [hN] at H
    exact ⟨H.1,H.2.trans_eq (by unfold C;ring)⟩
  have hOne(p:S×Fin 3→ℝ)(i:S):0≤londonPolarizationEnergy μ (ρ p i) ∧
      londonPolarizationEnergy μ (ρ p i)≤C*∑k,(s i^3)⁻¹*(p (i,k))^2:=by
    have hEq:londonPolarizationCharge (fun _:Unit=>G i) (fun _=>d p i)=ρ p i:=by funext x;simp [londonPolarizationCharge,ρ]
    have hAll:ContDiff ℝ 1 (londonPolarizationCharge (fun _:Unit=>G i) (fun _=>d p i)):=by rw [hEq];exact hρC p i
    have H:=actual_london_polarization_green_bound μ hDim (fun _:Unit=>f i) (fun _:Unit=>G i) (fun _:Unit=>d p i)
      (fun _=>(hf1 i).continuous) (fun _=>hG i) (fun _=>hGD i) hR (fun _=>hfG i) hAll
    have H':0≤londonPolarizationEnergy μ (ρ p i) ∧ londonPolarizationEnergy μ (ρ p i)≤
        (3*μ.real (ball (0:E) 1)/2)*(∫x,‖f i x • d p i‖^2 ∂μ):=by
      rw [hEq] at H
      simpa [londonPolarization] using H
    refine ⟨H'.1,H'.2.trans_eq ?_⟩
    rw [hVolume,show 3*(4*Real.pi/3)/2=2*Real.pi by ring]
    simp_rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,integral_mul_const]
    unfold f d
    rw [actual_london_blob_square μ hDim ζ _ (div_pos (hs _) (by norm_num)),london_dipole_direction_norm,←Finset.mul_sum]
    unfold C
    field_simp [(hs i).ne']
    <;>ring
  have hSelf(p:S×Fin 3→ℝ):0≤self p ∧ self p≤C*weightedSq w p:=by
    refine ⟨Finset.sum_nonneg (fun i _=>(hOne p i).1),?_⟩
    have H:=Finset.sum_le_sum (fun i (_:i∈Finset.univ)=>(hOne p i).2)
    rw [←Finset.mul_sum] at H
    unfold weightedSq
    rw [Fintype.sum_prod_type]
    exact H
  have hPair(p:S×Fin 3→ℝ)(i j:S)(hij:i≠j):
      (∫x,ρ p i x*londonChargePotential μ (ρ p j) x ∂μ)=londonHessianSitePair (fun x k=>⟪b k,x⟫_ℝ) y p i j:=by
    have hSep':s i/4+s j/4<dist (y i) (y j):=by
      have H:=hSep i j hij
      have H2:=hSep j i hij.symm
      rw [dist_comm] at H2
      linarith only [H,H2,hs i]
    have hExt(i:S)(x:E)(hx:s i/4<dist x (y i)):londonChargePotential μ (f i) x=londonCoulombKernel x (y i):=
      actual_london_radial_c2_blob_exterior μ hDim ζ hζ hMass hPos hSupp hRad (y i) (div_pos (hs i) (by norm_num)) x hx.le
    have H:=actual_london_separated_directional_charge_pair μ hDim (f i) (f j) (hf2 i) (hf2 j) (d p i) (d p j) (y i) (y j)
      (div_pos (hs i) (by norm_num)) (div_pos (hs j) (by norm_num)) hSep' (hfS i) (hfS j) (hExt i) (hExt j)
    exact H.trans (actual_london_real_dipole_site_pair b y p i j hij ((hs i).trans_le (hSep i j hij)))
  have hE(p:S×Fin 3→ℝ):D p=self p+(1/2:ℝ)*tensorPair T p p:=by
    have H:=actual_london_polarization_energy_split μ hDim (ρ p) (hρC p) hR (hρS p)
    change D p=(1/2:ℝ)*∑i,∑j,(∫x,ρ p i x*londonChargePotential μ (ρ p j) x ∂μ) at H
    have hT(i j:S):(1/2:ℝ)*(∫x,ρ p i x*londonChargePotential μ (ρ p j) x ∂μ)=
        (if i=j then londonPolarizationEnergy μ (ρ p i) else 0)+(1/2:ℝ)*londonHessianSitePair (fun x k=>⟪b k,x⟫_ℝ) y p i j:=by
      by_cases hij:i=j
      · subst j;simp [londonPolarizationEnergy,londonHessianSitePair,londonHessianTensor]
      · simp [hij,hPair p i j hij]
    rw [H,Finset.mul_sum]
    simp_rw [Finset.mul_sum,hT,Finset.sum_add_distrib]
    have HS(i:S):(∑j,if i=j then londonPolarizationEnergy μ (ρ p i) else 0)=londonPolarizationEnergy μ (ρ p i):=by simp
    simp_rw [HS]
    simp_rw [←Finset.mul_sum]
    rw [actual_london_site_pair_sum]
  have hQ:=actual_dipole_offdiagonal_quad w T D self hFull hSelf hE
  have H:=actual_weighted_tensor_bilinear w T hW (mul_nonneg (by norm_num:0≤(2:ℝ)) hC) (actual_london_hessian_symm _ _) hQ p q
  apply H.trans_eq
  unfold C
  ring
#print axioms actual_london_real_space_weighted_dipole
end
end LondonLower
