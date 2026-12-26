import NativeFockR132

/-! Global all-particle fixed-radius relative field estimate, and an
actual quantitative choice making the field infinitesimally bounded
relative to the kinetic plus phonon-number form at fixed N. -/
noncomputable section
set_option maxHeartbeats 600000
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

theorem integrated_core_kinetic_coordinates (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n)):
    integratedCoreKinetic K ψ=∑ i:ι,∑ l:Fin 3,
      ∫ X,finiteFockEnergy K (coreElectronicPartial ψ X i l) ∂particleVolume ι := by
  unfold integratedCoreKinetic physicalLocalKinetic
  rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun l _=>any_core_coordinate_kinetic_integrable K ψ hs hc i l))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun l _=>any_core_coordinate_kinetic_integrable K ψ hs hc i l)]

theorem fixed_all_particle_integrated_field_bound (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))
    (hB:∀ n≤K,∀ X,Bosonic (fun z=>ψ n (X,z)))(r:ℝ)(hr:0<r)
    (α ε η:ℝ)(hα:0≤α)(hε:0<ε)(hη:0<η):
    √α*|integratedPhysicalField K ψ|≤
      ε*integratedCoreKinetic K ψ+
      ((α/ε)*(4*r*shortHUnitTrace fixedRadialH*(Fintype.card ι:ℝ))+η*(Fintype.card ι:ℝ))*integratedCoreNumber K ψ+
      ((α/ε)*(2*r*shortHUnitTrace fixedRadialH*(Fintype.card ι:ℝ))+
        (α/η)*r⁻¹*smearEnergy fixedRadialLong*(Fintype.card ι:ℝ))*integratedCoreMass K ψ := by
  let T:=integratedCoreKinetic K ψ
  let G:=integratedCoreNumber K ψ
  let P:=integratedCoreMass K ψ
  let N:ℝ:=Fintype.card ι
  let H:=shortHUnitTrace fixedRadialH
  let F:=smearEnergy fixedRadialLong
  let A(i:ι)(l:Fin 3):ℝ:=∫ X,fixedFockShortPair K ψ r i l X ∂particleVolume ι
  let B(i:ι):ℝ:=∫ X,fixedFockLongExpectation K ψ r i X ∂particleVolume ι
  let Ti(i:ι)(l:Fin 3):ℝ:=∫ X,finiteFockEnergy K (coreElectronicPartial ψ X i l) ∂particleVolume ι
  let Li(l:Fin 3):ℝ:=smearEnergy (fixedRadialH l)
  have hT:T=∑ i:ι,∑ l:Fin 3,Ti i l:=integrated_core_kinetic_coordinates K ψ hs hc
  have hL:H=∑ l:Fin 3,Li l:=rfl
  have hShort(i:ι)(l:Fin 3):√α*|A i l|≤ε*Ti i l+(α/ε)*(4*r*Li l*G+2*r*Li l*P):=
    fixed_short_integrated_young K ψ hs hc hB r hr i l α ε hα hε
  have hLong(i:ι):√α*|B i|≤η*G+(α/η)*r⁻¹*F*P:=
    fixed_long_integrated_young K ψ hs hc hB r hr i α η hα hη
  have hAbsA:|∑ i:ι,∑ l:Fin 3,A i l|≤∑ i:ι,∑ l:Fin 3,|A i l|:=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _=>Finset.abs_sum_le_sum_abs _ _))
  have hAbsB:|∑ i:ι,B i|≤∑ i:ι,|B i|:=Finset.abs_sum_le_sum_abs _ _
  have hSA:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>Finset.sum_le_sum (s:=Finset.univ) (fun l _=>hShort i l))
  have hSB:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hLong i)
  rw [fixed_fock_integrated_field_split K ψ hs hc hB r hr]
  change √α*|(∑ i:ι,∑ l:Fin 3,A i l)+(∑ i:ι,B i)|≤_
  calc
    _≤√α*((∑ i:ι,∑ l:Fin 3,|A i l|)+(∑ i:ι,|B i|)):=
      mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hAbsA hAbsB)) (Real.sqrt_nonneg _)
    _=(∑ i:ι,∑ l:Fin 3,√α*|A i l|)+(∑ i:ι,√α*|B i|):=by simp_rw [mul_add,Finset.mul_sum]
    _≤(∑ i:ι,∑ l:Fin 3,(ε*Ti i l+(α/ε)*(4*r*Li l*G+2*r*Li l*P)))+
       (∑ _:ι,(η*G+(α/η)*r⁻¹*F*P)):=add_le_add hSA hSB
    _=ε*T+((α/ε)*(4*r*H*N)+η*N)*G+((α/ε)*(2*r*H*N)+(α/η)*r⁻¹*F*N)*P:=by
      simp only [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum]
      simp [←hT,←hL,N]
      ring

theorem integrated_core_number_nonneg (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E):
    0≤ integratedCoreNumber K ψ:=integral_nonneg (fun _=>unshifted_number_nonneg _ _)

theorem integrated_core_kinetic_nonneg (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E):
    0≤ integratedCoreKinetic K ψ:=integral_nonneg (fun X=>Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun l _=>finiteFockEnergy_nonneg K _)))

theorem integrated_core_mass_nonneg (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E):
    0≤ integratedCoreMass K ψ:=integral_nonneg (fun _=>finiteFockEnergy_nonneg _ _)

def fixedFormRadius (α ε:ℝ)(N:ℕ):ℝ:=
  ε^2/(8*(α+1)*((N:ℝ)+1)*(shortHUnitTrace fixedRadialH+1))

def fixedFormLongEta (ε:ℝ)(N:ℕ):ℝ:=ε/(2*((N:ℝ)+1))

def fixedFormMassCoefficient (α ε:ℝ)(N:ℕ):ℝ:=
  (α/ε)*(2*fixedFormRadius α ε N*shortHUnitTrace fixedRadialH*(N:ℝ))+
    (α/fixedFormLongEta ε N)*(fixedFormRadius α ε N)⁻¹*smearEnergy fixedRadialLong*(N:ℝ)

theorem fixed_form_radius_pos (α ε:ℝ)(hα:0≤α)(hε:0<ε)(N:ℕ):
    0<fixedFormRadius α ε N:=by
  have h:=shortHUnitTrace_nonneg fixedRadialH
  unfold fixedFormRadius
  positivity

theorem fixed_form_eta_pos (ε:ℝ)(hε:0<ε)(N:ℕ):0<fixedFormLongEta ε N:=by unfold fixedFormLongEta;positivity

theorem actual_field_infinitesimal_form_bound (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))
    (hB:∀ n≤K,∀ X,Bosonic (fun z=>ψ n (X,z)))(α ε:ℝ)(hα:0≤α)(hε:0<ε):
    √α*|integratedPhysicalField K ψ|≤
      ε*(integratedCoreKinetic K ψ+integratedCoreNumber K ψ)+
        fixedFormMassCoefficient α ε (Fintype.card ι)*integratedCoreMass K ψ := by
  let N:=Fintype.card ι
  let r:=fixedFormRadius α ε N
  let η:=fixedFormLongEta ε N
  let H:=shortHUnitTrace fixedRadialH
  have hN:0≤(N:ℝ):=Nat.cast_nonneg _
  have hH:0≤H:=shortHUnitTrace_nonneg fixedRadialH
  have hr:0<r:=fixed_form_radius_pos α ε hα hε N
  have hη:0<η:=fixed_form_eta_pos ε hε N
  have hA:(α/ε)*(4*r*H*(N:ℝ))≤ε/2:=by
    have hprod:α*H*(N:ℝ)≤(α+1)*(H+1)*((N:ℝ)+1):=by
      gcongr <;> linarith
    have hD:0<(α+1)*((N:ℝ)+1)*(H+1):=by positivity
    unfold r fixedFormRadius
    change α/ε*(4*(ε^2/(8*(α+1)*((N:ℝ)+1)*(H+1)))*H*(N:ℝ))≤ε/2
    field_simp
    nlinarith only [hprod]
  have hB':η*(N:ℝ)≤ε/2:=by
    unfold η fixedFormLongEta
    apply (le_div_iff₀ (by norm_num : 0<(2:ℝ))).mpr
    field_simp
    nlinarith only [hε.le]
  have hG:=integrated_core_number_nonneg K ψ
  have h:=fixed_all_particle_integrated_field_bound K ψ hs hc hB r hr α ε η hα hε hη
  unfold fixedFormMassCoefficient
  change _≤ε*(integratedCoreKinetic K ψ+integratedCoreNumber K ψ)+
    ((α/ε)*(2*r*H*(N:ℝ))+(α/η)*r⁻¹*smearEnergy fixedRadialLong*(N:ℝ))*integratedCoreMass K ψ
  change _≤ε*integratedCoreKinetic K ψ+((α/ε)*(4*r*H*(N:ℝ))+η*(N:ℝ))*integratedCoreNumber K ψ+
    ((α/ε)*(2*r*H*(N:ℝ))+(α/η)*r⁻¹*smearEnergy fixedRadialLong*(N:ℝ))*integratedCoreMass K ψ at h
  linarith only [h,mul_le_mul_of_nonneg_right (add_le_add hA hB') hG]

end NeutralFrohlichFock
