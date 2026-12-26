import NativeFockR100

/-! True shifted/cross-field algebra, with the sign of the electronic
partial explicitly tracked, and corrected self scalar. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {ι:Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem actual_cross_pair_shift_difference (K:ℕ)(f:PhysSpace→ℝ)(c:ℝ)
    (p ψ:∀ n,Sector n→E)(hf:MemLp f 2 volume)(hp:∀ n≤K,MemLp (p n) 2 (ν n))
    (hψ:∀ n≤K,MemLp (ψ n) 2 (ν n))(hB:∀ n≤K,Bosonic (p n)):
    physical_pairing K f c p ψ=physical_pairing K f 0 p ψ+2*c*(∑ n∈Finset.range (K+1),pairEnergy (p n) (ψ n)) := by
  rw [actual_cross_field_pair K f c p ψ hf hp hψ hB,actual_cross_field_pair K f 0 p ψ hf hp hψ hB]
  ring

theorem cross_pair_neg (K:ℕ)(f:PhysSpace→ℝ)(c:ℝ)(p ψ:∀ n,Sector n→E):
    physical_pairing K f c (fun n z=> -p n z) ψ= -physical_pairing K f c p ψ := by
  unfold physical_pairing pairEnergy
  simp_rw [inner_neg_left,integral_neg,Finset.sum_neg_distrib]

theorem sector_energy_neg {n:ℕ}(u:Sector n→E):
    sectorEnergy (fun z=> -u z)=sectorEnergy u:=by simp [sectorEnergy,norm_neg]

theorem local_kinetic_neg (K:ℕ)(p:ι→Fin 3→(n:ℕ)→Sector n→E):
    physicalLocalKinetic K (fun i l n z=> -p i l n z)=physicalLocalKinetic K p:=by
  unfold physicalLocalKinetic finiteFockEnergy
  simp_rw [sector_energy_neg]

def coreElectronicPartial (ψ:∀ n,(ι→PhysSpace)×Sector n→E)(X:ι→PhysSpace)(i:ι)(l:Fin 3)(n:ℕ):Sector n→E :=
  jointPartial (ψ n) X (electronicDirection i (physBasis l))

def correctedScalar (K:ℕ)(X:ι→PhysSpace)(c0 α:ℝ)(ψ:∀ n,Sector n→E):ℝ :=
  fixedScalarPerState K X c0 α ψ+2*α*finiteFockEnergy K ψ*frameRadiusCost X c0 α*selfShortLongConst

def correctedScalarConstant:ℝ:=fixedScalarConstant+2*|selfShortLongConst|

theorem correctedScalar_bound (K:ℕ)(X:ι→PhysSpace)(hx:Function.Injective X)
    (c0 α:ℝ)(hc0:0<c0)(hα:0<α)(ψ:∀ n,Sector n→E):
    |correctedScalar K X c0 α ψ|≤correctedScalarConstant*α*frameRadiusCost X c0 α*finiteFockEnergy K ψ := by
  have hQ:0≤frameRadiusCost X c0 α:=Finset.sum_nonneg fun i _=>inv_nonneg.mpr (actual_short_frame_radius_pos X hx c0 α hc0 hα i).le
  have hP:=finiteFockEnergy_nonneg K ψ
  unfold correctedScalar correctedScalarConstant
  refine (abs_add_le _ _).trans ?_
  have H:=actual_fixedScalarPerState_bound K X hx c0 α hc0 hα ψ
  simp only [abs_mul,abs_of_nonneg (show (0:ℝ)≤2 by norm_num),abs_of_nonneg hα.le,abs_of_nonneg hP,abs_of_nonneg hQ]
  nlinarith only [H]

def originalSplitForm (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)(X:ι→PhysSpace)(c0 α:ℝ):ℝ :=
  physicalLocalKinetic K (coreElectronicPartial ψ X)+
  unshiftedNumberActual K (fun n z=>ψ n (X,z))+
  fieldExpectationActual K (fixedLongShift X c0 α) (fun n z=>ψ n (X,z))+
  Real.sqrt α*(∑ i,∫ y,finiteDensityJoint K ψ (X,y)*shortSActual c0 α i X y)+
  α*(∑ i,∑ j ∈ Finset.univ.erase i,(dist (X i) (X j))⁻¹)*jointFockMass K ψ X

def coreCorrectedShiftedForm (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)(X:ι→PhysSpace)(c0 α:ℝ):ℝ :=
  localShiftedFormPhysical K X c0 α fixedRadialH (fixedSelfRadiusDerivative X c0 α)
    fixedRadialD (fixedLongShift X c0 α) (fun n z=>ψ n (X,z))
    (fun i l n z=> -coreElectronicPartial ψ X i l n z)
    (correctedScalar K X c0 α (fun n z=>ψ n (X,z)))

/-- The corrected scalar is sufficient for the physical local
coercivity; no sign change in the kinetic energy. -/
theorem core_corrected_shifted_coercivity_ae (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))
    (hB:∀ n≤K,∀ X,Bosonic (fun z=>ψ n (X,z)))
    (c0 α C:ℝ)(hc0:0<c0)(hα:0<α)
    (hC1:16*shortHUnitTrace fixedRadialH≤C)(hC2:4*shortRUnitTrace fixedRadialD+correctedScalarConstant≤C)
    (hcap:C*α*globalRadius c0 α≤1/4):
    ∀ᵐ X:ι→PhysSpace ∂particleVolume ι,
      3/4*physicalLocalKinetic K (coreElectronicPartial ψ X)+
      1/2*shiftedNumberActual K (fixedLongShift X c0 α) (fun n z=>ψ n (X,z))-
      C*α*frameRadiusCost X c0 α*jointFockMass K ψ X-
      C*α*globalRadius c0 α*(Fintype.card ι:ℝ)*jointFockMass K ψ X≤
      coreCorrectedShiftedForm K ψ X c0 α := by
  obtain ⟨hχ,hleft,hright,hχb,hD,hDb⟩:=actual_unit_cutoff_properties
  filter_upwards [particleVolume_ae_regular_radii (ι:=ι) c0 α,actual_self_radius_gradient_sq_ae (ι:=ι) c0 α] with X hX ha
  have hψ (n:ℕ)(hn:n≤K):MemLp (fun z=>ψ n (X,z)) 2 (ν n):=by
    simpa [ν,particleVolume_eq_volume] using joint_slice_memLp (ψ n) (hs n hn).continuous (hc n hn) X
  have hp (i:ι)(l:Fin 3)(n:ℕ)(hn:n≤K):MemLp (fun z=> -coreElectronicPartial ψ X i l n z) 2 (ν n):=by
    unfold coreElectronicPartial
    have H:=joint_partial_memLp (μ:=(volume:Measure (Sector n))) (ψ n) (hs n hn) (hc n hn) X (electronicDirection i (physBasis l))
    simpa [ν,particleVolume_eq_volume] using H.neg
  have H:=physical_local_shifted_form_coercivity K X hX.1 c0 α correctedScalarConstant C hc0 hα
    (by unfold correctedScalarConstant fixedScalarConstant;positivity) fixedRadialH (fixedSelfRadiusDerivative X c0 α)
    fixedRadialD (fixedLongShift X c0 α) (fun n z=>ψ n (X,z)) (fun i l n z=> -coreElectronicPartial ψ X i l n z)
    (unit_radial_H_exterior_zero _ hright) (unit_radial_H_measurable _ hχ) (unit_radial_H_sq_integrable _ hχ hright hχb)
    (unit_radial_D_exterior_zero _ hright) (unit_radial_D_measurable _ hχ) (unit_radial_D_sq_integrable _ hχ hright _ hD hDb)
    ha (actual_fixedLongShift_memLp X hX.1 c0 α hc0 hα) hψ (fun n hn=>hB n hn X) hp hC1 hC2 hcap
    (correctedScalar K X c0 α (fun n z=>ψ n (X,z))) (correctedScalar_bound K X hX.1 c0 α hc0 hα _)
  rw [local_kinetic_neg] at H
  exact H

end NeutralFrohlichFock
