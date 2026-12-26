import NativeFockR120

/-! Homogeneous stability for every real spinful smooth compact
finite-Fock vector, including the zero vector. -/
noncomputable section
set_option maxHeartbeats 600000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nontrivial ι]
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

theorem zero_fock_mass_zero_sectors (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))
    (hM:(∫ X,jointFockMass K ψ X ∂particleVolume ι)=0):
    ∀ n≤K,ψ n=0 := by
  let P:=jointFockMass K ψ
  have hP:=actual_fock_mass_C1 K ψ hs hc
  have hP0(X:ι→PhysSpace):0≤P X:=finiteFockEnergy_nonneg _ _
  have hPae:P=ᵐ[particleVolume ι] 0:=
    (integral_eq_zero_iff_of_nonneg hP0 (core_mass_integrable K ψ hs hc)).mp hM
  rw [particleVolume_eq_volume] at hPae
  have hPEq:P=0:=(volume:Measure (ι→PhysSpace)).eq_of_ae_eq hPae hP.1.continuous continuous_const
  intro n hn
  funext p
  obtain ⟨X,z⟩:=p
  have hE:sectorEnergy (fun t=>ψ n (X,t))≤P X:=by
    unfold P jointFockMass finiteFockEnergy
    exact Finset.single_le_sum (f:=fun n=>sectorEnergy (fun t=>ψ n (X,t))) (fun k _=>integral_nonneg (fun _=>sq_nonneg _)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  rw [hPEq] at hE
  have hE0:sectorEnergy (fun t=>ψ n (X,t))=0:=le_antisymm hE (integral_nonneg (fun _=>sq_nonneg _))
  have hLp:=joint_slice_memLp (μ:=ν n) (ψ n) (hs n hn).continuous (hc n hn) X
  have hIn:Integrable (fun t=>‖ψ n (X,t)‖^2) (ν n):=hLp.integrable_norm_pow (by norm_num)
  have hAE:(fun t=>‖ψ n (X,t)‖^2)=ᵐ[ν n] 0:=
    (integral_eq_zero_iff_of_nonneg (fun _=>sq_nonneg _) hIn).mp hE0
  rw [ν,particleVolume_eq_volume] at hAE
  have hZ:(fun t=>‖ψ n (X,t)‖^2)=0:=(volume:Measure (Sector n)).eq_of_ae_eq hAE
    (((hs n hn).continuous.comp (by fun_prop : Continuous (fun t:Sector n=>(X,t)))).norm.pow 2) continuous_const
  have h0:‖ψ n (X,z)‖^2=0:=congrFun hZ z
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (ψ n (X,z))])

theorem zero_fock_mass_forms (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hZ:∀ n≤K,ψ n=0)(X:ι→PhysSpace)(α:ℝ):
    jointFockMass K ψ X=0 ∧ physicalLocalKinetic K (coreElectronicPartial ψ X)=0 ∧
      originalPhysicalForm K ψ X α=0 := by
  have hE(n:ℕ)(hn:n≤K):sectorEnergy (fun z=>ψ n (X,z))=0:=by rw [hZ n hn];simp [sectorEnergy]
  have hM:jointFockMass K ψ X=0:=by
    unfold jointFockMass finiteFockEnergy
    exact Finset.sum_eq_zero (fun n hn=>hE n (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))
  have hT:physicalLocalKinetic K (coreElectronicPartial ψ X)=0:=by
    unfold physicalLocalKinetic coreElectronicPartial finiteFockEnergy
    refine Finset.sum_eq_zero (fun i _=>Finset.sum_eq_zero (fun l _=>Finset.sum_eq_zero (fun n hn=>?_)))
    change sectorEnergy (jointPartial (ψ n) X (electronicDirection i (physBasis l)))=0
    rw [hZ n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))]
    simp [jointPartial,sectorEnergy]
  have hN:unshiftedNumberActual K (fun n z=>ψ n (X,z))=0:=by
    unfold unshiftedNumberActual
    apply Finset.sum_eq_zero
    intro n hn
    rw [hE _ (Nat.succ_le_of_lt (Finset.mem_range.mp hn)),mul_zero]
  have hF(y:PhysSpace):finiteDensityJoint K ψ (X,y)=0:=by
    unfold finiteDensityJoint finiteFieldDensity
    rw [Finset.sum_eq_zero,mul_zero]
    intro n hn
    change Real.sqrt (n+1)*sectorFieldDensity (fun z=>ψ n (X,z)) (fun z=>ψ (n+1) (X,z)) y=0
    rw [hZ _ (Nat.le_of_lt (Finset.mem_range.mp hn))]
    simp [sectorFieldDensity]
  refine ⟨hM,hT,?_⟩
  simp_rw [originalPhysicalForm,hM,hT,hN,hF,mul_zero,integral_zero,Finset.sum_const_zero,add_zero]
  simp

theorem actual_finite_spin_neutral_frohlich_all_smooth_homogeneous {q:ℕ}(K:ℕ)
    (ψ:∀ n,(ι→PhysSpace)×Sector n→FiniteSpinTensor ι q)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))
    (hPauli:∀ n≤K,SimultaneousFermionic (ψ n))
    (hB:∀ n≤K,∀ X,Bosonic (fun z=>ψ n (X,z)))
    (KL c0 α C:ℝ)(hKL:0<KL)(hq:0<q)(hc0:0<c0)(hα:0<α)
    (hC1:16*shortHUnitTrace fixedRadialH≤C)(hC2:4*shortRUnitTrace fixedRadialD+correctedScalarConstant≤C)
    (hcap:C*c0≤1/4)
    (hLT:∀ n≤K,∀ σ:Mask ι,OrdinaryMixedStateSpinLT (ProbeIndex σ) (ι→Fin q) n q KL):
    (1/2:ℝ)*(∫ X,physicalLocalKinetic K (coreElectronicPartial ψ X) ∂particleVolume ι)-
      uniformStabilityConstant C c0 (hardyConstant (conditionalCapConstant KL 516*physicalCapConstant) q (1/64))*
        (α+α^2)*(Fintype.card ι:ℝ)*(∫ X,jointFockMass K ψ X ∂particleVolume ι)≤
      ∫ X,originalPhysicalForm K ψ X α ∂particleVolume ι := by
  let M:=∫ X,jointFockMass K ψ X ∂particleVolume ι
  have hM:0≤M:=integral_nonneg (fun _=>finiteFockEnergy_nonneg _ _)
  by_cases hz:M=0
  · have hZ:=zero_fock_mass_zero_sectors K ψ hs hc hz
    simp_rw [(fun X=>(zero_fock_mass_forms K ψ hZ X α).1),(fun X=>(zero_fock_mass_forms K ψ hZ X α).2.1),
      (fun X=>(zero_fock_mass_forms K ψ hZ X α).2.2),integral_zero,mul_zero,sub_zero]
    exact le_rfl
  have hNorm:0<M:=lt_of_le_of_ne hM (Ne.symm hz)
  let c:ℝ:=(√M)⁻¹
  let u:=electronicallyScaled (fun _=>c) ψ
  have hcM:c^2*M=1:=by unfold c;rw [inv_pow,Real.sq_sqrt hNorm.le,inv_mul_cancel₀ hNorm.ne']
  have huS(n:ℕ)(hn:n≤K):ContDiff ℝ 1 (u n):=by
    change ContDiff ℝ 1 (c•ψ n)
    exact (hs n hn).const_smul c
  have huC(n:ℕ)(hn:n≤K):HasCompactSupport (u n):=by
    change HasCompactSupport (c•ψ n)
    exact (hc n hn).smul_left
  have huP(n:ℕ)(hn:n≤K):SimultaneousFermionic (u n):=by
    intro X t s i j hij
    change c*ψ n (X∘Equiv.swap i j,t) (s∘Equiv.swap i j)= -(c*ψ n (X,t) s)
    rw [hPauli n hn X t s i j hij,mul_neg]
  have huB(n:ℕ)(hn:n≤K)(X:ι→PhysSpace):Bosonic (fun z=>u n (X,z)):=by
    intro e z
    exact congrArg (fun v=>c•v) (hB n hn X e z)
  have huN:(∫ X,jointFockMass K u X ∂particleVolume ι)=1:=by
    unfold u
    simp_rw [electronically_scaled_mass,integral_const_mul]
    exact hcM
  have H:=actual_finite_spin_neutral_frohlich_all_smooth_core K u huS huC huP huB huN KL c0 α C hKL hq hc0 hα hC1 hC2 hcap hLT
  unfold u at H
  simp_rw [constant_scaled_kinetic,constant_scaled_original_form,integral_const_mul] at H
  have H2:=mul_le_mul_of_nonneg_right H hNorm.le
  change _*M≤_ at H2
  calc
    _=(1/2*(c^2*(∫ X,physicalLocalKinetic K (coreElectronicPartial ψ X) ∂particleVolume ι))-
      uniformStabilityConstant C c0 (hardyConstant (conditionalCapConstant KL 516*physicalCapConstant) q (1/64))*
        (α+α^2)*(Fintype.card ι:ℝ))*M:=by
      change _-_*M=_
      linear_combination -(1/2*(∫ X,physicalLocalKinetic K (coreElectronicPartial ψ X) ∂particleVolume ι))*hcM
    _≤_:=H2.trans_eq (by
      change c^2*(∫ X,originalPhysicalForm K ψ X α ∂particleVolume ι)*M=_
      rw [mul_right_comm,hcM,one_mul])

end NeutralFrohlichFock
