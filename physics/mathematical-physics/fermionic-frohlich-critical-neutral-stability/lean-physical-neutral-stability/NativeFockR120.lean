import NativeFockR119

/-! Homogeneous physical stability inequality for finite Fock core,
then removal of all electron collision support exclusions by the
actual convergent symmetric cutoff. Ordinary finite-spin kinetic
Lieb--Thirring remains the sole nontrivial external analytic input. -/
noncomputable section
set_option maxHeartbeats 600000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nontrivial ι]

theorem finite_spin_core_unnormalized {q:ℕ}(K:ℕ)
    (ψ:∀ n,(ι→PhysSpace)×Sector n→FiniteSpinTensor ι q)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))
    (hPauli:∀ n≤K,SimultaneousFermionic (ψ n))
    (hB:∀ n≤K,∀ X,Bosonic (fun z=>ψ n (X,z)))
    (hfree:∀ X∈tsupport (jointFockMass K ψ),Function.Injective X)
    (hNorm:0<(∫ X,jointFockMass K ψ X ∂particleVolume ι))
    (KL c0 α C:ℝ)(hKL:0<KL)(hq:0<q)(hc0:0<c0)(hα:0<α)
    (hC1:16*shortHUnitTrace fixedRadialH≤C)(hC2:4*shortRUnitTrace fixedRadialD+correctedScalarConstant≤C)
    (hcap:C*c0≤1/4)
    (hLT:∀ n≤K,∀ σ:Mask ι,OrdinaryMixedStateSpinLT (ProbeIndex σ) (ι→Fin q) n q KL):
    (1/2:ℝ)*(∫ X,physicalLocalKinetic K (coreElectronicPartial ψ X) ∂particleVolume ι)-
      uniformStabilityConstant C c0 (hardyConstant (conditionalCapConstant KL 516*physicalCapConstant) q (1/64))*
        (α+α^2)*(Fintype.card ι:ℝ)*(∫ X,jointFockMass K ψ X ∂particleVolume ι)≤
      ∫ X,originalPhysicalForm K ψ X α ∂particleVolume ι := by
  let M:=∫ X,jointFockMass K ψ X ∂particleVolume ι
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
  have huF(X:ι→PhysSpace)(hX:X∈tsupport (jointFockMass K u)):Function.Injective X:=by
    apply hfree X
    have H:support (jointFockMass K u)⊆support (jointFockMass K ψ):=by
      intro Y hY
      by_contra hN
      have hY0:jointFockMass K ψ Y=0:=notMem_support.mp hN
      apply hY
      change jointFockMass K (electronicallyScaled (fun _=>c) ψ) Y=0
      rw [electronically_scaled_mass,hY0,mul_zero]
    exact closure_mono H hX
  have huN:(∫ X,jointFockMass K u X ∂particleVolume ι)=1:=by
    unfold u
    simp_rw [electronically_scaled_mass,integral_const_mul]
    exact hcM
  have H:=actual_finite_spin_neutral_frohlich_core_from_ordinary K q u huS huC huP huB huF huN KL c0 α C hKL hq hc0 hα hC1 hC2 hcap hLT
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

theorem actual_finite_spin_neutral_frohlich_all_smooth_core {q:ℕ}(K:ℕ)
    (ψ:∀ n,(ι→PhysSpace)×Sector n→FiniteSpinTensor ι q)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))
    (hPauli:∀ n≤K,SimultaneousFermionic (ψ n))
    (hB:∀ n≤K,∀ X,Bosonic (fun z=>ψ n (X,z)))
    (hNorm:(∫ X,jointFockMass K ψ X ∂particleVolume ι)=1)
    (KL c0 α C:ℝ)(hKL:0<KL)(hq:0<q)(hc0:0<c0)(hα:0<α)
    (hC1:16*shortHUnitTrace fixedRadialH≤C)(hC2:4*shortRUnitTrace fixedRadialD+correctedScalarConstant≤C)
    (hcap:C*c0≤1/4)
    (hLT:∀ n≤K,∀ σ:Mask ι,OrdinaryMixedStateSpinLT (ProbeIndex σ) (ι→Fin q) n q KL):
    (1/2:ℝ)*(∫ X,physicalLocalKinetic K (coreElectronicPartial ψ X) ∂particleVolume ι)-
      uniformStabilityConstant C c0 (hardyConstant (conditionalCapConstant KL 516*physicalCapConstant) q (1/64))*
        (α+α^2)*(Fintype.card ι:ℝ)≤
      ∫ X,originalPhysicalForm K ψ X α ∂particleVolume ι := by
  let δ:ℕ→ℝ:=fun j=>(j+1:ℝ)⁻¹
  have hδ(j:ℕ):0<δ j:=by unfold δ;positivity
  have hlim:Tendsto δ atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
  let u:ℕ→∀ n,(ι→PhysSpace)×Sector n→FiniteSpinTensor ι q:=fun j n=>collisionCutSector (δ j) (ψ n)
  let M(j:ℕ):ℝ:=∫ X,jointFockMass K (u j) X ∂particleVolume ι
  let T(j:ℕ):ℝ:=∫ X,physicalLocalKinetic K (coreElectronicPartial (u j) X) ∂particleVolume ι
  let H(j:ℕ):ℝ:=∫ X,originalPhysicalForm K (u j) X α ∂particleVolume ι
  let A:=uniformStabilityConstant C c0 (hardyConstant (conditionalCapConstant KL 516*physicalCapConstant) q (1/64))*
        (α+α^2)*(Fintype.card ι:ℝ)
  have hM:Tendsto M atTop (𝓝 1):=by
    rw [←hNorm]
    exact collision_cut_fock_mass_limit δ hδ hlim K ψ hs hc
  have hT:Tendsto T atTop (𝓝 (∫ X,physicalLocalKinetic K (coreElectronicPartial ψ X) ∂particleVolume ι)):=
    collision_cut_fock_kinetic_limit δ hδ hlim K ψ hs hc
  have hH:Tendsto H atTop (𝓝 (∫ X,originalPhysicalForm K ψ X α ∂particleVolume ι)):=
    collision_cut_fock_physical_form_limit δ hδ hlim K ψ hs hc α
  have hMp:∀ᶠ j in atTop,0<M j:=hM (lt_mem_nhds (by norm_num))
  have hRel:∀ᶠ j in atTop,(1/2:ℝ)*T j-A*M j≤H j:=by
    filter_upwards [hMp] with j hj
    exact finite_spin_core_unnormalized K (u j)
      (fun n hn=>collision_cut_sector_C1 _ _ (hs n hn))
      (fun n hn=>collision_cut_sector_compact _ _ (hc n hn))
      (fun n hn=>collision_cut_sector_fermionic _ _ (hPauli n hn))
      (fun n hn X=>collision_cut_sector_bosonic _ _ (hB n hn) X)
      (collision_cut_fock_collisionfree _ (hδ j) K ψ) hj KL c0 α C hKL hq hc0 hα hC1 hC2 hcap hLT
  have he:=le_of_tendsto_of_tendsto ((hT.const_mul (1/2:ℝ)).sub (hM.const_mul A)) hH hRel
  simpa only [mul_one,A] using he

end NeutralFrohlichFock
