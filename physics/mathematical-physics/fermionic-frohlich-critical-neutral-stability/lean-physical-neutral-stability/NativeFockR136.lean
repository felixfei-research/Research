import NativeFockR135

/-! Coulomb repulsion infinitesimal form boundedness on actual finite
Fock smooth core, by quantitative ordinary pair Hardy. Together with
R133 this gives quantitative equivalence of the full shifted
Hamiltonian form value and kinetic+number+mass form norm square. -/
noncomputable section
set_option maxHeartbeats 600000
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι E:Type*}[Fintype ι][DecidableEq ι][Nontrivial ι]
  [NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

def integratedCoreRepulsion (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E):ℝ:=
  ∫ X,repulsionWeight X*jointFockMass K ψ X ∂particleVolume ι

theorem fock_pair_square_integrable (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))(i j:ι):
    Integrable (fun X=>(dist (X i) (X j))⁻¹^2*jointFockMass K ψ X) (particleVolume ι) := by
  unfold jointFockMass finiteFockEnergy
  simp_rw [Finset.mul_sum]
  apply integrable_finset_sum
  intro n hn
  have hn':=Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  have h:=actual_particle_pair_integrable (sectorElectronicSlice (ψ n) (hs n hn') (hc n hn'))
    (sector_electronic_slice_C1 (ψ n) (hs n hn') (hc n hn'))
    (sector_electronic_slice_compact (ψ n) (hs n hn') (hc n hn')) i j
  simp_rw [sector_electronic_slice_norm] at h
  exact h

theorem fock_pair_inverse_young (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))(i j:ι)(δ:ℝ)(hδ:0<δ):
    Integrable (fun X=>(dist (X i) (X j))⁻¹*jointFockMass K ψ X) (particleVolume ι)∧
    (∫ X,(dist (X i) (X j))⁻¹*jointFockMass K ψ X ∂particleVolume ι)≤
      4*δ*(∑ l:Fin 3,∫ X,finiteFockEnergy K (coreElectronicPartial ψ X i l) ∂particleVolume ι)+
      (4*δ)⁻¹*integratedCoreMass K ψ := by
  let P:=jointFockMass K ψ
  let a:=fun X:ι→PhysSpace=>(dist (X i) (X j))⁻¹
  have ha(X:ι→PhysSpace):0≤a X:=inv_nonneg.mpr dist_nonneg
  have hI:=fock_pair_square_integrable K ψ hs hc i j
  have hM:=any_core_mass_integrable K ψ hs hc
  let B:=fun X=>δ*(a X^2*P X)+(4*δ)⁻¹*P X
  have hB:Integrable B (particleVolume ι):=(hI.const_mul δ).add (hM.const_mul _)
  have hy(X:ι→PhysSpace):a X≤δ*a X^2+(4*δ)⁻¹:=by
    have h:=mul_nonneg hδ.le (sq_nonneg (a X-(2*δ)⁻¹))
    have hn:δ*(a X-(2*δ)⁻¹)^2=δ*a X^2-a X+(4*δ)⁻¹:=by field_simp [hδ.ne'];ring
    rw [hn] at h;linarith
  have hPt(X:ι→PhysSpace):a X*P X≤B X:=by
    have h:=mul_le_mul_of_nonneg_right (hy X) (finiteFockEnergy_nonneg K (fun n z=>ψ n (X,z)))
    change a X*P X≤(δ*a X^2+(4*δ)⁻¹)*P X at h
    unfold B
    linarith only [h]
  have hInt:Integrable (fun X=>a X*P X) (particleVolume ι):=by
    apply hB.mono'
    · exact ((((continuous_apply i).dist (continuous_apply j)).measurable.inv).aestronglyMeasurable).mul hM.aestronglyMeasurable
    · apply Eventually.of_forall;intro X
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (ha X) (show 0≤P X from finiteFockEnergy_nonneg K _))]
      exact hPt X
  refine ⟨hInt,?_⟩
  have H:=integral_mono hInt hB hPt
  unfold B at H
  rw [integral_add (hI.const_mul δ) (hM.const_mul _),integral_const_mul,integral_const_mul] at H
  have H2:=mul_le_mul_of_nonneg_left (fock_pair_square_bound K ψ hs hc i j) hδ.le
  unfold a P at H
  unfold integratedCoreMass
  linarith only [H,H2]

theorem integrated_repulsion_nonneg (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E):
    0≤ integratedCoreRepulsion K ψ:=integral_nonneg (fun X=>mul_nonneg (Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>inv_nonneg.mpr dist_nonneg))) (finiteFockEnergy_nonneg _ _))

theorem actual_repulsion_relative_bound (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))(δ:ℝ)(hδ:0<δ):
    integratedCoreRepulsion K ψ≤4*δ*(Fintype.card ι:ℝ)*integratedCoreKinetic K ψ+
      (4*δ)⁻¹*(Fintype.card ι:ℝ)^2*integratedCoreMass K ψ := by
  let J(i:ι):ℝ:=∑ l:Fin 3,∫ X,finiteFockEnergy K (coreElectronicPartial ψ X i l) ∂particleVolume ι
  let M:=integratedCoreMass K ψ
  let N:ℝ:=Fintype.card ι
  have hJ(i:ι):0≤J i:=Finset.sum_nonneg (fun _ _=>integral_nonneg (fun _=>finiteFockEnergy_nonneg _ _))
  have hM:=integrated_core_mass_nonneg K ψ
  have hR(i j:ι):=(fock_pair_inverse_young K ψ hs hc i j δ hδ)
  have hI(i:ι):Integrable (fun X=>∑ j∈Finset.univ.erase i,(dist (X i) (X j))⁻¹*jointFockMass K ψ X) (particleVolume ι):=
    integrable_finset_sum _ (fun j _=>(hR i j).1)
  unfold integratedCoreRepulsion repulsionWeight
  simp_rw [Finset.sum_mul]
  rw [integral_finset_sum _ (fun i _=>hI i)]
  have hE(i:ι):(∫ X,∑ j∈Finset.univ.erase i,(dist (X i) (X j))⁻¹*jointFockMass K ψ X ∂particleVolume ι)=
      ∑ j∈Finset.univ.erase i,∫ X,(dist (X i) (X j))⁻¹*jointFockMass K ψ X ∂particleVolume ι:=
    integral_finset_sum _ (fun j _=>(hR i j).1)
  simp_rw [hE]
  have H(i:ι): (∑ j∈Finset.univ.erase i,∫ X,(dist (X i) (X j))⁻¹*jointFockMass K ψ X ∂particleVolume ι)≤
      N*(4*δ*J i+(4*δ)⁻¹*M):=by
    calc
      _≤∑ _∈Finset.univ.erase i,(4*δ*J i+(4*δ)⁻¹*M):=
        Finset.sum_le_sum (fun j _=>(hR i j).2)
      _≤_:=by
        rw [Finset.sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right
        · unfold N
          exact_mod_cast ((Finset.card_le_card (Finset.erase_subset i Finset.univ)).trans_eq Finset.card_univ)
        · have h:=hJ i
          positivity
  calc
    _≤∑ i:ι,N*(4*δ*J i+(4*δ)⁻¹*M):=Finset.sum_le_sum (fun i _=>H i)
    _=4*δ*N*integratedCoreKinetic K ψ+(4*δ)⁻¹*N^2*M:=by
      simp_rw [integrated_core_kinetic_coordinates K ψ hs hc]
      change _=4*δ*N*(∑ i,J i)+(4*δ)⁻¹*N^2*M
      simp_rw [mul_add,Finset.sum_add_distrib,←Finset.mul_sum]
      simp [N]
      ring

def repulsionMassCoefficient (α ε:ℝ)(N:ℕ):ℝ:=α*(4*(ε/(4*(α+1)*((N:ℝ)+1))))⁻¹*(N:ℝ)^2

theorem actual_repulsion_infinitesimal_form_bound (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))(α ε:ℝ)(hα:0≤α)(hε:0<ε):
    α*integratedCoreRepulsion K ψ≤ε*integratedCoreKinetic K ψ+
      repulsionMassCoefficient α ε (Fintype.card ι)*integratedCoreMass K ψ := by
  let N:=Fintype.card ι
  let δ:=ε/(4*(α+1)*((N:ℝ)+1))
  have hδ:0<δ:=by unfold δ;positivity
  have hN:0≤(N:ℝ):=Nat.cast_nonneg _
  have hCoeff:α*4*δ*(N:ℝ)≤ε:=by
    unfold δ
    field_simp
    nlinarith only [hα,hN]
  have hT:=integrated_core_kinetic_nonneg K ψ
  have h:=mul_le_mul_of_nonneg_left (actual_repulsion_relative_bound K ψ hs hc δ hδ) hα
  unfold repulsionMassCoefficient
  change _≤ε*integratedCoreKinetic K ψ+(α*(4*δ)⁻¹*(N:ℝ)^2)*integratedCoreMass K ψ
  change _≤α*(4*δ*(N:ℝ)*integratedCoreKinetic K ψ+(4*δ)⁻¹*(N:ℝ)^2*integratedCoreMass K ψ) at h
  linarith only [h,mul_le_mul_of_nonneg_right hCoeff hT]

end NeutralFrohlichFock
