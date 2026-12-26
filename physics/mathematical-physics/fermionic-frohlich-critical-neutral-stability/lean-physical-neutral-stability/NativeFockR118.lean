import NativeFockR117

/-! Actual full Hamiltonian convergence across the electronic collision
cutoff. The Coulomb repulsion is dominated by the existing inverse-square
integrability; number and UV-free field have exact quadratic scaling. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nontrivial ι]
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

def electronicallyScaled (a:(ι→PhysSpace)→ℝ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (n:ℕ)(p:(ι→PhysSpace)×Sector n):E:=a p.1•ψ n p

theorem electronically_scaled_mass (a:(ι→PhysSpace)→ℝ)(K:ℕ)
    (ψ:∀ n,(ι→PhysSpace)×Sector n→E)(X:ι→PhysSpace):
    jointFockMass K (electronicallyScaled a ψ) X=a X^2*jointFockMass K ψ X := by
  unfold jointFockMass finiteFockEnergy electronicallyScaled
  simp_rw [energy_smul,Finset.mul_sum]

theorem electronically_scaled_number (a:(ι→PhysSpace)→ℝ)(K:ℕ)
    (ψ:∀ n,(ι→PhysSpace)×Sector n→E)(X:ι→PhysSpace):
    unshiftedNumberActual K (fun n z=>electronicallyScaled a ψ n (X,z))=
      a X^2*unshiftedNumberActual K (fun n z=>ψ n (X,z)) := by
  unfold unshiftedNumberActual electronicallyScaled
  simp_rw [energy_smul,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro n _;ring

theorem electronically_scaled_field_density (a:(ι→PhysSpace)→ℝ)(K:ℕ)
    (ψ:∀ n,(ι→PhysSpace)×Sector n→E)(X:ι→PhysSpace)(y:PhysSpace):
    finiteDensityJoint K (electronicallyScaled a ψ) (X,y)=a X^2*finiteDensityJoint K ψ (X,y) := by
  unfold finiteDensityJoint finiteFieldDensity sectorFieldDensity electronicallyScaled
  simp only [real_inner_smul_left,real_inner_smul_right]
  have he(n:ℕ):(∫ z:Sector n,a X*(a X*inner ℝ (ψ n (X,z)) (ψ (n+1) (X,Fin.cons y z))) ∂ν n)=
      a X^2*(∫ z:Sector n,inner ℝ (ψ n (X,z)) (ψ (n+1) (X,Fin.cons y z)) ∂ν n):=by
    simp_rw [integral_const_mul];ring
  simp_rw [he]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  ring

def originalNonkineticForm (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)(X:ι→PhysSpace)(α:ℝ):ℝ :=
  unshiftedNumberActual K (fun n z=>ψ n (X,z))+
  Real.sqrt α*(∑ i,∫ y,physicalCoulombField (X i) y*finiteDensityJoint K ψ (X,y))+
  α*(∑ i,∑ j∈Finset.univ.erase i,(dist (X i) (X j))⁻¹)*jointFockMass K ψ X

theorem original_nonkinetic_scale (a:(ι→PhysSpace)→ℝ)(K:ℕ)
    (ψ:∀ n,(ι→PhysSpace)×Sector n→E)(X:ι→PhysSpace)(α:ℝ):
    originalNonkineticForm K (electronicallyScaled a ψ) X α=a X^2*originalNonkineticForm K ψ X α := by
  unfold originalNonkineticForm
  rw [electronically_scaled_mass,electronically_scaled_number]
  simp_rw [electronically_scaled_field_density]
  have he(i:ι):(∫ y,physicalCoulombField (X i) y*(a X^2*finiteDensityJoint K ψ (X,y)))=
      a X^2*(∫ y,physicalCoulombField (X i) y*finiteDensityJoint K ψ (X,y)):=by
    rw [←integral_const_mul]
    congr 1
    funext y;ring
  simp_rw [he,←Finset.mul_sum]
  ring

theorem original_repulsion_integrable_all_smooth (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n)):
    Integrable (fun X=>(∑ i,∑ j∈Finset.univ.erase i,(dist (X i) (X j))⁻¹)*jointFockMass K ψ X) (particleVolume ι) := by
  let P:=jointFockMass K ψ
  let J:=nearestSquareSum (ι:=ι)
  have hP:=core_mass_integrable K ψ hs hc
  have hJ:=fock_nearest_square_integrable K ψ hs hc
  simp_rw [Finset.sum_mul]
  apply integrable_finset_sum
  intro i _
  apply integrable_finset_sum
  intro j hj
  have hij: i≠j:=Ne.symm (Finset.mem_erase.mp hj).1
  apply (hP.add hJ).mono'
  · exact ((((continuous_apply i).dist (continuous_apply j)).measurable.inv).aestronglyMeasurable).mul hP.aestronglyMeasurable
  · filter_upwards [particleVolume_collision_free (ι:=ι)] with X hX
    have hp0:0≤P X:=finiteFockEnergy_nonneg _ _
    have hd:0<dist (X i) (X j):=dist_pos.mpr (hX.ne hij)
    have hn:0<nearestSeparation X i:=nearestSeparation_pos X hX i
    have he:(dist (X i) (X j))⁻¹≤(nearestSeparation X i)⁻¹:=
      (inv_le_inv₀ hd hn).mpr (actual_nearest_le_pair X i j (Ne.symm hij))
    have h2:(dist (X i) (X j))⁻¹^2≤J X:=
      (pow_le_pow_left₀ (inv_nonneg.mpr hd.le) he 2).trans
        (Finset.single_le_sum (fun k _=>sq_nonneg ((nearestSeparation X k)⁻¹)) (Finset.mem_univ i))
    have h3:(dist (X i) (X j))⁻¹≤1+J X:=by nlinarith [sq_nonneg ((dist (X i) (X j))⁻¹-1/2)]
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hd.le) hp0)]
    change _≤P X+J X*P X
    linarith only [mul_le_mul_of_nonneg_right h3 hp0]

theorem original_nonkinetic_integrable (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))(α:ℝ):
    Integrable (fun X=>originalNonkineticForm K ψ X α) (particleVolume ι) := by
  have D:=actual_finite_joint_density_C1 K ψ hs hc
  have hn:=core_number_integrable K ψ hs hc
  have hf:Integrable (fun X=>Real.sqrt α*(∑ i,∫ y,physicalCoulombField (X i) y*finiteDensityJoint K ψ (X,y))) (particleVolume ι):=
    (integrable_finset_sum _ (fun i _=>physical_coulomb_expectation_integrable (finiteDensityJoint K ψ) D.1 D.2 i)).const_mul _
  have hr:=original_repulsion_integrable_all_smooth K ψ hs hc
  unfold originalNonkineticForm
  simp_rw [mul_assoc]
  exact (hn.add hf).add (hr.const_mul α)

theorem collision_cut_integral_limit (δ:ℕ→ℝ)(hδ:∀ j,0<δ j)(hlim:Tendsto δ atTop (𝓝 0))
    (g:(ι→PhysSpace)→ℝ)(hg:Integrable g (particleVolume ι)):
    Tendsto (fun j=>∫ X,collisionCutoff (δ j) X^2*g X ∂particleVolume ι)
      atTop (𝓝 (∫ X,g X ∂particleVolume ι)) := by
  apply tendsto_integral_of_dominated_convergence (fun X=>‖g X‖)
  · intro j
    exact (((collision_cutoff_C1 (δ j)).continuous.pow 2).aestronglyMeasurable).mul hg.aestronglyMeasurable
  · exact hg.norm
  · intro j
    apply Eventually.of_forall
    intro X
    have H:=collision_cutoff_bounds (δ j) X
    rw [norm_mul,Real.norm_eq_abs (collisionCutoff (δ j) X^2),abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_right (show collisionCutoff (δ j) X^2≤1 by nlinarith only [H.1,H.2,mul_nonneg H.1 (sub_nonneg.mpr H.2)]) (norm_nonneg _)).trans_eq (one_mul _)
  · filter_upwards [particleVolume_collision_free (ι:=ι)] with X hX
    apply tendsto_const_nhds.congr'
    filter_upwards [collision_cutoff_eventually_one X hX δ hδ hlim] with j hj
    simp [hj]

theorem collision_cut_fock_mass_limit (δ:ℕ→ℝ)(hδ:∀ j,0<δ j)(hlim:Tendsto δ atTop (𝓝 0))
    (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n)):
    Tendsto (fun j=>∫ X,jointFockMass K (fun n=>collisionCutSector (δ j) (ψ n)) X ∂particleVolume ι)
      atTop (𝓝 (∫ X,jointFockMass K ψ X ∂particleVolume ι)) := by
  change Tendsto (fun j=>∫ X,jointFockMass K (electronicallyScaled (collisionCutoff (δ j)) ψ) X ∂particleVolume ι) _ _
  simp_rw [electronically_scaled_mass]
  exact collision_cut_integral_limit δ hδ hlim _ (core_mass_integrable K ψ hs hc)

theorem collision_cut_fock_nonkinetic_limit (δ:ℕ→ℝ)(hδ:∀ j,0<δ j)(hlim:Tendsto δ atTop (𝓝 0))
    (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))(α:ℝ):
    Tendsto (fun j=>∫ X,originalNonkineticForm K (fun n=>collisionCutSector (δ j) (ψ n)) X α ∂particleVolume ι)
      atTop (𝓝 (∫ X,originalNonkineticForm K ψ X α ∂particleVolume ι)) := by
  change Tendsto (fun j=>∫ X,originalNonkineticForm K (electronicallyScaled (collisionCutoff (δ j)) ψ) X α ∂particleVolume ι) _ _
  simp_rw [original_nonkinetic_scale]
  exact collision_cut_integral_limit δ hδ hlim _ (original_nonkinetic_integrable K ψ hs hc α)

end NeutralFrohlichFock
