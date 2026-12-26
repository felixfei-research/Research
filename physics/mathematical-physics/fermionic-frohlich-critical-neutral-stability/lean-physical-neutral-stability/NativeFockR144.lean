import NativeFockR143
import NativeFockR141
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

theorem any_original_physical_integrable (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))(α:ℝ):
    Integrable (fun X=>originalPhysicalForm K ψ X α) (particleVolume ι) := by
  by_cases hι:Nontrivial ι
  · letI:=hι
    exact original_physical_integrable_all_smooth K ψ hs hc α
  · letI:Subsingleton ι:=not_nontrivial_iff_subsingleton.mp hι
    unfold originalPhysicalForm
    simp_rw [single_electron_repulsion_zero,mul_zero,zero_mul,add_zero]
    have hφ:=actual_finite_joint_density_C1 K ψ hs hc
    exact ((any_core_kinetic_integrable K ψ hs hc).add (any_core_number_integrable K ψ hs hc)).add
      ((integrable_finset_sum _ (fun i _=>fixed_any_particle_coulomb_expectation_integrable _ hφ.1 hφ.2 i)).const_mul _)

theorem physical_original_interpolate_pointwise (K:ℕ)(u v:∀ n,(ι→PhysSpace)×Sector n→E)
    (hsu:∀ n≤K,ContDiff ℝ 1 (u n))(hsv:∀ n≤K,ContDiff ℝ 1 (v n))
    (hcu:∀ n≤K,HasCompactSupport (u n))(hcv:∀ n≤K,HasCompactSupport (v n))(X:ι→PhysSpace)(α t:ℝ):
    originalPhysicalForm K (fockLinearCombine u v t) X α=quadInterpolate
      (originalPhysicalForm K u X α) (originalPhysicalForm K v X α)
      (originalPhysicalForm K (fockLinearCombine u v 1) X α)
      (originalPhysicalForm K (fockLinearCombine u v (-1)) X α) t := by
  have cc(s:ℝ)(m:ℕ)(hm:m≤K):ContDiff ℝ 1 (fockLinearCombine u v s m):=
    (hsu m hm).add ((hsv m hm).const_smul s)
  have cp(s:ℝ)(m:ℕ)(hm:m≤K):HasCompactSupport (fockLinearCombine u v s m):=(hcu m hm).add (hcv m hm).smul_left
  have hF(i:ι):(∫ y,physicalCoulombField (X i) y*finiteDensityJoint K (fockLinearCombine u v t) (X,y))=
    quadInterpolate
      (∫ y,physicalCoulombField (X i) y*finiteDensityJoint K u (X,y))
      (∫ y,physicalCoulombField (X i) y*finiteDensityJoint K v (X,y))
      (∫ y,physicalCoulombField (X i) y*finiteDensityJoint K (fockLinearCombine u v 1) (X,y))
      (∫ y,physicalCoulombField (X i) y*finiteDensityJoint K (fockLinearCombine u v (-1)) (X,y)) t := by
    simp_rw [finite_density_interpolate K u v hsu hsv hcu hcv X _ t,quad_interpolate_mul]
    exact quad_interpolate_integral
      (any_physical_field_slice_integrable K u hsu hcu X i)
      (any_physical_field_slice_integrable K v hsv hcv X i)
      (any_physical_field_slice_integrable K _ (cc 1) (cp 1) X i)
      (any_physical_field_slice_integrable K _ (cc (-1)) (cp (-1)) X i) t
  unfold originalPhysicalForm
  rw [coreKinetic_interpolate K u v hsu hsv hcu hcv X t,coreNumber_interpolate K u v hsu hsv hcu hcv X t,
      jointFockMass_interpolate K u v hsu hsv hcu hcv X t]
  simp_rw [hF,quad_interpolate_sum,quad_interpolate_mul]
  unfold quadInterpolate
  ring

theorem integrated_original_interpolate (K:ℕ)(u v:∀ n,(ι→PhysSpace)×Sector n→E)
    (hsu:∀ n≤K,ContDiff ℝ 1 (u n))(hsv:∀ n≤K,ContDiff ℝ 1 (v n))
    (hcu:∀ n≤K,HasCompactSupport (u n))(hcv:∀ n≤K,HasCompactSupport (v n))(α t:ℝ):
    integratedOriginalForm K (fockLinearCombine u v t) α=quadInterpolate
      (integratedOriginalForm K u α) (integratedOriginalForm K v α)
      (integratedOriginalForm K (fockLinearCombine u v 1) α)
      (integratedOriginalForm K (fockLinearCombine u v (-1)) α) t := by
  unfold integratedOriginalForm
  simp_rw [physical_original_interpolate_pointwise K u v hsu hsv hcu hcv _ α t]
  exact quad_interpolate_integral
    (any_original_physical_integrable K u hsu hcu α)
    (any_original_physical_integrable K v hsv hcv α)
    (any_original_physical_integrable K _ (fun n hn=>(hsu n hn).add ((hsv n hn).const_smul 1))
      (fun n hn=>(hcu n hn).add (hcv n hn).smul_left) α)
    (any_original_physical_integrable K _ (fun n hn=>(hsu n hn).add ((hsv n hn).const_smul (-1)))
      (fun n hn=>(hcu n hn).add (hcv n hn).smul_left) α) t

theorem integrated_mass_interpolate (K:ℕ)(u v:∀ n,(ι→PhysSpace)×Sector n→E)
    (hsu:∀ n≤K,ContDiff ℝ 1 (u n))(hsv:∀ n≤K,ContDiff ℝ 1 (v n))
    (hcu:∀ n≤K,HasCompactSupport (u n))(hcv:∀ n≤K,HasCompactSupport (v n))(t:ℝ):
    integratedCoreMass K (fockLinearCombine u v t)=quadInterpolate
      (integratedCoreMass K u) (integratedCoreMass K v)
      (integratedCoreMass K (fockLinearCombine u v 1))
      (integratedCoreMass K (fockLinearCombine u v (-1))) t := by
  unfold integratedCoreMass
  simp_rw [jointFockMass_interpolate K u v hsu hsv hcu hcv _ t]
  exact quad_interpolate_integral
    (any_core_mass_integrable K u hsu hcu)
    (any_core_mass_integrable K v hsv hcv)
    (any_core_mass_integrable K _ (fun n hn=>(hsu n hn).add ((hsv n hn).const_smul 1))
      (fun n hn=>(hcu n hn).add (hcv n hn).smul_left))
    (any_core_mass_integrable K _ (fun n hn=>(hsu n hn).add ((hsv n hn).const_smul (-1)))
      (fun n hn=>(hcu n hn).add (hcv n hn).smul_left)) t

def shiftedCorePhysicalForm (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)(α:ℝ):ℝ:=
  integratedOriginalForm K ψ α+(actualInteractionMassBound α (1/2) (Fintype.card ι)+1)*integratedCoreMass K ψ

theorem shifted_core_interpolate (K:ℕ)(u v:∀ n,(ι→PhysSpace)×Sector n→E)
    (hsu:∀ n≤K,ContDiff ℝ 1 (u n))(hsv:∀ n≤K,ContDiff ℝ 1 (v n))
    (hcu:∀ n≤K,HasCompactSupport (u n))(hcv:∀ n≤K,HasCompactSupport (v n))(α t:ℝ):
    shiftedCorePhysicalForm K (fockLinearCombine u v t) α=quadInterpolate
      (shiftedCorePhysicalForm K u α) (shiftedCorePhysicalForm K v α)
      (shiftedCorePhysicalForm K (fockLinearCombine u v 1) α)
      (shiftedCorePhysicalForm K (fockLinearCombine u v (-1)) α) t := by
  unfold shiftedCorePhysicalForm
  rw [integrated_original_interpolate K u v hsu hsv hcu hcv α t,integrated_mass_interpolate K u v hsu hsv hcu hcv t]
  unfold quadInterpolate;ring

end NeutralFrohlichFock
