import LiebActualPhysicalFillerSupport
import Mathlib.LinearAlgebra.Vandermonde

/-! Literal particle permutation law of the actual normalized
Harriman determinant, the genuine Vandermonde chamber sign, and
the complete countable scalar signed filler. The unsigned
square-root filler is genuinely symmetric; its signed counterpart
is alternating for every finite particle permutation. -/
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal BigOperators
namespace LiebFiniteSpinSewing
variable {N d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)

def actualRealPermutationSign (σ : Equiv.Perm (Fin (N+1))) : ℝ :=
  ((Equiv.Perm.sign σ : ℤˣ):ℤ)

theorem actual_real_permutation_sign_cases (σ : Equiv.Perm (Fin (N+1))) :
    actualRealPermutationSign σ=1 ∨ actualRealPermutationSign σ= -1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h
  · left; simp [actualRealPermutationSign,h]
  · right; simp [actualRealPermutationSign,h]

theorem actual_real_permutation_sign_sq (σ : Equiv.Perm (Fin (N+1))) :
    (actualRealPermutationSign σ)^2=1 := by
  rcases actual_real_permutation_sign_cases σ with h|h <;> norm_num [h]

theorem actual_cartesian_Harriman_permute (a : ℝ→ℝ) (m : ℝ) (f : E→ℝ)
    (σ : Equiv.Perm (Fin (N+1))) (x : X) :
    actualCartesianNormalizedHarriman a m N f (fun i=>x (σ i))=
      (actualRealPermutationSign σ:ℂ)*actualCartesianNormalizedHarriman a m N f x := by
  unfold actualCartesianNormalizedHarriman rawSlater
  let A : Matrix (Fin (N+1)) (Fin (N+1)) ℂ :=
    Matrix.of (fun k j=>actualCartesianHarrimanOrbital a m (N+1) f k (x j))
  have he : (Matrix.of (fun k j=>actualCartesianHarrimanOrbital a m (N+1) f k (x (σ j))) : Matrix (Fin (N+1)) (Fin (N+1)) ℂ)=
      A.submatrix id σ := rfl
  rw [he,Matrix.det_permute']
  change harrimanSlaterScale m N*((((Equiv.Perm.sign σ : ℤˣ):ℤ):ℂ)*A.det)=
    (actualRealPermutationSign σ:ℂ)*(harrimanSlaterScale m N*A.det)
  unfold actualRealPermutationSign
  push_cast
  ring

theorem actual_cartesian_Harriman_real_permute (a : ℝ→ℝ) (m : ℝ) (f : E→ℝ)
    (σ : Equiv.Perm (Fin (N+1))) (x : X) :
    (actualCartesianNormalizedHarriman a m N f (fun i=>x (σ i))).re=
      actualRealPermutationSign σ*(actualCartesianNormalizedHarriman a m N f x).re := by
  rw [actual_cartesian_Harriman_permute,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem actual_particle_wall_product_vandermonde (x : X) :
    (∏ p∈actualOrderedParticleWalls N,actualParticleWall p.1 p.2 x)=
      (Matrix.vandermonde (fun i : Fin (N+1)=>x i 0)).det := by
  rw [Matrix.det_vandermonde]
  let A : Finset (Σ i : Fin (N+1),Fin (N+1)) := Finset.univ.sigma Finset.Ioi
  have hProd := Finset.prod_sigma (Finset.univ : Finset (Fin (N+1))) Finset.Ioi
    (fun p : Σ i : Fin (N+1), Fin (N+1)=>x p.2 0-x p.1 0)
  rw [←hProd]
  apply Finset.prod_bij (fun p _=>⟨p.1,p.2⟩)
  · intro p hp
    simp [actualOrderedParticleWalls] at hp
    simp [hp]
  · intro p hp q hq he
    cases p
    cases q
    cases he
    rfl
  · intro p hp
    have hh : p.1<p.2 := Finset.mem_Ioi.mp (Finset.mem_sigma.mp hp).2
    refine ⟨(p.1,p.2),?_,?_⟩
    · simp [actualOrderedParticleWalls,hh]
    · cases p; rfl
  · intro p hp
    rfl

theorem actual_particle_chamber_sign_permute (σ : Equiv.Perm (Fin (N+1))) (x : X) :
    actualParticleChamberSign N d (fun i=>x (σ i))=
      actualRealPermutationSign σ*actualParticleChamberSign N d x := by
  unfold actualParticleChamberSign
  rw [actual_particle_wall_product_vandermonde,actual_particle_wall_product_vandermonde]
  let A := Matrix.vandermonde (fun i : Fin (N+1)=>x i 0)
  have he : Matrix.vandermonde (fun i : Fin (N+1)=>x (σ i) 0)=A.submatrix σ id := rfl
  rw [he,Matrix.det_permute]
  change literalWallSign (actualRealPermutationSign σ*A.det)=actualRealPermutationSign σ*literalWallSign A.det
  rcases actual_real_permutation_sign_cases σ with h|h
  · rw [h,one_mul,one_mul]
  · rw [h]
    simp [literalWallSign,abs_neg,neg_div]

theorem actual_countable_Harriman_root_symmetric (H : ℕ→Option (ActualHarrimanPhysicalInput d))
    (σ : Equiv.Perm (Fin (N+1))) (x : X) :
    actualCountableRoot (fun k=>(actualHarrimanPhysicalConfigOption N (H k)).value) (fun i=>x (σ i))=
      actualCountableRoot (fun k=>(actualHarrimanPhysicalConfigOption N (H k)).value) x := by
  have h (k : ℕ) :
      ((actualHarrimanPhysicalConfigOption N (H k)).value (fun i=>x (σ i)))^2=
      ((actualHarrimanPhysicalConfigOption N (H k)).value x)^2 := by
    cases hk:H k with
    | none => rfl
    | some A =>
      change ((actualCartesianNormalizedHarriman A.a A.m N A.f (fun i=>x (σ i))).re)^2=
        ((actualCartesianNormalizedHarriman A.a A.m N A.f x).re)^2
      rw [actual_cartesian_Harriman_real_permute,mul_pow,actual_real_permutation_sign_sq,one_mul]
  simp_rw [actualCountableRoot,h]

theorem actual_countable_Harriman_signed_filler_alternating (H : ℕ→Option (ActualHarrimanPhysicalInput d))
    (σ : Equiv.Perm (Fin (N+1))) (x : X) :
    let V (x : X) := actualParticleChamberSign N d x*
      actualCountableRoot (fun k=>(actualHarrimanPhysicalConfigOption N (H k)).value) x
    V (fun i=>x (σ i))=actualRealPermutationSign σ*V x := by
  dsimp only
  rw [actual_particle_chamber_sign_permute,actual_countable_Harriman_root_symmetric,mul_assoc]

#print axioms actual_real_permutation_sign_sq
#print axioms actual_cartesian_Harriman_permute
#print axioms actual_cartesian_Harriman_real_permute
#print axioms actual_particle_wall_product_vandermonde
#print axioms actual_particle_chamber_sign_permute
#print axioms actual_countable_Harriman_root_symmetric
#print axioms actual_countable_Harriman_signed_filler_alternating
end LiebFiniteSpinSewing
