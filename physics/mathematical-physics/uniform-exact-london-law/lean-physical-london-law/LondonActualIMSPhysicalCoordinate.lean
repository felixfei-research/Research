import LondonActualIMSDensity

namespace LondonLower
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {I J K:Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

abbrev IMSPosition (I K:Type*):=I→K→ℝ

def imsPhysicalLine (x:IMSPosition I K) (a:I)(k:K)(t:ℝ):IMSPosition I K:=
  Function.update x a (Function.update (x a) k t)

def imsParticleCutoffs (χ:J→(K→ℝ)→ℝ) (x:IMSPosition I K):I→J→ℝ:=
  fun a j=>χ j (x a)

def imsPhysicalCutoff (χ:J→(K→ℝ)→ℝ) (ν:I→J)(x:IMSPosition I K):ℝ:=
  imsProduct (imsParticleCutoffs χ x) ν

def imsPhysicalState (χ:J→(K→ℝ)→ℝ) (ν:I→J)(ψ:IMSPosition I K→H)(x:IMSPosition I K):H:=
  imsPhysicalCutoff χ ν x • ψ x

def imsCutoffSlope (χ:J→(K→ℝ)→ℝ) (x:IMSPosition I K):K→I→J→ℝ:=
  fun k a j=>deriv (fun t=>χ j (Function.update (x a) k t)) (x a k)

def imsWaveSlope (ψ:IMSPosition I K→H)(x:IMSPosition I K):I→K→H:=
  fun a k=>deriv (fun t=>ψ (imsPhysicalLine x a k t)) (x a k)

lemma actual_ims_physical_line_base (x:IMSPosition I K)(a:I)(k:K):
    imsPhysicalLine x a k (x a k)=x:=by
  simp [imsPhysicalLine]

lemma actual_ims_physical_cutoff_line (χ:J→(K→ℝ)→ℝ)(ν:I→J)(x:IMSPosition I K)(a:I)(k:K)(t:ℝ):
    imsPhysicalCutoff χ ν (imsPhysicalLine x a k t)=
      imsCoordinateLine (imsParticleCutoffs χ x)
        (fun j u=>χ j (Function.update (x a) k u)) a ν t:=by
  rw [actual_ims_coordinate_line_product]
  unfold imsPhysicalCutoff imsProduct imsPartial imsParticleCutoffs imsPhysicalLine
  apply Finset.prod_congr rfl
  intro i _
  by_cases h:i=a
  · subst i
    simp
  · simp [h]

theorem actual_ims_physical_cross (χ:J→(K→ℝ)→ℝ)(x:IMSPosition I K)
    (hPart:∀y:K→ℝ,∑ j,(χ j y)^2=1)
    (hDiff:∀a k j,DifferentiableAt ℝ (fun t=>χ j (Function.update (x a) k t)) (x a k)):
    ∀k a,∑ j,imsParticleCutoffs χ x a j*imsCutoffSlope χ x k a j=0:=by
  intro k a
  have h:=actual_ims_one_particle_cross (fun j t=>χ j (Function.update (x a) k t))
    (imsCutoffSlope χ x k a) (x a k)
    (fun j=>(hDiff a k j).hasDerivAt) (fun t=>hPart (Function.update (x a) k t))
  simpa [imsParticleCutoffs] using h

theorem actual_ims_physical_state_slope (χ:J→(K→ℝ)→ℝ)(ν:I→J)
    (ψ:IMSPosition I K→H)(x:IMSPosition I K)(a:I)(k:K)
    (hχ:∀j,DifferentiableAt ℝ (fun t=>χ j (Function.update (x a) k t)) (x a k))
    (hψ:DifferentiableAt ℝ (fun t=>ψ (imsPhysicalLine x a k t)) (x a k)):
    imsWaveSlope (imsPhysicalState χ ν ψ) x a k=
      imsProduct (imsParticleCutoffs χ x) ν • imsWaveSlope ψ x a k+
        imsPartial (imsParticleCutoffs χ x) (imsCutoffSlope χ x k) a ν • ψ x:=by
  have h:=actual_ims_localized_line_derivative (imsParticleCutoffs χ x)
    (imsCutoffSlope χ x k) (fun j t=>χ j (Function.update (x a) k t)) a ν (x a k)
    (fun j=>by simp [imsParticleCutoffs]) (fun j=>(hχ j).hasDerivAt)
    (fun t=>ψ (imsPhysicalLine x a k t)) (imsWaveSlope ψ x a k) hψ.hasDerivAt
  simp only [actual_ims_physical_line_base] at h
  have h1:(fun t=>imsPhysicalState χ ν ψ (imsPhysicalLine x a k t))=
    (fun t=>imsCoordinateLine (imsParticleCutoffs χ x)
      (fun j u=>χ j (Function.update (x a) k u)) a ν t • ψ (imsPhysicalLine x a k t)):=by
    funext t
    unfold imsPhysicalState
    rw [actual_ims_physical_cutoff_line]
  unfold imsWaveSlope
  rw [h1]
  exact h.deriv

#print axioms actual_ims_physical_line_base
#print axioms actual_ims_physical_cutoff_line
#print axioms actual_ims_physical_cross
#print axioms actual_ims_physical_state_slope
end
end LondonLower
