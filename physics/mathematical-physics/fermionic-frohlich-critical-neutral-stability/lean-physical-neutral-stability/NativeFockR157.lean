import NativeFockR156

noncomputable section
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
local instance (q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor ι q):=InnerProductSpace.rclikeToReal ℂ _
local instance (n:ℕ):Measure.IsAddHaarMeasure (physicalSectorMeasure ι n):=physical_sector_measure_haar n
local instance (n:ℕ):(physicalSectorMeasure ι n).Regular:=physical_sector_measure_regular n

def physicalJointPermEquiv {n:ℕ}(π:Equiv.Perm ι)(τ:Equiv.Perm (Fin n)):
    PhysicalJointSpace ι n≃ᵐPhysicalJointSpace ι n:=
  (MeasurableEquiv.piCongrLeft (fun _:ι=>PhysSpace) π.symm).prodCongr
    (MeasurableEquiv.piCongrLeft (fun _:Fin n=>PhysSpace) τ.symm)

theorem physical_joint_perm_equiv_apply {n:ℕ}(π:Equiv.Perm ι)(τ:Equiv.Perm (Fin n))(x:PhysicalJointSpace ι n):
    physicalJointPermEquiv π τ x=physicalJointPerm π τ x:=by
  apply Prod.ext
  · funext i
    change (MeasurableEquiv.piCongrLeft (fun _:ι=>PhysSpace) π.symm x.1) i=x.1 (π i)
    simpa using MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _:ι=>PhysSpace) π.symm x.1 (π i)
  · funext j
    change (MeasurableEquiv.piCongrLeft (fun _:Fin n=>PhysSpace) τ.symm x.2) j=x.2 (τ j)
    simpa using MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _:Fin n=>PhysSpace) τ.symm x.2 (τ j)

theorem physical_joint_perm_preserving {n:ℕ}(π:Equiv.Perm ι)(τ:Equiv.Perm (Fin n)):
    MeasurePreserving (physicalJointPermEquiv π τ) (physicalSectorMeasure ι n) (physicalSectorMeasure ι n):=by
  unfold physicalSectorMeasure ν physicalJointPermEquiv
  rw [particleVolume_eq_volume,particleVolume_eq_volume]
  exact (volume_measurePreserving_piCongrLeft (fun _:ι=>PhysSpace) π.symm).prod
    (volume_measurePreserving_piCongrLeft (fun _:Fin n=>PhysSpace) τ.symm)

theorem physical_joint_perm_sub {n:ℕ}(π:Equiv.Perm ι)(τ:Equiv.Perm (Fin n))(x y:PhysicalJointSpace ι n):
    physicalJointPerm π τ x-physicalJointPerm π τ y=physicalJointPerm π τ (x-y):=rfl

def physicalAEFermionic {q n:ℕ}(g:PhysicalSectorL2 ι q n):Prop:=
  ∀ i j:ι,i≠j→∀s:ι→Fin q,∀ᵐ x ∂physicalSectorMeasure ι n,
    g (physicalJointPerm (Equiv.swap i j) 1 x) (s∘Equiv.swap i j)= -g x s

def physicalAEBosonic {q n:ℕ}(g:PhysicalSectorL2 ι q n):Prop:=
  ∀ τ:Equiv.Perm (Fin n),∀s:ι→Fin q,∀ᵐ x ∂physicalSectorMeasure ι n,
    g (physicalJointPerm 1 τ x) s=g x s

theorem physical_spin_component_memLp {q n:ℕ}(g:PhysicalSectorL2 ι q n)(s:ι→Fin q):
    MemLp (fun x:PhysicalJointSpace ι n=>g x s) 2 (physicalSectorMeasure ι n):=by
  let L := (EuclideanSpace.proj s : ComplexSpinTensor ι q→L[ℂ]ℂ).restrictScalars ℝ
  exact L.comp_memLp g

def physicalSmoothedWave {q n:ℕ}(g:PhysicalSectorL2 ι q n)(α φ:PhysicalJointSpace ι n→ℝ)
    (x:PhysicalJointSpace ι n):ComplexSpinTensor ι q:=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _:ι→Fin q=>ℂ)).symm
    (londonSmoothSpinWave (physicalSectorMeasure ι n) α φ (fun y s=>g y s) x)

theorem physical_smoothed_wave_apply {q n:ℕ}(g:PhysicalSectorL2 ι q n)(α φ:PhysicalJointSpace ι n→ℝ)
    (x:PhysicalJointSpace ι n)(s:ι→Fin q):
    physicalSmoothedWave g α φ x s=∫y,(φ (x-y)*α y)•g y s ∂physicalSectorMeasure ι n:=rfl

theorem physical_smooth_fermion {q n:ℕ}(g:PhysicalSectorL2 ι q n)(hA:physicalAEFermionic g)
    (α φ:PhysicalJointSpace ι n→ℝ)
    (hα:∀π τ x,α (physicalJointPerm π τ x)=α x)
    (hφ:∀π τ x,φ (physicalJointPerm π τ x)=φ x):
    ComplexFermionic (physicalSmoothedWave g α φ) :=by
  intro X t s i j hij
  let π:=Equiv.swap i j
  let e:=physicalJointPermEquiv π (1:Equiv.Perm (Fin n))
  let x:PhysicalJointSpace ι n:=(X,t)
  have H:physicalJointPerm π 1 x=(X∘Equiv.swap i j,t):=by rfl
  rw [←H,physical_smoothed_wave_apply,physical_smoothed_wave_apply,←integral_neg]
  -- substitute the true physical electronic exchange in the joint integral.
  rw [←(physical_joint_perm_preserving π (1:Equiv.Perm (Fin n))).integral_comp']
  apply integral_congr_ae
  filter_upwards [hA i j hij s] with y hy
  rw [physical_joint_perm_equiv_apply,physical_joint_perm_sub,hφ,hα,hy,smul_neg]

theorem physical_smooth_boson {q n:ℕ}(g:PhysicalSectorL2 ι q n)(hB:physicalAEBosonic g)
    (α φ:PhysicalJointSpace ι n→ℝ)
    (hα:∀π τ x,α (physicalJointPerm π τ x)=α x)
    (hφ:∀π τ x,φ (physicalJointPerm π τ x)=φ x)(X:ι→PhysSpace):
    Bosonic (fun z=>physicalSmoothedWave g α φ (X,z)):=by
  intro τ z
  ext s
  let x:PhysicalJointSpace ι n:=(X,z)
  have H:physicalJointPerm (1:Equiv.Perm ι) τ x=(X,z∘τ):=by rfl
  change physicalSmoothedWave g α φ (X,z∘τ) s=physicalSmoothedWave g α φ (X,z) s
  rw [←H,physical_smoothed_wave_apply,physical_smoothed_wave_apply]
  rw [←(physical_joint_perm_preserving (1:Equiv.Perm ι) τ).integral_comp']
  apply integral_congr_ae
  filter_upwards [hB τ s] with y hy
  rw [physical_joint_perm_equiv_apply,physical_joint_perm_sub,hφ,hα,hy]

end NeutralFrohlichFock
