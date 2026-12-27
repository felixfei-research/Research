import FrohlichActualClusterRayleigh
/-! Arbitrary electron relabeling is an actual measure-preserving
coordinate and spin isometry, preserving compact physical tests. -/
noncomputable section
set_option maxHeartbeats 1400000
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {I J:Type*}[Fintype I][DecidableEq I][Fintype J][DecidableEq J]{q n:ℕ}

def labelSpinEquiv (e:I≃J)(q:ℕ):(I→Fin q)≃(J→Fin q) where
  toFun s:=s∘e.symm
  invFun s:=s∘e
  left_inv s:=by funext i;simp
  right_inv s:=by funext j;simp

def labelSpinIso (e:I≃J)(q:ℕ):ComplexSpinTensor I q≃ₗᵢ[ℂ]ComplexSpinTensor J q:=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (labelSpinEquiv e q)

theorem label_spin_iso_apply (e:I≃J)(x:ComplexSpinTensor I q)(s:J→Fin q):
    labelSpinIso e q x s=x (s∘e):=rfl

def labelElectronChart (e:I≃J):(J→PhysSpace)≃L[ℝ](I→PhysSpace):=
  ContinuousLinearEquiv.piCongrLeft ℝ (fun _:I=>PhysSpace) e.symm

theorem label_electron_chart_apply (e:I≃J)(x:J→PhysSpace)(i:I):
    labelElectronChart e x i=x (e i):=by
  change (Equiv.piCongrLeft (fun _:I=>PhysSpace) e.symm) x i=x (e i)
  simpa using MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _:I=>PhysSpace) e.symm x (e i)

def labelJointChart (e:I≃J)(n:ℕ):PhysicalJointSpace J n≃L[ℝ]PhysicalJointSpace I n:=
  (labelElectronChart e).prodCongr (ContinuousLinearEquiv.refl ℝ (Sector n))

theorem label_joint_chart_apply (e:I≃J)(p:PhysicalJointSpace J n):
    labelJointChart e n p=(p.1∘e,p.2):=by
  apply Prod.ext
  · funext i
    exact label_electron_chart_apply e p.1 i
  · rfl

def labelElectronMeasurable (e:I≃J):(J→PhysSpace)≃ᵐ(I→PhysSpace):=
  MeasurableEquiv.piCongrLeft (fun _:I=>PhysSpace) e.symm

def labelJointMeasurable (e:I≃J)(n:ℕ):PhysicalJointSpace J n≃ᵐPhysicalJointSpace I n:=
  (labelElectronMeasurable e).prodCongr (MeasurableEquiv.refl (Sector n))

theorem label_joint_measurable_apply (e:I≃J)(p:PhysicalJointSpace J n):
    labelJointMeasurable e n p=(p.1∘e,p.2):=by
  apply Prod.ext
  · funext i
    change (labelElectronMeasurable e) p.1 i=p.1 (e i)
    simpa [labelElectronMeasurable] using MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _:I=>PhysSpace) e.symm p.1 (e i)
  · rfl

theorem label_electron_measurable_preserving (e:I≃J):
    MeasurePreserving (labelElectronMeasurable e) (particleVolume J) (particleVolume I):=by
  simp only [particleVolume_eq_volume]
  exact volume_measurePreserving_piCongrLeft (fun _:I=>PhysSpace) e.symm

theorem label_joint_measurable_preserving (e:I≃J)(n:ℕ):
    MeasurePreserving (labelJointMeasurable e n) (physicalSectorMeasure J n) (physicalSectorMeasure I n):=
  (label_electron_measurable_preserving e).prod (MeasurePreserving.id (ν n))

theorem label_swap_comp {A:Type*}(e:I≃J)(X:J→A)(i j:J):
    (X∘Equiv.swap i j)∘e=(X∘e)∘Equiv.swap (e.symm i) (e.symm j):=by
  funext l
  by_cases hi:l=e.symm i
  · subst l;simp
  · by_cases hj:l=e.symm j
    · subst l;simp
    · have hi':e l≠i:=fun h=>hi (e.injective (by simpa using h))
      have hj':e l≠j:=fun h=>hj (e.injective (by simpa using h))
      simp [Equiv.swap_apply_def,hi,hj,hi',hj']

def relabelPhysicalValue (e:I≃J)(F:PhysicalSectorTest I q n):
    PhysicalJointSpace J n→ComplexSpinTensor J q:=
  fun p=>labelSpinIso e q (F.value (labelJointChart e n p))

theorem relabel_value_apply (e:I≃J)(F:PhysicalSectorTest I q n)(p:PhysicalJointSpace J n)(s:J→Fin q):
    relabelPhysicalValue e F p s=F.value (p.1∘e,p.2) (s∘e):=by
  unfold relabelPhysicalValue
  rw [label_spin_iso_apply,label_joint_chart_apply]

theorem relabel_value_smooth (e:I≃J)(F:PhysicalSectorTest I q n):
    ContDiff ℝ 1 (relabelPhysicalValue e F):=by
  let L:ComplexSpinTensor I q→L[ℝ]ComplexSpinTensor J q:=
    (labelSpinIso e q).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  change ContDiff ℝ 1 (L∘F.value∘labelJointChart e n)
  exact L.contDiff.comp (F.smooth.comp (labelJointChart e n).contDiff)

theorem relabel_value_compact (e:I≃J)(F:PhysicalSectorTest I q n):
    HasCompactSupport (relabelPhysicalValue e F):=by
  apply HasCompactSupport.of_support_subset_isCompact (F.compact.comp_homeomorph (labelJointChart e n).toHomeomorph).isCompact
  intro p hp
  apply subset_tsupport
  intro H
  exact hp (by simp [relabelPhysicalValue,show F.value (labelJointChart e n p)=0 from H])

def relabelPhysicalTest (e:I≃J)(F:PhysicalSectorTest I q n):PhysicalSectorTest J q n where
  value:=relabelPhysicalValue e F
  smooth:=relabel_value_smooth e F
  compact:=relabel_value_compact e F
  fermionic:=by
    intro X t s i j hij
    simp only [relabel_value_apply]
    rw [label_swap_comp e X i j,label_swap_comp e s i j]
    exact F.fermionic (X∘e) t (s∘e) (e.symm i) (e.symm j) (e.symm.injective.ne hij)
  bosonic:=by
    intro X τ t
    change relabelPhysicalValue e F (X,t∘τ)=relabelPhysicalValue e F (X,t)
    unfold relabelPhysicalValue
    simp_rw [label_joint_chart_apply]
    exact congrArg (labelSpinIso e q) (F.bosonic (X∘e) τ t)

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.relabel_value_compact
#print axioms NeutralFrohlichFock.relabelPhysicalTest
