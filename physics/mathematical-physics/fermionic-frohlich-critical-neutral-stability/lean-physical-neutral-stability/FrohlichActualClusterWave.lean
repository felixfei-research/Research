import FrohlichActualVacuumCore
/-! Literal separated-cluster product on the original position-spin
coordinates. Both symmetrizations act on actual particle labels;
the electronic sign acts simultaneously on positions and spins. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower LondonOperator NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]
variable {q a b:ℕ}
local instance (q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor ι q):=InnerProductSpace.rclikeToReal ℂ _
local instance (q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor κ q):=InnerProductSpace.rclikeToReal ℂ _
local instance (q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor (ι⊕κ) q):=InnerProductSpace.rclikeToReal ℂ _

def clusterSign {I:Type*}[Fintype I][DecidableEq I](π:Equiv.Perm I):ℂ:=
  ((Equiv.Perm.sign π:ℤˣ):ℤ)

theorem cluster_sign_mul {I:Type*}[Fintype I][DecidableEq I](π σ:Equiv.Perm I):
    clusterSign (π*σ)=clusterSign π*clusterSign σ:=by
  simp [clusterSign]

theorem cluster_sign_swap {I:Type*}[Fintype I][DecidableEq I](i j:I)(h:i≠j):
    clusterSign (Equiv.swap i j)=(-1:ℂ):=by simp [clusterSign,Equiv.Perm.sign_swap h]

theorem actual_fermion_all_perm {I:Type*}[Fintype I][DecidableEq I]{n q:ℕ}
    (F:PhysicalJointSpace I n→ComplexSpinTensor I q)(hF:ComplexFermionic F)
    (X:I→PhysSpace)(t:Sector n)(s:I→Fin q)(π:Equiv.Perm I):
    F (X∘π,t) (s∘π)=clusterSign π*F (X,t) s:=by
  induction π using Equiv.Perm.swap_induction_on' with
  | one => simp [clusterSign]
  | mul_swap π i j hij hπ =>
    have H:=hF (X∘π) t (s∘π) i j hij
    change F (X∘(π*Equiv.swap i j),t) (s∘(π*Equiv.swap i j))=-F (X∘π,t) (s∘π) at H
    rw [H,hπ,cluster_sign_mul,cluster_sign_swap i j hij]
    ring

def clusterLeftPoint (p:PhysicalJointSpace (ι⊕κ) (a+b)):PhysicalJointSpace ι a:=
  (p.1∘Sum.inl,p.2∘Fin.castAdd b)

def clusterRightPoint (z:PhysSpace)(p:PhysicalJointSpace (ι⊕κ) (a+b)):PhysicalJointSpace κ b:=
  (fun j=>p.1 (Sum.inr j)-z,fun j=>p.2 (Fin.natAdd a j)-z)

def actualClusterLabeled (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (p:PhysicalJointSpace (ι⊕κ) (a+b))(s:(ι⊕κ)→Fin q):ℂ:=
  F.value (clusterLeftPoint p) (s∘Sum.inl)*G.value (clusterRightPoint z p) (s∘Sum.inr)

theorem cluster_left_smooth:
    ContDiff ℝ 1 (clusterLeftPoint (ι:=ι) (κ:=κ) (a:=a) (b:=b)):=by
  apply ContDiff.prodMk
  · exact contDiff_pi.mpr (fun i=>((contDiff_apply ℝ PhysSpace (Sum.inl i)).comp contDiff_fst))
  · exact contDiff_pi.mpr (fun i=>((contDiff_apply ℝ PhysSpace (Fin.castAdd b i)).comp contDiff_snd))

theorem cluster_right_smooth (z:PhysSpace):
    ContDiff ℝ 1 (clusterRightPoint (ι:=ι) (κ:=κ) (a:=a) (b:=b) z):=by
  apply ContDiff.prodMk
  · exact contDiff_pi.mpr (fun j=>((contDiff_apply ℝ PhysSpace (Sum.inr j)).comp contDiff_fst).sub contDiff_const)
  · exact contDiff_pi.mpr (fun j=>((contDiff_apply ℝ PhysSpace (Fin.natAdd a j)).comp contDiff_snd).sub contDiff_const)

theorem actual_cluster_labeled_smooth (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (s:(ι⊕κ)→Fin q):
    ContDiff ℝ 1 (fun p=>actualClusterLabeled F G z p s):=by
  unfold actualClusterLabeled
  apply ContDiff.mul
  · exact ((EuclideanSpace.proj (s∘Sum.inl)).restrictScalars ℝ).contDiff.comp (F.smooth.comp (cluster_left_smooth (ι:=ι) (κ:=κ) (a:=a) (b:=b)))
  · exact ((EuclideanSpace.proj (s∘Sum.inr)).restrictScalars ℝ).contDiff.comp (G.smooth.comp (cluster_right_smooth (ι:=ι) (κ:=κ) (a:=a) (b:=b) z))

def actualClusterWave (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace):
    PhysicalJointSpace (ι⊕κ) (a+b)→ComplexSpinTensor (ι⊕κ) q:=
  fun p=>WithLp.toLp 2 (fun s=>
    ∑π:Equiv.Perm (ι⊕κ),∑τ:Equiv.Perm (Fin (a+b)),
      clusterSign π * actualClusterLabeled F G z (physicalJointPerm π τ p) (s∘π))

theorem actual_cluster_wave_apply (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (p:PhysicalJointSpace (ι⊕κ) (a+b))(s:(ι⊕κ)→Fin q):
    actualClusterWave F G z p s=
    ∑π:Equiv.Perm (ι⊕κ),∑τ:Equiv.Perm (Fin (a+b)),
      clusterSign π * actualClusterLabeled F G z (physicalJointPerm π τ p) (s∘π):=rfl

theorem cluster_joint_perm_smooth (π:Equiv.Perm (ι⊕κ))(τ:Equiv.Perm (Fin (a+b))):
    ContDiff ℝ 1 (physicalJointPerm π τ):=by
  apply ContDiff.prodMk
  · exact contDiff_pi.mpr (fun i=>((contDiff_apply ℝ PhysSpace (π i)).comp contDiff_fst))
  · exact contDiff_pi.mpr (fun i=>((contDiff_apply ℝ PhysSpace (τ i)).comp contDiff_snd))

theorem actual_cluster_wave_smooth (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace):
    ContDiff ℝ 1 (actualClusterWave F G z):=by
  apply contDiff_piLp' (p:=2)
  intro s
  simp only [actual_cluster_wave_apply]
  apply ContDiff.sum
  intro π _
  apply ContDiff.sum
  intro τ _
  exact contDiff_const.mul ((actual_cluster_labeled_smooth F G z (s∘π)).comp (cluster_joint_perm_smooth π τ))

theorem actual_cluster_wave_fermionic (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace):
    ComplexFermionic (actualClusterWave F G z):=by
  intro X t s i j hij
  simp only [actual_cluster_wave_apply]
  let e:Equiv.Perm (ι⊕κ):=Equiv.swap i j
  have hs:clusterSign e=-1:=cluster_sign_swap i j hij
  let f:Equiv.Perm (ι⊕κ)→ℂ:=fun π=>∑τ:Equiv.Perm (Fin (a+b)),
      clusterSign π*actualClusterLabeled F G z (physicalJointPerm π τ (X,t)) (s∘π)
  have H:∑π:Equiv.Perm (ι⊕κ),∑τ:Equiv.Perm (Fin (a+b)),
      clusterSign π*actualClusterLabeled F G z (physicalJointPerm π τ (X∘e,t)) ((s∘e)∘π)
      =∑π:Equiv.Perm (ι⊕κ),-f (e*π):=by
    apply Finset.sum_congr rfl
    intro π _
    unfold f
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro τ _
    rw [cluster_sign_mul,hs]
    change _ = -((-1:ℂ)*clusterSign π*actualClusterLabeled F G z (physicalJointPerm (e*π) τ (X,t)) (s∘(e*π)))
    have hP:physicalJointPerm π τ (X∘e,t)=physicalJointPerm (e*π) τ (X,t):=rfl
    have hS:(s∘e)∘π=s∘(e*π):=rfl
    rw [hP,hS]
    ring
  change _ = -(∑π,f π)
  rw [H,Finset.sum_neg_distrib]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft e) f

theorem actual_cluster_wave_bosonic (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)(X:(ι⊕κ)→PhysSpace):
    Bosonic (fun t=>actualClusterWave F G z (X,t)):=by
  intro e t
  ext s
  simp only [actual_cluster_wave_apply]
  apply Finset.sum_congr rfl
  intro π _
  let f:Equiv.Perm (Fin (a+b))→ℂ:=fun τ=>clusterSign π*
    actualClusterLabeled F G z (physicalJointPerm π τ (X,t)) (s∘π)
  change (∑τ:Equiv.Perm (Fin (a+b)),f (e*τ))=∑τ,f τ
  exact Equiv.sum_comp (Equiv.mulLeft e) f

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_fermion_all_perm
#print axioms NeutralFrohlichFock.actual_cluster_wave_smooth
#print axioms NeutralFrohlichFock.actual_cluster_wave_fermionic
#print axioms NeutralFrohlichFock.actual_cluster_wave_bosonic
