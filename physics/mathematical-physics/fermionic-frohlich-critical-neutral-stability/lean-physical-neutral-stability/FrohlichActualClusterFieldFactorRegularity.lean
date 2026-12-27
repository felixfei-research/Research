import FrohlichActualClusterFieldSupport
/-! Both actual marginal field factors are smooth compact functions
of electronic positions and the inserted phonon position. -/
noncomputable section
set_option maxHeartbeats 1400000
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]{q a b:ℕ}
local instance (I:Type*)[Fintype I][DecidableEq I](q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor I q):=InnerProductSpace.rclikeToReal ℂ _

def leftElectronFactor (u:(ι→PhysSpace)×PhysSpace→ℝ)(v:(κ→PhysSpace)→ℝ)(z:PhysSpace)
    (p:((ι⊕κ)→PhysSpace)×PhysSpace):ℝ:=
  u (p.1∘Sum.inl,p.2)*v (fun j=>p.1 (Sum.inr j)-z)

def rightElectronFactor (u:(ι→PhysSpace)→ℝ)(v:(κ→PhysSpace)×PhysSpace→ℝ)(z:PhysSpace)
    (p:((ι⊕κ)→PhysSpace)×PhysSpace):ℝ:=
  u (p.1∘Sum.inl)*v ((fun j=>p.1 (Sum.inr j)-z),p.2-z)

theorem left_electron_factor_regular (u:(ι→PhysSpace)×PhysSpace→ℝ)(v:(κ→PhysSpace)→ℝ)(z:PhysSpace)
    (hu:ContDiff ℝ 1 u)(hc:HasCompactSupport u)(hv:ContDiff ℝ 1 v)(hd:HasCompactSupport v):
    ContDiff ℝ 1 (leftElectronFactor u v z)∧HasCompactSupport (leftElectronFactor u v z):=by
  have hL:ContDiff ℝ 1 (fun p:((ι⊕κ)→PhysSpace)×PhysSpace=>(p.1∘Sum.inl,p.2)):=
    (contDiff_pi.mpr (fun i=>((contDiff_apply ℝ PhysSpace (Sum.inl i)).comp contDiff_fst))).prodMk contDiff_snd
  have hR:ContDiff ℝ 1 (fun p:((ι⊕κ)→PhysSpace)×PhysSpace=>fun j:κ=>p.1 (Sum.inr j)-z):=
    contDiff_pi.mpr (fun j=>((contDiff_apply ℝ PhysSpace (Sum.inr j)).comp contDiff_fst).sub contDiff_const)
  refine ⟨(hu.comp hL).mul (hv.comp hR),?_⟩
  obtain ⟨R,hR0⟩:=hc.isCompact.isBounded.subset_closedBall (0:(ι→PhysSpace)×PhysSpace)
  obtain ⟨S,hS0⟩:=hd.isCompact.isBounded.subset_closedBall (0:κ→PhysSpace)
  let C:=max 0 R+max 0 S+‖z‖
  have hC:0≤C:=by unfold C;positivity
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 C)
  intro p hp
  have h1:(p.1∘Sum.inl,p.2)∈Function.support u:=by intro h;exact hp (by simp [leftElectronFactor,h])
  have h2:(fun j:κ=>p.1 (Sum.inr j)-z)∈Function.support v:=by intro h;exact hp (by simp [leftElectronFactor,h])
  have L:=hR0 (subset_tsupport _ h1)
  have Rt:=hS0 (subset_tsupport _ h2)
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff] at L
  rw [mem_closedBall,dist_zero_right] at Rt
  rw [mem_closedBall,dist_zero_right,Prod.norm_def]
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg hC).mpr
    intro i
    cases i with
    | inl i=>
      have H:‖p.1 (Sum.inl i)‖≤R:=(norm_le_pi_norm (p.1∘Sum.inl) i).trans L.1
      dsimp [C];linarith [le_max_right (0:ℝ) R,le_max_left (0:ℝ) S,norm_nonneg z]
    | inr j=>
      have H:‖p.1 (Sum.inr j)-z‖≤S:=(norm_le_pi_norm (fun j:κ=>p.1 (Sum.inr j)-z) j).trans Rt
      have H':‖p.1 (Sum.inr j)‖≤‖p.1 (Sum.inr j)-z‖+‖z‖:=by simpa using norm_add_le (p.1 (Sum.inr j)-z) z
      dsimp [C];linarith [le_max_left (0:ℝ) R,le_max_right (0:ℝ) S]
  · dsimp [C];linarith [L.2,le_max_right (0:ℝ) R,le_max_left (0:ℝ) S,norm_nonneg z]

theorem right_electron_factor_regular (u:(ι→PhysSpace)→ℝ)(v:(κ→PhysSpace)×PhysSpace→ℝ)(z:PhysSpace)
    (hu:ContDiff ℝ 1 u)(hc:HasCompactSupport u)(hv:ContDiff ℝ 1 v)(hd:HasCompactSupport v):
    ContDiff ℝ 1 (rightElectronFactor u v z)∧HasCompactSupport (rightElectronFactor u v z):=by
  have hL:ContDiff ℝ 1 (fun p:((ι⊕κ)→PhysSpace)×PhysSpace=>p.1∘Sum.inl):=
    contDiff_pi.mpr (fun i=>((contDiff_apply ℝ PhysSpace (Sum.inl i)).comp contDiff_fst))
  have hR:ContDiff ℝ 1 (fun p:((ι⊕κ)→PhysSpace)×PhysSpace=>((fun j:κ=>p.1 (Sum.inr j)-z),p.2-z)):=
    (contDiff_pi.mpr (fun j=>((contDiff_apply ℝ PhysSpace (Sum.inr j)).comp contDiff_fst).sub contDiff_const)).prodMk (contDiff_snd.sub contDiff_const)
  refine ⟨(hu.comp hL).mul (hv.comp hR),?_⟩
  obtain ⟨R,hR0⟩:=hc.isCompact.isBounded.subset_closedBall (0:ι→PhysSpace)
  obtain ⟨S,hS0⟩:=hd.isCompact.isBounded.subset_closedBall (0:(κ→PhysSpace)×PhysSpace)
  let C:=max 0 R+max 0 S+‖z‖
  have hC:0≤C:=by unfold C;positivity
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 C)
  intro p hp
  have h1:p.1∘Sum.inl∈Function.support u:=by intro h;exact hp (by simp [rightElectronFactor,h])
  have h2:((fun j:κ=>p.1 (Sum.inr j)-z),p.2-z)∈Function.support v:=by intro h;exact hp (by simp [rightElectronFactor,h])
  have L:=hR0 (subset_tsupport _ h1)
  have Rt:=hS0 (subset_tsupport _ h2)
  rw [mem_closedBall,dist_zero_right] at L
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff] at Rt
  rw [mem_closedBall,dist_zero_right,Prod.norm_def]
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg hC).mpr
    intro i
    cases i with
    | inl i=>
      have H:‖p.1 (Sum.inl i)‖≤R:=(norm_le_pi_norm (p.1∘Sum.inl) i).trans L
      dsimp [C];linarith [le_max_right (0:ℝ) R,le_max_left (0:ℝ) S,norm_nonneg z]
    | inr j=>
      have H:‖p.1 (Sum.inr j)-z‖≤S:=(norm_le_pi_norm (fun j:κ=>p.1 (Sum.inr j)-z) j).trans Rt.1
      have H':‖p.1 (Sum.inr j)‖≤‖p.1 (Sum.inr j)-z‖+‖z‖:=by simpa using norm_add_le (p.1 (Sum.inr j)-z) z
      dsimp [C];linarith [le_max_left (0:ℝ) R,le_max_right (0:ℝ) S]
  · have H:‖p.2‖≤‖p.2-z‖+‖z‖:=by simpa using norm_add_le (p.2-z) z
    dsimp [C];linarith [Rt.2,le_max_left (0:ℝ) R,le_max_right (0:ℝ) S]

theorem cluster_left_phonon_factor_regular (F:PhysicalSectorTest ι q a)(V:PhysicalSectorTest ι q (a+1))
    (G:PhysicalSectorTest κ q b)(z:PhysSpace):
    ContDiff ℝ 1 (fun p:((ι⊕κ)→PhysSpace)×PhysSpace=>clusterLeftPhononFactor F V G z p.1 p.2)∧
      HasCompactSupport (fun p:((ι⊕κ)→PhysSpace)×PhysSpace=>clusterLeftPhononFactor F V G z p.1 p.2):=by
  have hD:=actual_sector_joint_density_C1 F.value V.value F.smooth V.smooth V.compact
  have hM:=actual_sector_mass_C1 G.value G.smooth G.compact
  exact left_electron_factor_regular _ _ z hD.1 hD.2.1 hM.1 hM.2.1

theorem cluster_right_phonon_factor_regular (F:PhysicalSectorTest ι q a)
    (G:PhysicalSectorTest κ q b)(V:PhysicalSectorTest κ q (b+1))(z:PhysSpace):
    ContDiff ℝ 1 (fun p:((ι⊕κ)→PhysSpace)×PhysSpace=>clusterRightPhononFactor F G V z p.1 p.2)∧
      HasCompactSupport (fun p:((ι⊕κ)→PhysSpace)×PhysSpace=>clusterRightPhononFactor F G V z p.1 p.2):=by
  have hD:=actual_sector_joint_density_C1 G.value V.value G.smooth V.smooth V.compact
  have hM:=actual_sector_mass_C1 F.value F.smooth F.compact
  exact right_electron_factor_regular _ _ z hM.1 hM.2.1 hD.1 hD.2.1

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.cluster_left_phonon_factor_regular
#print axioms NeutralFrohlichFock.cluster_right_phonon_factor_regular
