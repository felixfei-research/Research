import FrohlichActualClusterRemoteFieldBound
/-! Explicit separation decay of the actual original adjacent-cluster
remote vertex terms, with translation-independent L1 multipliers. -/
noncomputable section
set_option maxHeartbeats 1800000
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]{q a b:ℕ}
local instance (I:Type*)[Fintype I][DecidableEq I](q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor I q):=InnerProductSpace.rclikeToReal ℂ _

theorem cluster_mass_outside {I:Type*}[Fintype I][DecidableEq I]{n:ℕ}
    (F:PhysicalSectorTest I q n)(R:ℝ)(hF:∀p∈Function.support F.value,‖p‖≤R)
    (X:I→PhysSpace)(i:I)(hi:¬‖X i‖≤R):
    sectorEnergy (fun t=>F.value (X,t))=0:=by
  have H(t:Sector n):F.value (X,t)=0:=by
    by_contra H
    have h1 : ‖(X,t)‖≤R := hF (X,t) H
    rw [Prod.norm_def,max_le_iff] at h1
    exact hi ((norm_le_pi_norm X i).trans h1.1)
  simp [sectorEnergy,H]

theorem cluster_field_symmetry (x y:PhysSpace):physicalCoulombField x y=physicalCoulombField y x:=by
  unfold physicalCoulombField
  rw [norm_sub_rev y x]

theorem cluster_left_remote_bound (F:PhysicalSectorTest ι q a)(V:PhysicalSectorTest ι q (a+1))
    (G:PhysicalSectorTest κ q b)(z:PhysSpace)(R S:ℝ)
    (hV:∀p∈Function.support V.value,‖p‖≤R)(hG:∀p∈Function.support G.value,‖p‖≤S)(hd:0<‖z‖-R-S):
    ‖clusterVertexRight (fun p=>clusterLeftPhononFactor F V G z p.1 p.2)‖≤
      (Fintype.card κ:ℝ)*((Real.pi*Real.sqrt Real.pi)⁻¹*(‖z‖-R-S)^(-2:ℤ))*
      (∫p,‖clusterLeftPhononFactor F V G z p.1 p.2‖ ∂(particleVolume (ι⊕κ)).prod volume):=by
  have h:=cluster_left_phonon_factor_regular F V G z
  apply cluster_selected_vertex_bound _ h.1 h.2 Sum.inr _ (by positivity)
  intro X y j hn
  have hy:‖y‖≤R:=by
    by_contra H
    exact hn (by simp [clusterLeftPhononFactor,cluster_original_density_outside F V R hV _ y H])
  have hj:‖X (Sum.inr j)-z‖≤S:=by
    by_contra H
    exact hn (by simp [clusterLeftPhononFactor,cluster_mass_outside G S hG (fun j=>X (Sum.inr j)-z) j H])
  have H:physicalCoulombField y (z+(X (Sum.inr j)-z))≤_:=(cluster_cross_vertex z y (X (Sum.inr j)-z) R S hy hj hd).2
  rw [show z+(X (Sum.inr j)-z)=X (Sum.inr j) by abel,cluster_field_symmetry] at H
  exact H

theorem cluster_right_remote_bound (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)
    (V:PhysicalSectorTest κ q (b+1))(z:PhysSpace)(R S:ℝ)
    (hF:∀p∈Function.support F.value,‖p‖≤R)(hV:∀p∈Function.support V.value,‖p‖≤S)(hd:0<‖z‖-R-S):
    ‖clusterVertexLeft (fun p=>clusterRightPhononFactor F G V z p.1 p.2)‖≤
      (Fintype.card ι:ℝ)*((Real.pi*Real.sqrt Real.pi)⁻¹*(‖z‖-R-S)^(-2:ℤ))*
      (∫p,‖clusterRightPhononFactor F G V z p.1 p.2‖ ∂(particleVolume (ι⊕κ)).prod volume):=by
  have h:=cluster_right_phonon_factor_regular F G V z
  apply cluster_selected_vertex_bound _ h.1 h.2 Sum.inl _ (by positivity)
  intro X y i hn
  have hy:‖y-z‖≤S:=by
    by_contra H
    exact hn (by simp [clusterRightPhononFactor,cluster_original_density_outside G V S hV _ (y-z) H])
  have hi:‖X (Sum.inl i)‖≤R:=by
    by_contra H
    exact hn (by simp [clusterRightPhononFactor,cluster_mass_outside F R hF (X∘Sum.inl) i H])
  have H:physicalCoulombField (X (Sum.inl i)) (z+(y-z))≤_:=(cluster_cross_vertex z (X (Sum.inl i)) (y-z) R S hi hy hd).2
  rwa [show z+(y-z)=y by abel] at H

theorem cluster_left_factor_L1 (u:(ι→PhysSpace)×PhysSpace→ℝ)(v:(κ→PhysSpace)→ℝ)(z:PhysSpace)
    (hu:ContDiff ℝ 1 u)(hc:HasCompactSupport u)(hv:ContDiff ℝ 1 v)(hd:HasCompactSupport v):
    (∫p,‖leftElectronFactor u v z p‖ ∂(particleVolume (ι⊕κ)).prod volume)=
      (∫p,‖u p‖ ∂(particleVolume ι).prod volume)*(∫Y,‖v Y‖ ∂particleVolume κ):=by
  have h:=left_electron_factor_regular u v z hu hc hv hd
  have hI:Integrable (fun p=>‖leftElectronFactor u v z p‖) ((particleVolume (ι⊕κ)).prod volume):=by
    simp only [particleVolume_eq_volume]
    exact h.1.continuous.norm.integrable_of_hasCompactSupport h.2.norm
  have hU:Integrable (fun p=>‖u p‖) ((particleVolume ι).prod volume):=by
    simp only [particleVolume_eq_volume]
    exact hu.continuous.norm.integrable_of_hasCompactSupport hc.norm
  rw [integral_prod _ hI,integral_prod _ hU]
  let e:=clusterElectronChart (ι:=ι) (κ:=κ) z
  let f:=fun X:ι→PhysSpace=>∫y,‖u (X,y)‖
  have H(X:(ι⊕κ)→PhysSpace):(∫y,‖leftElectronFactor u v z (X,y)‖)=f (e X).1*‖v (e X).2‖:=by
    rw [show e X=(X∘Sum.inl,fun j=>X (Sum.inr j)-z) from cluster_electron_chart_apply z X]
    unfold f leftElectronFactor
    simp_rw [norm_mul,integral_mul_const]
  simp_rw [H]
  rw [(cluster_electron_chart_preserving z).integral_comp e.measurableEmbedding (fun w=>f w.1*‖v w.2‖)]
  exact integral_prod_mul f (fun Y=>‖v Y‖)

theorem cluster_right_factor_L1 (u:(ι→PhysSpace)→ℝ)(v:(κ→PhysSpace)×PhysSpace→ℝ)(z:PhysSpace)
    (hu:ContDiff ℝ 1 u)(hc:HasCompactSupport u)(hv:ContDiff ℝ 1 v)(hd:HasCompactSupport v):
    (∫p,‖rightElectronFactor u v z p‖ ∂(particleVolume (ι⊕κ)).prod volume)=
      (∫X,‖u X‖ ∂particleVolume ι)*(∫p,‖v p‖ ∂(particleVolume κ).prod volume):=by
  have h:=right_electron_factor_regular u v z hu hc hv hd
  have hI:Integrable (fun p=>‖rightElectronFactor u v z p‖) ((particleVolume (ι⊕κ)).prod volume):=by
    simp only [particleVolume_eq_volume]
    exact h.1.continuous.norm.integrable_of_hasCompactSupport h.2.norm
  have hV:Integrable (fun p=>‖v p‖) ((particleVolume κ).prod volume):=by
    simp only [particleVolume_eq_volume]
    exact hv.continuous.norm.integrable_of_hasCompactSupport hd.norm
  rw [integral_prod _ hI,integral_prod _ hV]
  let e:=clusterElectronChart (ι:=ι) (κ:=κ) z
  let f:=fun Y:κ→PhysSpace=>∫y,‖v (Y,y)‖
  have H(X:(ι⊕κ)→PhysSpace):(∫y,‖rightElectronFactor u v z (X,y)‖)=‖u (e X).1‖*f (e X).2:=by
    rw [show e X=(X∘Sum.inl,fun j=>X (Sum.inr j)-z) from cluster_electron_chart_apply z X]
    unfold f rightElectronFactor
    simp_rw [norm_mul,integral_const_mul]
    congr 1
    exact (measurePreserving_sub_right (volume:Measure PhysSpace) z).integral_comp
      (MeasurableEquiv.subRight z).measurableEmbedding (fun y=>‖v ((fun j=>X (Sum.inr j)-z),y)‖)
  simp_rw [H]
  rw [(cluster_electron_chart_preserving z).integral_comp e.measurableEmbedding (fun w=>‖u w.1‖*f w.2)]
  exact integral_prod_mul (fun X=>‖u X‖) f
end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.cluster_left_remote_bound
#print axioms NeutralFrohlichFock.cluster_right_remote_bound
#print axioms NeutralFrohlichFock.cluster_left_factor_L1
#print axioms NeutralFrohlichFock.cluster_right_factor_L1
