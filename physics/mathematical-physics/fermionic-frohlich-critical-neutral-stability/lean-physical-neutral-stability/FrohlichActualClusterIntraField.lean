import FrohlichActualClusterFixedField
/-! Split the actual vertex expectation into the unchanged original
intra-cluster field and a remote cluster interaction. -/
noncomputable section
set_option maxHeartbeats 1800000
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]{q a b:ℕ}
local instance (I:Type*)[Fintype I][DecidableEq I](q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor I q):=InnerProductSpace.rclikeToReal ℂ _

def clusterElectronChart (z:PhysSpace):((ι⊕κ)→PhysSpace)≃ᵐ(ι→PhysSpace)×(κ→PhysSpace):=
  (MeasurableEquiv.sumPiEquivProdPi (fun _:ι⊕κ=>PhysSpace)).trans
    ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.subRight (fun _:κ=>z)))

theorem cluster_electron_chart_apply (z:PhysSpace)(X:(ι⊕κ)→PhysSpace):
    clusterElectronChart z X=(X∘Sum.inl,fun j=>X (Sum.inr j)-z):=rfl

theorem cluster_electron_chart_preserving (z:PhysSpace):
    MeasurePreserving (clusterElectronChart (ι:=ι) (κ:=κ) z) (particleVolume (ι⊕κ))
      ((particleVolume ι).prod (particleVolume κ)):=by
  simp only [particleVolume_eq_volume]
  change MeasurePreserving (clusterElectronChart (ι:=ι) (κ:=κ) z) volume volume
  letI : SigmaFinite (volume:Measure (ι→PhysSpace)):=inferInstance
  letI : SigmaFinite (volume:Measure (κ→PhysSpace)):=inferInstance
  letI : Measure.IsAddHaarMeasure (volume:Measure (κ→PhysSpace)):=inferInstance
  exact ((MeasurePreserving.id (volume:Measure (ι→PhysSpace))).prod
    (measurePreserving_sub_right (volume:Measure (κ→PhysSpace)) (fun _:κ=>z))).comp
      (volume_measurePreserving_sumPiEquivProdPi (fun _:ι⊕κ=>PhysSpace))

def clusterVertexLeft (φ:((ι⊕κ)→PhysSpace)×PhysSpace→ℝ):ℝ:=
  ∫X,∑i:ι,∫y,physicalCoulombField (X (Sum.inl i)) y*φ (X,y) ∂volume ∂particleVolume (ι⊕κ)

def clusterVertexRight (φ:((ι⊕κ)→PhysSpace)×PhysSpace→ℝ):ℝ:=
  ∫X,∑j:κ,∫y,physicalCoulombField (X (Sum.inr j)) y*φ (X,y) ∂volume ∂particleVolume (ι⊕κ)

theorem cluster_vertex_split (φ:((ι⊕κ)→PhysSpace)×PhysSpace→ℝ)
    (hφ:ContDiff ℝ 1 φ)(hc:HasCompactSupport φ):
    clusterVertexIntegral φ=clusterVertexLeft φ+clusterVertexRight φ:=by
  unfold clusterVertexIntegral clusterVertexLeft clusterVertexRight
  simp_rw [Fintype.sum_sum_type]
  apply integral_add
  · exact integrable_finset_sum _ (fun i _=>fixed_any_particle_coulomb_expectation_integrable φ hφ hc (Sum.inl i))
  · exact integrable_finset_sum _ (fun i _=>fixed_any_particle_coulomb_expectation_integrable φ hφ hc (Sum.inr i))

theorem cluster_left_intra_field (u:(ι→PhysSpace)×PhysSpace→ℝ)(v:(κ→PhysSpace)→ℝ)(z:PhysSpace):
    clusterVertexLeft (leftElectronFactor u v z)=clusterVertexIntegral u*(∫Y,v Y ∂particleVolume κ):=by
  let e:=clusterElectronChart (ι:=ι) (κ:=κ) z
  let f:=fun X:ι→PhysSpace=>∑i:ι,∫y,physicalCoulombField (X i) y*u (X,y)
  have H:(fun X:(ι⊕κ)→PhysSpace=>∑i:ι,∫y,physicalCoulombField (X (Sum.inl i)) y*leftElectronFactor u v z (X,y))=
      (fun w:(ι→PhysSpace)×(κ→PhysSpace)=>f w.1*v w.2)∘e:=by
    funext X
    rw [Function.comp_apply,show e X=(X∘Sum.inl,fun j=>X (Sum.inr j)-z) from cluster_electron_chart_apply z X]
    unfold f leftElectronFactor
    simp_rw [Function.comp_apply,←mul_assoc,integral_mul_const,Finset.sum_mul]
  unfold clusterVertexLeft
  rw [H]
  change (∫X, f (e X).1*v (e X).2 ∂particleVolume (ι⊕κ))=_
  rw [(cluster_electron_chart_preserving z).integral_comp e.measurableEmbedding (fun w=>f w.1*v w.2),integral_prod_mul]
  rfl

theorem cluster_right_intra_field (u:(ι→PhysSpace)→ℝ)(v:(κ→PhysSpace)×PhysSpace→ℝ)(z:PhysSpace):
    clusterVertexRight (rightElectronFactor u v z)=(∫X,u X ∂particleVolume ι)*clusterVertexIntegral v:=by
  let e:=clusterElectronChart (ι:=ι) (κ:=κ) z
  let f:=fun Y:κ→PhysSpace=>∑j:κ,∫y,physicalCoulombField (Y j) y*v (Y,y)
  have H:(fun X:(ι⊕κ)→PhysSpace=>∑j:κ,∫y,physicalCoulombField (X (Sum.inr j)) y*rightElectronFactor u v z (X,y))=
      (fun w:(ι→PhysSpace)×(κ→PhysSpace)=>u w.1*f w.2)∘e:=by
    funext X
    rw [Function.comp_apply,show e X=(X∘Sum.inl,fun j=>X (Sum.inr j)-z) from cluster_electron_chart_apply z X]
    unfold f rightElectronFactor
    have HX(j:κ):(∫y,physicalCoulombField (X (Sum.inr j)) y*(u (X∘Sum.inl)*v ((fun j=>X (Sum.inr j)-z),y-z)))=
        u (X∘Sum.inl)*(∫y,physicalCoulombField (X (Sum.inr j)-z) y*v ((fun j=>X (Sum.inr j)-z),y)):=by
      simp_rw [←mul_assoc,mul_comm (physicalCoulombField _ _) (u _),mul_assoc,integral_const_mul]
      congr 1
      let t:=MeasurableEquiv.subRight z
      have ht:MeasurePreserving t (volume:Measure PhysSpace) volume:=measurePreserving_sub_right volume z
      have he:(fun y=>physicalCoulombField (X (Sum.inr j)) y*v ((fun j=>X (Sum.inr j)-z),y-z))=
        (fun y=>physicalCoulombField (X (Sum.inr j)-z) y*v ((fun j=>X (Sum.inr j)-z),y))∘t:=by
        funext y
        change physicalCoulombField (X (Sum.inr j)) y*_=physicalCoulombField (X (Sum.inr j)-z) (y-z)*_
        unfold physicalCoulombField
        rw [sub_sub_sub_cancel_right]
        rfl
      rw [he]
      exact ht.integral_comp t.measurableEmbedding (fun y=>physicalCoulombField (X (Sum.inr j)-z) y*v ((fun j=>X (Sum.inr j)-z),y))
    simp_rw [HX,←Finset.mul_sum]
  unfold clusterVertexRight
  rw [H]
  change (∫X, u (e X).1*f (e X).2 ∂particleVolume (ι⊕κ))=_
  rw [(cluster_electron_chart_preserving z).integral_comp e.measurableEmbedding (fun w=>u w.1*f w.2),integral_prod_mul]
  rfl

theorem cluster_sector_marginal_mass (F:PhysicalSectorTest ι q a):
    (∫X,sectorEnergy (fun t=>F.value (X,t)) ∂particleVolume ι)=‖F.graph.1‖^2:=by
  have h:Integrable (fun p:PhysicalJointSpace ι a=>‖F.value p‖^2) (physicalSectorMeasure ι a):=
    (physical_sector_test_memLp F).1.integrable_norm_pow (by norm_num)
  rw [←actual_sector_mass_integral F,show physicalSectorMeasure ι a=(particleVolume ι).prod (ν a) from rfl,integral_prod _ h]
  rfl

theorem cluster_left_field_intra_exact (F:PhysicalSectorTest ι q a)(V:PhysicalSectorTest ι q (a+1))
    (G:PhysicalSectorTest κ q b)(z:PhysSpace):
    clusterVertexIntegral (fun p=>clusterLeftPhononFactor F V G z p.1 p.2)=
      clusterVertexIntegral (sectDensityJoint F.value V.value)*‖G.graph.1‖^2+
      clusterVertexRight (fun p=>clusterLeftPhononFactor F V G z p.1 p.2):=by
  have h:=cluster_left_phonon_factor_regular F V G z
  rw [cluster_vertex_split _ h.1 h.2]
  congr 1
  exact (cluster_left_intra_field (sectDensityJoint F.value V.value) (fun Y=>sectorEnergy (fun t=>G.value (Y,t))) z).trans (by rw [cluster_sector_marginal_mass G])

theorem cluster_right_field_intra_exact (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)
    (V:PhysicalSectorTest κ q (b+1))(z:PhysSpace):
    clusterVertexIntegral (fun p=>clusterRightPhononFactor F G V z p.1 p.2)=
      clusterVertexLeft (fun p=>clusterRightPhononFactor F G V z p.1 p.2)+
      ‖F.graph.1‖^2*clusterVertexIntegral (sectDensityJoint G.value V.value):=by
  have h:=cluster_right_phonon_factor_regular F G V z
  rw [cluster_vertex_split _ h.1 h.2]
  congr 1
  exact (cluster_right_intra_field (fun X=>sectorEnergy (fun t=>F.value (X,t))) (sectDensityJoint G.value V.value) z).trans (by rw [cluster_sector_marginal_mass F])
end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.cluster_left_field_intra_exact
#print axioms NeutralFrohlichFock.cluster_right_field_intra_exact
