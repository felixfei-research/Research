import FrohlichActualClusterNormalizedPair
/-! Actual phonon-coordinate Fubini factorization for adjacent
sector pairings, before the Coulomb vertex is integrated. -/
noncomputable section
set_option maxHeartbeats 1800000
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]{q a b:ℕ}
local instance (I:Type*)[Fintype I][DecidableEq I](q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor I q):=InnerProductSpace.rclikeToReal ℂ _

def clusterTranslatedPhononChart (z:PhysSpace):Sector (a+b)≃ᵐSector a×Sector b:=
  (clusterPhononChart a b).trans ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.subRight (fun _:Fin b=>z)))

theorem cluster_translated_phonon_chart_apply (z:PhysSpace)(t:Sector (a+b)):
    clusterTranslatedPhononChart z t=(t∘Fin.castAdd b,fun j=>t (Fin.natAdd a j)-z):=by
  change ((clusterPhononChart a b t).1,(clusterPhononChart a b t).2-(fun _:Fin b=>z))=_
  rw [cluster_phonon_chart_apply]
  rfl

theorem cluster_translated_phonon_chart_preserving (z:PhysSpace):
    MeasurePreserving (clusterTranslatedPhononChart (a:=a) (b:=b) z) (ν (a+b)) ((ν a).prod (ν b)):=by
  simp only [ν,particleVolume_eq_volume]
  change MeasurePreserving (clusterTranslatedPhononChart (a:=a) (b:=b) z) volume volume
  have h1:MeasurePreserving (clusterPhononChart a b) volume volume:=cluster_phonon_chart_preserving
  letI : SigmaFinite (volume:Measure (Sector a)):=inferInstance
  letI : SigmaFinite (volume:Measure (Sector b)):=inferInstance
  letI : Measure.IsAddHaarMeasure (volume:Measure (Sector b)):=inferInstance
  have h2:MeasurePreserving ((MeasurableEquiv.refl (Sector a)).prodCongr (MeasurableEquiv.subRight (fun _:Fin b=>z))) volume volume:=
    (MeasurePreserving.id (volume:Measure (Sector a))).prod
      (measurePreserving_sub_right (volume:Measure (Sector b)) (fun _:Fin b=>z))
  exact h2.comp h1

theorem cluster_phonon_slice_mass_integrable {I:Type*}[Fintype I][DecidableEq I]{n:ℕ}
    (F:PhysicalSectorTest I q n)(X:I→PhysSpace):
    Integrable (fun t=>‖F.value (X,t)‖^2) (ν n):=by
  have hC:Continuous (fun t:Sector n=>‖F.value (X,t)‖^2):=
    (F.smooth.continuous.comp (continuous_const.prodMk continuous_id)).norm.pow 2
  apply hC.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (joint_slice_compact F.value F.compact X)
  intro t ht
  by_contra H
  have hz:F.value (X,t)=0:=by by_contra h;exact H (subset_tsupport _ h)
  exact ht (by simp [hz])

def clusterLeftPhononFactor (F:PhysicalSectorTest ι q a)(V:PhysicalSectorTest ι q (a+1))
    (G:PhysicalSectorTest κ q b)(z:PhysSpace)(X:(ι⊕κ)→PhysSpace)(y:PhysSpace):ℝ:=
  sectDensityJoint F.value V.value (X∘Sum.inl,y) *
    sectorEnergy (fun t=>G.value ((fun j=>X (Sum.inr j)-z),t))

def clusterRightPhononFactor (F:PhysicalSectorTest ι q a)
    (G:PhysicalSectorTest κ q b)(V:PhysicalSectorTest κ q (b+1))(z:PhysSpace)(X:(ι⊕κ)→PhysSpace)(y:PhysSpace):ℝ:=
  sectorEnergy (fun t=>F.value (X∘Sum.inl,t))*
    sectDensityJoint G.value V.value ((fun j=>X (Sum.inr j)-z),y-z)

theorem cluster_left_phonon_pair_integral (F:PhysicalSectorTest ι q a)(V:PhysicalSectorTest ι q (a+1))
    (G:PhysicalSectorTest κ q b)(z:PhysSpace)(X:(ι⊕κ)→PhysSpace)(y:PhysSpace):
    Integrable (fun t=>clusterLeftPairDensity F V G z (X,t) y) (ν (a+b))∧
    (∫t,clusterLeftPairDensity F V G z (X,t) y ∂ν (a+b))=clusterLeftPhononFactor F V G z X y:=by
  let f:Sector a→ℝ:=fun t=>inner ℝ (F.value (X∘Sum.inl,t)) (V.value (X∘Sum.inl,Fin.cons y t))
  let g:Sector b→ℝ:=fun t=>‖G.value ((fun j=>X (Sum.inr j)-z),t)‖^2
  have hf:Integrable f (ν a):=any_sect_field_pair_integrable F.value V.value F.smooth.continuous V.smooth.continuous F.compact _ _
  have hg:Integrable g (ν b):=cluster_phonon_slice_mass_integrable G _
  let e:=clusterTranslatedPhononChart (a:=a) (b:=b) z
  have H: (fun t=>clusterLeftPairDensity F V G z (X,t) y)=(fun w:Sector a×Sector b=>f w.1*g w.2)∘e:=by
    funext t
    rw [Function.comp_apply,show e t=(t∘Fin.castAdd b,fun j=>t (Fin.natAdd a j)-z) from cluster_translated_phonon_chart_apply z t]
    rfl
  have hE:MeasurePreserving e (ν (a+b)) ((ν a).prod (ν b)):=cluster_translated_phonon_chart_preserving z
  rw [H]
  refine ⟨(hE.integrable_comp_emb e.measurableEmbedding).2 (hf.mul_prod hg),?_⟩
  change (∫t,f (e t).1*g (e t).2 ∂ν (a+b))=_
  rw [hE.integral_comp e.measurableEmbedding (fun w=>f w.1*g w.2),integral_prod_mul]
  rfl

theorem cluster_right_phonon_pair_integral (F:PhysicalSectorTest ι q a)
    (G:PhysicalSectorTest κ q b)(V:PhysicalSectorTest κ q (b+1))(z:PhysSpace)(X:(ι⊕κ)→PhysSpace)(y:PhysSpace):
    Integrable (fun t=>clusterRightPairDensity F G V z (X,t) y) (ν (a+b))∧
    (∫t,clusterRightPairDensity F G V z (X,t) y ∂ν (a+b))=clusterRightPhononFactor F G V z X y:=by
  let f:Sector a→ℝ:=fun t=>‖F.value (X∘Sum.inl,t)‖^2
  let g:Sector b→ℝ:=fun t=>inner ℝ (G.value ((fun j=>X (Sum.inr j)-z),t))
    (V.value ((fun j=>X (Sum.inr j)-z),Fin.cons (y-z) t))
  have hf:Integrable f (ν a):=cluster_phonon_slice_mass_integrable F _
  have hg:Integrable g (ν b):=any_sect_field_pair_integrable G.value V.value G.smooth.continuous V.smooth.continuous G.compact _ _
  let e:=clusterTranslatedPhononChart (a:=a) (b:=b) z
  have H: (fun t=>clusterRightPairDensity F G V z (X,t) y)=(fun w:Sector a×Sector b=>f w.1*g w.2)∘e:=by
    funext t
    rw [Function.comp_apply,show e t=(t∘Fin.castAdd b,fun j=>t (Fin.natAdd a j)-z) from cluster_translated_phonon_chart_apply z t]
    rfl
  have hE:MeasurePreserving e (ν (a+b)) ((ν a).prod (ν b)):=cluster_translated_phonon_chart_preserving z
  rw [H]
  refine ⟨(hE.integrable_comp_emb e.measurableEmbedding).2 (hf.mul_prod hg),?_⟩
  change (∫t,f (e t).1*g (e t).2 ∂ν (a+b))=_
  rw [hE.integral_comp e.measurableEmbedding (fun w=>f w.1*g w.2),integral_prod_mul]
  rfl

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.cluster_left_phonon_pair_integral
#print axioms NeutralFrohlichFock.cluster_right_phonon_pair_integral
