import ASEPActualPalmHomogeneousBulkRaiseCutoff
import ASEPActualPalmGlobalVacancyAdjoint
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualHomogeneousPureBulkPair (ρ:ℝ) (v:Site) (u g:GlobalCloudL2):ℂ:=
  actualCylinderCoefficientInner u (fun B=>∑'a:Site,actualPureSkewConnector ρ a (a+v) g B)

theorem actualHomogeneousPureBulkPairFinite (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (v:Site) (V W:Finset Site)
    (u g:GlobalCloudL2) (hU:∀B,¬B⊆W→u B=0) (hG:∀B,¬B⊆V→g B=0):
    let X:=(V∪W)∪(V∪W).image (fun b=>b-v)
    actualHomogeneousPureBulkPair ρ v u g=∑a∈X,inner ℂ u (actualPureSkewConnectorLp ρ hρ hρ1 a (a+v) g):=by
  intro X
  unfold actualHomogeneousPureBulkPair
  rw [actualCylinderCoefficientInnerFiniteLeft W _ _ hU]
  simp_rw [actualGlobalCloudInnerExact,actualCylinderCoefficientInnerFiniteLeft W _ _ hU,actualPureSkewConnectorLpCoe]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro B hB
  change star (u B)*(∑'a:Site,actualPureSkewConnector ρ a (a+v) g B)=_
  rw [←Finset.mul_sum]
  congr 1
  apply tsum_eq_sum
  intro a ha
  have h1:a∉V∪W:=fun h=>ha (Finset.mem_union_left _ h)
  have h2:a+v∉V∪W:=fun h=>ha (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a+v,h,by simp⟩))
  have hs:B⊆W:=Finset.mem_powerset.mp hB
  exact actualPureSkewConnectorOutside ρ V g hG B a (a+v)
    (fun h=>h1 (Finset.mem_union.mp h |>.elim (Finset.mem_union_left _) (fun hh=>Finset.mem_union_right _ (hs hh))))
    (fun h=>h2 (Finset.mem_union.mp h |>.elim (Finset.mem_union_left _) (fun hh=>Finset.mem_union_right _ (hs hh))))

theorem actualHomogeneousPureBulkPairAdjoint (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (v:Site) (V W:Finset Site)
    (u g:GlobalCloudL2) (hU:∀B,¬B⊆W→u B=0) (hG:∀B,¬B⊆V→g B=0):
    actualHomogeneousPureBulkPair ρ v u g= -star (actualHomogeneousPureBulkPair ρ v g u):=by
  rw [actualHomogeneousPureBulkPairFinite ρ hρ hρ1 v V W u g hU hG,
    actualHomogeneousPureBulkPairFinite ρ hρ hρ1 v W V g u hG hU,Finset.union_comm W V,star_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [actualPureSkewConnectorLpAdjoint]
  congr 1
  exact (inner_conj_symm (𝕜:=ℂ) (actualPureSkewConnectorLp ρ hρ hρ1 a (a+v) u) g).symm

theorem actualHomogeneousPureBulkLowerPair (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (v:Site) (hv:v≠0) (hvN:neighbor (0,0) v)
    (n:ℕ) (V W:Finset Site) (u g:GlobalCloudL2) (hU:∀B,¬B⊆W→u B=0) (hG:∀B,¬B⊆V→g B=0)
    (hu:∀B,B.card≠n→u B=0) (hg:∀B,B.card≠n+1→g B=0) (hE:complexExchangeEnergy n u≠⊤):
    actualHomogeneousPureBulkPair ρ v u g= -star (2*(Real.sqrt (ρ*(1-ρ)):ℂ)*actualBulkPhysicalPairing n v u g):=by
  rw [actualHomogeneousPureBulkPairAdjoint ρ hρ hρ1 v V W u g hU hG]
  unfold actualHomogeneousPureBulkPair
  rw [actualHomogeneousBulkRaisePhysicalPair ρ v hv hvN n u g hu hg (by simpa using (lp.memℓp g).summable (by norm_num)) hE]

#print axioms actualHomogeneousPureBulkPairAdjoint
#print axioms actualHomogeneousPureBulkLowerPair
end
end ASEPTwoPin
