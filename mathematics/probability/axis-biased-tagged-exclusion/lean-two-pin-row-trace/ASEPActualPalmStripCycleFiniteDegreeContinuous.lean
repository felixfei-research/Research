import ASEPActualPalmFiniteDegreeReferenceNorm
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualPureSkewConnectorPairConj (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (a b:Site) (g u:GlobalCloudL2):
    inner ℂ g (actualPureSkewConnectorLp ρ hρ hρ1 a b u)=
      -star (inner ℂ u (actualPureSkewConnectorLp ρ hρ hρ1 a b g)):=by
  rw [actualPureSkewConnectorLpAdjoint]
  congr 1
  exact (inner_conj_symm (𝕜:=ℂ) (actualPureSkewConnectorLp ρ hρ hρ1 a b g) u).symm

theorem actualStripCyclePairConj (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (g u:GlobalCloudL2)
    (hg:actualGlobalReferenceExchangeEnergy g≠⊤) (hu:actualGlobalReferenceExchangeEnergy u≠⊤):
    actualStripCyclePair ρ hρ hρ1 g u= -star (actualStripCyclePair ρ hρ hρ1 u g):=by
  let F:=fun (g u:GlobalCloudL2) (j:ℕ)=>inner ℂ g (actualStripLowerCycleLp ρ hρ hρ1 j u)+
    inner ℂ g (actualStripUpperCycleLp ρ hρ hρ1 j u)-inner ℂ g (actualStripPlaquetteCycleLp ρ hρ hρ1 j u)
  let G:=fun(g u:GlobalCloudL2)=>inner ℂ g (actualStripEndpointCycleLp ρ hρ hρ1 u)
  have hF:∀j,F g u j= -star (F u g j):=by
    intro j
    unfold F actualStripLowerCycleLp actualStripUpperCycleLp actualStripPlaquetteCycleLp actualTriangleSkewLp actualPlaquetteSkewLp
    simp only [inner_add_right,actualPureSkewConnectorPairConj ρ hρ hρ1 _ _ g u,star_add,star_sub]
    ring
  have hG:G g u= -star (G u g):=by
    unfold G actualStripEndpointCycleLp actualTriangleSkewLp
    simp only [inner_add_right,actualPureSkewConnectorPairConj ρ hρ hρ1 _ _ g u,star_add]
    ring
  have hS:Summable (F u g):=(actualStripCyclePairSector ρ hρ hρ1 u g hu hg).1.of_norm
  have hc:star (∑'j,F u g j)=∑'j,star (F u g j):=
    Complex.conjCLE.toContinuousLinearMap.map_tsum hS
  change (∑'j,F g u j)-G g u= -star ((∑'j,F u g j)-G u g)
  simp_rw [hF]
  rw [tsum_neg,hG,star_sub,hc]
  ring

theorem actualStripCyclePairFiniteDegreeTendsto (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (m n:ℕ)
    (g u:GlobalCloudL2) (hg:actualDegreeAtMost m g) (hu:actualDegreeAtMost n u)
    {ι:Type*} (l:Filter ι) (F G:ι→GlobalCloudL2)
    (hF:∀i,actualDegreeAtMost m (F i)) (hG:∀i,actualDegreeAtMost n (G i))
    (hFl:Tendsto F l (𝓝 g)) (hGl:Tendsto G l (𝓝 u)):
    Tendsto (fun i=>actualStripCyclePair ρ hρ hρ1 (F i) (G i)) l (𝓝 (actualStripCyclePair ρ hρ hρ1 g u)):=by
  let B:=actualStripCyclePair ρ hρ hρ1
  let K:=fun m n:ℕ=>(324*(actualLocalPermutationWordBound 3:ℝ)+288*actualLocalPermutationWordBound 4)*
      Real.sqrt ((32*m:ℕ):ℝ)*Real.sqrt ((32*n:ℕ):ℝ)
  have hE (m:ℕ) (f:GlobalCloudL2) (hf:actualDegreeAtMost m f):actualGlobalReferenceExchangeEnergy f≠⊤:=
    actualPalmGlobalReferenceFiniteDegreeFinite m f hf
  have hdiffF (i:ι):actualDegreeAtMost m (F i-g):=by intro A hA;change F i A-g A=0;rw [hF i A hA,hg A hA,sub_self]
  have hdiffG (i:ι):actualDegreeAtMost n (G i-u):=by intro A hA;change G i A-u A=0;rw [hG i A hA,hu A hA,sub_self]
  have hbound (i:ι):‖B (F i) (G i)-B g u‖≤K m n*‖F i-g‖*‖G i‖+K n m*‖G i-u‖*‖g‖:=by
    calc
      _=‖(B (F i) (G i)-B g (G i))+(B g (G i)-B g u)‖:=by congr 1;ring
      _≤‖B (F i) (G i)-B g (G i)‖+‖B g (G i)-B g u‖:=norm_add_le _ _
      _=‖B (F i-g) (G i)‖+‖B (G i-u) g‖:=by
        rw [←actualStripCyclePairSubLeft ρ hρ hρ1 (F i) g (G i) (hE m _ (hF i)) (hE m g hg) (hE n _ (hG i))]
        change ‖B (F i-g) (G i)‖+‖actualStripCyclePair ρ hρ hρ1 g (G i)-actualStripCyclePair ρ hρ hρ1 g u‖=‖B (F i-g) (G i)‖+‖B (G i-u) g‖
        rw [actualStripCyclePairConj ρ hρ hρ1 g (G i) (hE m g hg) (hE n _ (hG i)),actualStripCyclePairConj ρ hρ hρ1 g u (hE m g hg) (hE n u hu)]
        rw [←show -star (B (G i) g-B u g)= -star (B (G i) g)- -star (B u g) by rw [star_sub];ring,norm_neg,norm_star,
          ←actualStripCyclePairSubLeft ρ hρ hρ1 (G i) u g (hE n _ (hG i)) (hE n u hu) (hE m g hg)]
      _≤_:=add_le_add (actualPalmFiniteDegreeStripPairNorm ρ hρ hρ1 m n (F i-g) (G i) (hdiffF i) (hG i))
        (actualPalmFiniteDegreeStripPairNorm ρ hρ hρ1 n m (G i-u) g (hdiffG i) hg)
  have hFL:=tendsto_iff_norm_sub_tendsto_zero.mp hFl
  have hGL:=tendsto_iff_norm_sub_tendsto_zero.mp hGl
  have hL:Tendsto (fun i=>K m n*‖F i-g‖*‖G i‖+K n m*‖G i-u‖*‖g‖) l (𝓝 0):=by
    simpa using ((tendsto_const_nhds.mul hFL).mul hGl.norm).add ((tendsto_const_nhds.mul hGL).mul tendsto_const_nhds)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL (fun _=>norm_nonneg _) hbound

#print axioms actualPureSkewConnectorPairConj
#print axioms actualStripCyclePairConj
#print axioms actualStripCyclePairFiniteDegreeTendsto
end
end ASEPTwoPin
