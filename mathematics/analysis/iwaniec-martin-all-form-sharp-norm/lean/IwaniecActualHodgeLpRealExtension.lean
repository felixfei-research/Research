import IwaniecActualHodgeL2Real
import IwaniecActualHodgeLpDegreeExtension
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set Complex Real Topology
open scoped ENNReal SchwartzMap
namespace IwaniecMartin
variable {n:ℕ}
local notation "I" => Fin (n+1)
local notation "W" => ActualComplexExteriorSpace I
local notation "V" => EuclideanSpace ℝ I
local notation "S" => 𝓢(V,W)
local instance : InnerProductSpace ℝ W:=InnerProductSpace.rclikeToReal ℂ W

def actualSchwartzExteriorConj (f:S) : S :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.apply ℝ W) (Function.HasTemperateGrowth.const actualExteriorConj) f

theorem actual_Schwartz_exterior_conj_apply (f:S) (x:V) :
    actualSchwartzExteriorConj f x=actualExteriorConj (f x) := rfl

theorem actual_Lp_comp_Schwartz_conj (p:ℝ≥0∞) (f:S) :
    actualExteriorConj.compLp (f.toLp p volume)=(actualSchwartzExteriorConj f).toLp p volume := by
  apply Lp.ext
  filter_upwards [actualExteriorConj.coeFn_compLp' (f.toLp p volume),f.coeFn_toLp p volume,
    (actualSchwartzExteriorConj f).coeFn_toLp p volume] with x h1 h2 h3
  rw [h1,h2,h3,actual_Schwartz_exterior_conj_apply]

variable (p:ℝ≥0∞) [Fact (1≤p)]
local notation "L" => Lp W p (volume:Measure V)

theorem actual_Hodge_Lp_conj_commutes_of_agreement (hpt:p≠⊤) (T:L→L[ℂ]L) (hT:ActualHodgeAgreement p T) (f:L) :
    T (actualExteriorConj.compLp f)=actualExteriorConj.compLp (T f) := by
  let C:L→L[ℝ]L:=actualExteriorConj.compLpL p volume
  have hD:DenseRange (fun s:S=>s.toLp p (volume:Measure V)):=actual_schwartz_dense_Lp p hpt
  change T (C f)=C (T f)
  apply hD.induction_on (p:=fun x=>T (C x)=C (T x)) f
    (isClosed_eq (T.continuous.comp C.continuous) (C.continuous.comp T.continuous))
  intro s
  change T (actualExteriorConj.compLp (s.toLp p volume))=actualExteriorConj.compLp (T (s.toLp p volume))
  rw [actual_Lp_comp_Schwartz_conj]
  have h1:=hT (actualSchwartzExteriorConj s)
  rw [←actual_Lp_comp_Schwartz_conj 2 s,actual_Hodge_L2_conj_commutes] at h1
  apply Lp.ext
  filter_upwards [h1,hT s,actualExteriorConj.coeFn_compLp' (T (s.toLp p volume)),
    actualExteriorConj.coeFn_compLp' (actualHodgeL2 (s.toLp 2 volume))] with x h1 h2 h3 h4
  rw [h1,h3,h4,h2]

theorem actual_Hodge_Lp_preserves_real_of_agreement (hpt:p≠⊤) (T:L→L[ℂ]L) (hT:ActualHodgeAgreement p T) (f:L)
    (hf:∀ᵐ x:V ∂volume,actualComplexExteriorImag (f x)=0) :
    ∀ᵐ x:V ∂volume,actualComplexExteriorImag (T f x)=0 := by
  have h:= (actual_Lp_conj_fixed_iff p f).mpr hf
  apply (actual_Lp_conj_fixed_iff p (T f)).mp
  rw [←actual_Hodge_Lp_conj_commutes_of_agreement p hpt T hT,h]

theorem actual_Hodge_Lp_cross_exponent_of_agreement (hpt:p≠⊤) (T:L→L[ℂ]L) (hT:ActualHodgeAgreement p T)
    (q:ℝ≥0∞) [Fact (1≤q)] (hqt:q≠⊤)
    (U:Lp W q (volume:Measure V)→L[ℂ] Lp W q (volume:Measure V)) (hU:ActualHodgeAgreement q U)
    (f:V→W) (hf:MemLp f p volume) (hq:MemLp f q volume) :
    T (hf.toLp f)=ᵐ[volume] U (hq.toLp f) := by
  letI:MeasurableSpace W:=borel W
  letI:BorelSpace W:=⟨rfl⟩
  obtain ⟨g,_,hg,hgq⟩:=actual_joint_Schwartz_limit f p q hpt hqt hf hq
  have hP:=T.continuous.continuousAt.tendsto.comp hg
  have hQ:=U.continuous.continuousAt.tendsto.comp hgq
  exact actual_Lp_joint_limit_ae _ _ _ _ hP hQ (fun j=>(hT (g j)).trans (hU (g j)).symm)

#print axioms IwaniecMartin.actualSchwartzExteriorConj
#print axioms IwaniecMartin.actual_Lp_comp_Schwartz_conj
#print axioms IwaniecMartin.actual_Hodge_Lp_conj_commutes_of_agreement
#print axioms IwaniecMartin.actual_Hodge_Lp_preserves_real_of_agreement
#print axioms IwaniecMartin.actual_Hodge_Lp_cross_exponent_of_agreement
end IwaniecMartin
