import IwaniecActualHodgeDegreeSubspaces
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set Complex Real
open scoped ENNReal
namespace IwaniecMartin
variable {n:ℕ}
local notation "I" => Fin (n+1)
local notation "W" => ActualComplexExteriorSpace I
local notation "U" => ActualExteriorSpace I
local notation "V" => EuclideanSpace ℝ I
local instance : InnerProductSpace ℝ W:=InnerProductSpace.rclikeToReal ℂ W

def actualRealExteriorEmbedLinear : U→ₗ[ℝ]W where
  toFun:=actualRealExteriorEmbed
  map_add' a b:=by
    apply PiLp.ext
    intro A
    change ((a A+b A:ℝ):ℂ)+Complex.I*0=((a A:ℂ)+Complex.I*0)+((b A:ℂ)+Complex.I*0)
    simp
  map_smul' c a:=by
    apply PiLp.ext
    intro A
    change ((c*a A:ℝ):ℂ)+Complex.I*0=(c:ℂ)*((a A:ℂ)+Complex.I*0)
    simp

def actualRealExteriorEmbedCLM : U→L[ℝ]W:=actualRealExteriorEmbedLinear.toContinuousLinearMap

def actualExteriorRealPartLinear : W→ₗ[ℝ]U where
  toFun:=actualComplexExteriorReal
  map_add' a b:=by
    apply PiLp.ext
    intro A
    change (a A+b A).re=(a A).re+(b A).re
    simp
  map_smul' c a:=by
    apply PiLp.ext
    intro A
    change ((c:ℂ)*a A).re=c*(a A).re
    simp [Complex.mul_re]

def actualExteriorRealPartCLM : W→L[ℝ]U:=actualExteriorRealPartLinear.toContinuousLinearMap

theorem actual_real_exterior_embedding_real (u:U) :
    actualComplexExteriorImag (actualRealExteriorEmbed u)=0 := actual_complex_exterior_pair_imag u 0

theorem actual_real_exterior_part_embed (u:U) :
    actualExteriorRealPartCLM (actualRealExteriorEmbedCLM u)=u := actual_complex_exterior_pair_real u 0

theorem actual_real_exterior_embed_part (z:W) (hz:actualComplexExteriorImag z=0) :
    actualRealExteriorEmbedCLM (actualExteriorRealPartCLM z)=z := by
  change actualComplexExteriorPair (actualComplexExteriorReal z) 0=z
  rw [←hz,actual_complex_exterior_pair_reconstruct]

theorem actual_real_exterior_embed_degree_iff (k:ℕ) (u:U) :
    ActualComplexExteriorDegree k (actualRealExteriorEmbed u) ↔ ActualExteriorDegree k u := by
  constructor
  · intro h
    have hh:=(actual_complex_degree_real_imag k _ h).1
    change ActualExteriorDegree k (actualComplexExteriorReal (actualComplexExteriorPair u 0)) at hh
    rwa [actual_complex_exterior_pair_real] at hh
  · exact actual_real_exterior_embed_degree k u

variable (p:ℝ≥0∞) [Fact (1≤p)]
local notation "L" => Lp W p (volume:Measure V)
local notation "RL" => Lp U p (volume:Measure V)

def actualRealLpEmbed : RL→ₗᵢ[ℝ]L where
  toLinearMap:=(actualRealExteriorEmbedCLM.compLpL p volume).toLinearMap
  norm_map' f:=by
    change ‖actualRealExteriorEmbedCLM.compLp f‖=‖f‖
    rw [Lp.norm_def,Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae
    filter_upwards [actualRealExteriorEmbedCLM.coeFn_compLp' f] with x hx
    rw [hx]
    exact actual_real_exterior_embed_norm (f x)

theorem actual_real_Lp_embed_ae (f:RL) :
    actualRealLpEmbed p f=ᵐ[volume] fun x=>actualRealExteriorEmbed (f x) :=
  actualRealExteriorEmbedCLM.coeFn_compLp' f

theorem actual_real_Lp_embed_mem (f:RL) : actualRealLpEmbed p f∈actualRealLpSubmodule p := by
  rw [actual_real_Lp_mem_iff]
  filter_upwards [actual_real_Lp_embed_ae p f] with x hx
  rw [hx]
  exact actual_real_exterior_embedding_real _

theorem actual_real_Lp_embed_surj (f:L) (hf:f∈actualRealLpSubmodule p) :
    actualRealLpEmbed p (actualExteriorRealPartCLM.compLp f)=f := by
  apply Lp.ext
  have hR:∀ᵐ x:V ∂volume,actualComplexExteriorImag (f x)=0:=(actual_real_Lp_mem_iff p f).mp hf
  filter_upwards [actual_real_Lp_embed_ae p (actualExteriorRealPartCLM.compLp f),
    actualExteriorRealPartCLM.coeFn_compLp' f,hR] with x h1 h2 h3
  rw [h1,h2]
  exact actual_real_exterior_embed_part _ h3

def actualRealLpIdentification : RL≃ₗᵢ[ℝ]actualRealLpSubmodule (n:=n) p := by
  let A:RL→ₗᵢ[ℝ]actualRealLpSubmodule (n:=n) p :=
    { toLinearMap := (actualRealLpEmbed p).toLinearMap.codRestrict _ (actual_real_Lp_embed_mem p)
      norm_map' := (actualRealLpEmbed p).norm_map }
  apply LinearIsometryEquiv.ofSurjective A
  intro f
  refine ⟨actualExteriorRealPartCLM.compLp (f:L),?_⟩
  apply Subtype.ext
  change actualRealLpEmbed p (actualExteriorRealPartCLM.compLp (f:L))= (f:L)
  exact actual_real_Lp_embed_surj p (f:L) f.property

theorem actual_real_Lp_embed_degree_iff (k:ℕ) (f:RL) :
    actualRealLpEmbed p f∈actualRealDegreeLp p k ↔ ∀ᵐ x:V ∂volume,ActualExteriorDegree k (f x) := by
  rw [actual_real_degree_Lp_mem_iff]
  constructor
  · rintro ⟨h,_⟩
    filter_upwards [h,actual_real_Lp_embed_ae p f] with x hx hy
    rw [hy] at hx
    exact (actual_real_exterior_embed_degree_iff k _).mp hx
  · intro h
    constructor
    · filter_upwards [h,actual_real_Lp_embed_ae p f] with x hx hy
      rw [hy]
      exact (actual_real_exterior_embed_degree_iff k _).mpr hx
    · exact (actual_real_Lp_mem_iff p _).mp (actual_real_Lp_embed_mem p f)

#print axioms IwaniecMartin.actualRealExteriorEmbedCLM
#print axioms IwaniecMartin.actualExteriorRealPartCLM
#print axioms IwaniecMartin.actual_real_exterior_embedding_real
#print axioms IwaniecMartin.actual_real_exterior_part_embed
#print axioms IwaniecMartin.actual_real_exterior_embed_part
#print axioms IwaniecMartin.actual_real_exterior_embed_degree_iff
#print axioms IwaniecMartin.actualRealLpEmbed
#print axioms IwaniecMartin.actual_real_Lp_embed_mem
#print axioms IwaniecMartin.actual_real_Lp_embed_surj
#print axioms IwaniecMartin.actualRealLpIdentification
#print axioms IwaniecMartin.actual_real_Lp_embed_degree_iff
end IwaniecMartin
