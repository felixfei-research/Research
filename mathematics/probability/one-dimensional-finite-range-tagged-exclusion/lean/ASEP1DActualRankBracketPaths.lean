import ASEP1DOrderArrowBranchLaw
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
theorem rankSquareCoefficient_nonneg (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (η:ℤ→Bool):
    0≤rankSquareCoefficient S p η:=by
  unfold rankSquareCoefficient
  apply Finset.sum_nonneg;intro z _
  exact mul_nonneg (hp z) (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun a _=>by split_ifs <;> positivity))
theorem rankSquareCoefficientIntegral_nonneg (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t:NNReal) (hst:s≤t):
    0≤actualRankSquareCoefficientIntegral S p a s t:=by
  unfold actualRankSquareCoefficientIntegral
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst)]
  exact integral_nonneg fun v=>rankSquareCoefficient_nonneg S p hp _
theorem actualRankBracketPathAE (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,
      Monotone (fun t=>actualRankSquareCoefficientAdapted S p hp t a)∧
      (∀s t:NNReal,|actualRankSquareCoefficientAdapted S p hp t a-actualRankSquareCoefficientAdapted S p hp s a|≤
        rankSquareCoefficientBound S p*|(t:ℝ)-(s:ℝ)|)∧actualRankSquareCoefficientAdapted S p hp 0 a=0:=by
  filter_upwards [actualRankSquareCoefficientAdapted_exactAllAE S ρ hρ hρ1 p hp] with a ha
  refine ⟨?_,?_,?_⟩
  · intro s t hst
    dsimp only
    rw [ha s,ha t]
    linarith [rankSquareCoefficientIntegral_nonneg S p hp a s t hst,actualRankSquareCoefficientIntegral_add S p hp a 0 s t]
  · intro s t;rw [ha s,ha t]
    have H:=actualRankSquareCoefficientIntegral_add S p hp a 0 s t
    rw [show actualRankSquareCoefficientIntegral S p a 0 t-actualRankSquareCoefficientIntegral S p a 0 s=actualRankSquareCoefficientIntegral S p a s t by linarith]
    exact actualRankSquareCoefficientIntegral_bound S p hp a s t
  · rw [ha 0];simp [actualRankSquareCoefficientIntegral]
#print axioms rankSquareCoefficient_nonneg
#print axioms rankSquareCoefficientIntegral_nonneg
#print axioms actualRankBracketPathAE
end
end ASEP1D
