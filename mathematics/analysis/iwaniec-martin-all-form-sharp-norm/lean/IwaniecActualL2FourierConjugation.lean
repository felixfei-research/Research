import IwaniecActualHodgeConjugationSymbol
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory Filter Set Complex Real Topology
open scoped ENNReal FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
namespace IwaniecMartin
variable {n:ℕ}
local notation "I" => Fin (n+1)
local notation "W" => ActualComplexExteriorSpace I
local notation "V" => EuclideanSpace ℝ I
local notation "H" => Lp W 2 (volume:Measure V)
local notation "S" => 𝓢(V,W)
local instance : InnerProductSpace ℝ W:=InnerProductSpace.rclikeToReal ℂ W

theorem actual_exterior_conj_complex_smul (c:ℂ) (z:W) :
    actualExteriorConj (c•z)=conj c•actualExteriorConj z := by
  apply PiLp.ext
  intro A
  change conj (c*z A)=conj c*conj (z A)
  exact map_mul _ _ _

theorem actual_fourier_exterior_conj (f:V→W) (hf:Integrable f) (ξ:V) :
    𝓕 (actualExteriorConj ∘ f) ξ = actualExteriorConj (𝓕 f (-ξ)) := by
  rw [Real.fourierIntegral_eq',Real.fourierIntegral_eq']
  have hI:Integrable (fun x:V=>Complex.exp ((↑(-2*π*⟪x,-ξ⟫))*Complex.I) • f x) := by
    have h:= (Real.fourierIntegral_convergent_iff (-ξ)).mpr hf
    simpa only [Circle.smul_def,Real.fourierChar_apply, mul_neg,neg_mul] using h
  rw [←actualExteriorConj.integral_comp_comm hI]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [actual_exterior_conj_complex_smul,←Complex.exp_conj]
  congr 2
  rw [inner_neg_right,map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring

theorem actual_ae_neg_comp {f g:V→W} (h:f=ᵐ[volume] g) :
    ∀ᵐ x:V ∂volume,f (-x)=g (-x) := by
  have hMP:=Measure.measurePreserving_neg (volume:Measure V)
  have hh:f=ᵐ[Measure.map (fun x:V=>-x) volume] g:=by rw [hMP.map_eq];exact h
  exact ae_eq_comp hMP.measurable.aemeasurable hh

def actualL2Reflection : H→ₗᵢ[ℂ]H :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x:V=>-x) (Measure.measurePreserving_neg volume)

theorem actual_L2_reflection_ae (f:H) :
    actualL2Reflection f=ᵐ[volume] fun x=>f (-x) :=
  Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_neg volume)

theorem actual_L2_Fourier_conj_reflection (f:H) :
    actualL2Fourier (actualExteriorConj.compLp f)=actualExteriorConj.compLp (actualL2Reflection (actualL2Fourier f)) := by
  let F:H≃ₗᵢ[ℂ]H:=actualL2Fourier
  let C:H→L[ℝ]H:=actualExteriorConj.compLpL 2 volume
  let R:H→ₗᵢ[ℂ]H:=actualL2Reflection
  have hD:DenseRange (fun s:S=>s.toLp 2 (volume:Measure V)):=actual_schwartz_dense_Lp 2 (by simp)
  have hA:Continuous (fun f:H=>F (C f)):=F.continuous.comp C.continuous
  have hB:Continuous (fun f:H=>C (R (F f))):=C.continuous.comp (R.continuous.comp F.continuous)
  change F (C f)=C (R (F f))
  apply hD.induction_on (p:=fun f=>F (C f)=C (R (F f))) f (isClosed_eq hA hB)
  intro s
  let u:V→W:=actualExteriorConj ∘ s
  have huI:Integrable u:=actualExteriorConj.integrable_comp s.integrable
  have hCu:C (s.toLp 2 volume)=ᵐ[volume] u := by
    filter_upwards [actualExteriorConj.coeFn_compLpL (s.toLp 2 volume),s.coeFn_toLp 2 volume] with x h1 h2
    change C (s.toLp 2 volume) x=_
    rw [h1,h2]
    rfl
  have hu2:MemLp u 2 volume:=(memLp_congr_ae hCu).mp (Lp.memLp _)
  have hCe:C (s.toLp 2 volume)=hu2.toLp u := Lp.ext (hCu.trans hu2.coeFn_toLp.symm)
  have hF1:F (hu2.toLp u)=ᵐ[volume] 𝓕 u:=actual_L2_fourier_L1_intersection u huI hu2
  have hF2:F (s.toLp 2 volume)=ᵐ[volume] 𝓕 (s:V→W):=actual_L2_fourier_L1_intersection s s.integrable (s.memLp 2 volume)
  have hFr:=actual_ae_neg_comp hF2
  rw [hCe]
  apply Lp.ext
  filter_upwards [hF1,actualExteriorConj.coeFn_compLpL (R (F (s.toLp 2 volume))),
    actual_L2_reflection_ae (F (s.toLp 2 volume)),hFr] with x h1 h2 h3 h4
  change F (hu2.toLp u) x=C (R (F (s.toLp 2 volume))) x
  rw [h1,h2]
  change 𝓕 u x=actualExteriorConj (R (F (s.toLp 2 volume)) x)
  rw [h3,h4]
  exact actual_fourier_exterior_conj s s.integrable x

#print axioms IwaniecMartin.actual_exterior_conj_complex_smul
#print axioms IwaniecMartin.actual_fourier_exterior_conj
#print axioms IwaniecMartin.actual_ae_neg_comp
#print axioms IwaniecMartin.actual_L2_reflection_ae
#print axioms IwaniecMartin.actual_L2_Fourier_conj_reflection
end IwaniecMartin
