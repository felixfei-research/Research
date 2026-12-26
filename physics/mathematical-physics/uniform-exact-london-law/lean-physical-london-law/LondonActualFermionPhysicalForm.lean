import LondonActualPhysicalCoulomb
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S] {I:Type*} [Fintype I]

/-- The actual kinetic+Coulomb expectation on the complex
antisymmetric position/spin wave; no assigned-sector multiplier
or normalization replaces the physical Coulomb potential. -/
def londonFermionPhysicalForm (b:I→E)(y:S→E)(F:(S→E)→ℝ)(ζ:(S→Fin 2)→ℂ):ℝ:=
  (1/2:ℝ)*(∑s:S→Fin 2,∑i:S,∑j:I,
    ∫x:S→E,‖londonFermionSlope y F ζ x s i (b j)‖^2 ∂Measure.pi (fun _:S=>μ))+
  (∑s:S→Fin 2,∫x:S→E,‖londonFermionTrial y F ζ x s‖^2*londonPhysicalCoulombPotential y x ∂Measure.pi (fun _:S=>μ))

lemma london_form_admissible_nuclear (b:I→E)(F:(S→E)→ℝ)
    (hF:londonGroupFormAdmissible μ b F)(i:S):
    Integrable (fun x:S→E=> ‖x i‖⁻¹*(F x)^2) (Measure.pi (fun _:S=>μ)):=by
  let ν:=Measure.pi (fun _:S=>μ)
  have hA:=hF.2.2 i
  have hB:=hF.1.integrable_sq
  have H:= (hA.add hB).div_const 2
  apply H.mono'
  · exact (measurable_norm.comp (measurable_pi_apply i)).inv.aestronglyMeasurable.mul hB.1
  · apply Eventually.of_forall
    intro x
    rw [Real.norm_of_nonneg (by positivity :0≤‖x i‖⁻¹*(F x)^2)]
    have h1:2*‖x i‖⁻¹≤|1-2*‖x i‖⁻¹|+1:=by linarith [neg_le_abs (1-2*‖x i‖⁻¹)]
    have h2:=mul_le_mul_of_nonneg_right h1 (sq_nonneg (F x))
    change ‖x i‖⁻¹*(F x)^2≤(|1-2*‖x i‖⁻¹| *(F x)^2+(F x)^2)/2
    linarith

lemma london_form_full_neutral_integrable (b:I→E)(F:(S→E)→ℝ)
    (hF:londonGroupFormAdmissible μ b F)(y:S→E)(s:S→ℝ)
    (hs:∀i,0<s i)(hDist:∀(i j:S),i≠j→(s i≤‖y j-y i‖))
    (hSupp:∀x i,s i/10≤‖x i‖→F x=0):
    Integrable (fun x:S→E=>(F x)^2*londonFullNeutralPotential y x) (Measure.pi (fun _:S=>μ)):=by
  let ν:=Measure.pi (fun _:S=>μ)
  have hI:∀i j:S,i≠j→Integrable (fun x:S→E=>(F x)^2*londonNeutralPairPotential (y j-y i) (x i) (x j)) ν:=by
    intro i j hn
    have h1:=hDist i j hn
    have h2:s j≤‖y j-y i‖:=by simpa [norm_sub_rev] using hDist j i hn.symm
    have H:=(london_supported_neutral_cross_integrable μ F F hF.1 hF.1 s hSupp (y j-y i) ((hs i).trans_le h1) i j h1 h2).1
    simpa [pow_two] using H
  have K:Integrable (fun x:S→E=>(1/2:ℝ)*(∑i:S,∑j∈Finset.univ.erase i,(F x)^2*londonNeutralPairPotential (y j-y i) (x i) (x j))) ν:=
    (integrable_finset_sum Finset.univ (fun i _=>integrable_finset_sum (Finset.univ.erase i) (fun j hj=>hI i j (Finset.mem_erase.mp hj).1.symm))).const_mul _
  convert K using 1
  funext x
  unfold londonFullNeutralPotential
  simp_rw [←Finset.mul_sum]
  ring

lemma london_assigned_one_body_split (b:I→E)(F:(S→E)→ℝ)(hF:londonGroupFormAdmissible μ b F):
    londonOneBodyForm μ b F=(1/2:ℝ)*(∑i:S,∑j:I,∫x:S→E,(londonSiteSlope F x i (b j))^2 ∂Measure.pi (fun _:S=>μ))-
      (∑i:S,∫x:S→E,‖x i‖⁻¹*(F x)^2 ∂Measure.pi (fun _:S=>μ))+
      (Fintype.card S:ℝ)/2*(∫x:S→E,(F x)^2 ∂Measure.pi (fun _:S=>μ)):=by
  let ν:=Measure.pi (fun _:S=>μ)
  let A:=fun i:S=>fun x:S→E=>∑j:I,(londonSiteSlope F x i (b j))^2
  let B:=fun i:S=>fun x:S→E=>‖x i‖⁻¹*(F x)^2
  let C:=fun x:S→E=>(F x)^2
  have hA:∀i:S,Integrable (A i) ν:=fun i=>integrable_finset_sum Finset.univ (fun j _=>(hF.2.1 i j).integrable_sq)
  have hB:∀i:S,Integrable (B i) ν:=fun i=>london_form_admissible_nuclear μ b F hF i
  have hC:Integrable C ν:=hF.1.integrable_sq
  have hEq:londonOneBodyBilinearDensity b F F=(fun x:S→E=>(1/2:ℝ)*(∑i:S,(A i x+C x-2*B i x))):=by
    funext x
    unfold londonOneBodyBilinearDensity
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    unfold A B C
    simp only [pow_two]
    ring
  have hS:∀i∈(Finset.univ:Finset S),Integrable (fun x=>A i x+C x-2*B i x) ν:=by
    intro i _
    exact ((hA i).add hC).sub ((hB i).const_mul 2)
  have hEach:∀i:S,(∫x:S→E,A i x+C x-2*B i x ∂ν)=
      (∑j:I,∫x:S→E,(londonSiteSlope F x i (b j))^2 ∂ν)+(∫x,C x ∂ν)-2*(∫x,B i x ∂ν):=by
    intro i
    have h1:Integrable (fun x=>A i x+C x) ν:=(hA i).add hC
    rw [integral_sub h1 ((hB i).const_mul 2),integral_add (hA i) hC,integral_const_mul]
    unfold A
    rw [integral_finset_sum Finset.univ (fun j _=>(hF.2.1 i j).integrable_sq)]
  unfold londonOneBodyForm
  rw [hEq,integral_const_mul,integral_finset_sum Finset.univ hS]
  simp_rw [hEach]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,←Finset.mul_sum,nsmul_eq_mul]
  unfold B C
  ring

/-- Exact full physical energy gate for localized assigned spatial
waves. The prior support geometry, atomic one-body form, and literal
neutral interactions become the genuine antisymmetric spin-position
Hamiltonian expectation. Integrability of the true Coulomb factors
is derived from the existing physical form admissibility and site
separation, not separately assumed. -/
theorem actual_london_fermion_full_physical_form
    (b:I→E)(y:S→E)(s:S→ℝ)(hs:∀i,0<s i)
    (hDist:∀(i j:S),i≠j→(s i≤‖y j-y i‖))
    (F:(S→E)→ℝ)(hF:londonGroupFormAdmissible μ b F)
    (hSupp:∀x i,s i/10≤‖x i‖→F x=0)
    (hD:∀ᵐx:S→E ∂Measure.pi (fun _:S=>μ),∀i:S,∀j:I,DifferentiableAt ℝ
       (fun t:ℝ=>F (londonSiteLine x i (b j) t)) 0)
    (ζ:(S→Fin 2)→ℂ):
    londonFermionPhysicalForm μ b y F ζ =
      (∑s:S→Fin 2,‖ζ s‖^2)*(londonOneBodyForm μ b F+
      (∫x:S→E,(F x)^2*londonFullNeutralPotential y x ∂Measure.pi (fun _:S=>μ))-
      (Fintype.card S:ℝ)/2*(∫x:S→E,(F x)^2 ∂Measure.pi (fun _:S=>μ))) :=by
  let ν:=Measure.pi (fun _:S=>μ)
  let r:=fun i:S=>s i/10
  let U:=fun x:S→E=>londonFullNeutralPotential y x
  have hsep:∀(i j:S),i≠j→(r i+r j<‖y i-y j‖):=by
    intro i j hn
    have h1:s i≤‖y i-y j‖:=by simpa [norm_sub_rev] using hDist i j hn
    have h2:=hDist j i hn.symm
    unfold r
    linarith [hs i]
  have hN:∀i:S,Integrable (fun x:S→E=>‖x i‖⁻¹*(F x)^2) ν:=london_form_admissible_nuclear μ b F hF
  have hSum:Integrable (fun x:S→E=>∑i:S,‖x i‖⁻¹*(F x)^2) ν:=integrable_finset_sum Finset.univ (fun i _=>hN i)
  have hU:Integrable (fun x:S→E=>(F x)^2*U x) ν:=london_form_full_neutral_integrable μ b F hF y s hs hDist hSupp
  have hI:Integrable (fun x:S→E=>(F x)^2*(-(∑i:S,‖x i‖⁻¹)+U x)) ν:=by
    convert hU.sub hSum using 1
    funext x
    simp only [Pi.sub_apply,←Finset.sum_mul]
    ring
  have hV:=(actual_london_fermion_coulomb_isometry μ y r (fun i j h=>(hsep i j h).le) F hSupp ζ hI).2
  have hK:=(actual_london_fermion_kinetic_isometry μ b y r hsep F hSupp ζ hD hF.2.1).2
  have hA:=london_assigned_one_body_split μ b F hF
  unfold londonFermionPhysicalForm
  rw [hV,hK,hA]
  have hIeq:(∫x:S→E,(F x)^2*(-(∑i:S,‖x i‖⁻¹)+U x) ∂ν)=
    (∫x:S→E,(F x)^2*U x ∂ν)-(∑i:S,∫x:S→E,‖x i‖⁻¹*(F x)^2 ∂ν):=by
    have H:(fun x:S→E=>(F x)^2*(-(∑i:S,‖x i‖⁻¹)+U x))=
      (fun x:S→E=>(F x)^2*U x-(∑i:S,‖x i‖⁻¹*(F x)^2)):=by funext x;rw [←Finset.sum_mul];ring
    rw [H,integral_sub hU hSum,integral_finset_sum Finset.univ (fun i _=>hN i)]
  change _ + (∑s:S→Fin 2,‖ζ s‖^2)*(∫x:S→E,(F x)^2*(-(∑i:S,‖x i‖⁻¹)+U x) ∂ν)=_
  rw [hIeq]
  unfold U
  ring

#print axioms actual_london_fermion_full_physical_form
end
end LondonLower
