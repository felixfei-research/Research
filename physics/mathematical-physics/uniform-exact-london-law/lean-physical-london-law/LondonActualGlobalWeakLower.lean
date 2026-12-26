import LondonActualGlobalWeakEnergyLimit
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][MeasurableSpace E][BorelSpace E][FiniteDimensional ℝ E]
variable (μ:Measure E)[IsAddHaarMeasure μ]
variable {S I:Type*}[Fintype S][DecidableEq S][Fintype I][DecidableEq I]

lemma london_compact_literal_energy_split (hDim:Module.finrank ℝ E=3)(b:I→E)(y:S→E)
    (g:(S→E)→(S→Fin 2)→ℂ)
    (hg:∀σ,ContDiff ℝ 1 (fun q=>g q σ))(hgS:∀σ,HasCompactSupport (fun q=>g q σ)):
    let ν:=londonManyMeasure μ S
    londonSpinfulLiteralEnergy μ b (londonLiteralCoulombPotential y) g=
      (1/2:ℝ)*(∑σ:S→Fin 2,∑i:S,∑j:I,∫q,‖fderiv ℝ (fun x=>g x σ) q (Pi.single i (b j))‖^2 ∂ν)+
      ∑σ:S→Fin 2,∫q,londonLiteralCoulombPotential y q*‖g q σ‖^2 ∂ν:=by
  intro ν
  unfold londonSpinfulLiteralEnergy londonLiteralComplexEnergyDensity
  have H(σ:S→Fin 2):(∫q,(1/2:ℝ)*(∑i:S,∑j:I,‖londonComplexSiteSlope (fun x=>g x σ) q i (b j)‖^2)+
      londonLiteralCoulombPotential y q*‖g q σ‖^2 ∂ν)=
      (1/2:ℝ)*(∑i:S,∑j:I,∫q,‖londonComplexSiteSlope (fun x=>g x σ) q i (b j)‖^2 ∂ν)+
      (∫q,londonLiteralCoulombPotential y q*‖g q σ‖^2 ∂ν):=by
    have hi(i:S)(j:I):Integrable (fun q=>‖londonComplexSiteSlope (fun x=>g x σ) q i (b j)‖^2) ν:=
      actual_london_complex_kinetic_integrable μ _ (hg σ) (hgS σ) i (b j)
    have hK:Integrable (fun q=>∑i:S,∑j:I,‖londonComplexSiteSlope (fun x=>g x σ) q i (b j)‖^2) ν:=
      integrable_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>hi i j))
    have hV:Integrable (fun q=>londonLiteralCoulombPotential y q*‖g q σ‖^2) ν:=by
      simpa only [zero_add] using (actual_london_complex_coulomb_integrable μ hDim (fun q=>g q σ) (hg σ).continuous (hgS σ) y (fun _:S=>(0:E))).2.2
    rw [integral_add (hK.const_mul _) hV,integral_const_mul,integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>hi i j))]
    simp_rw [integral_finset_sum _ (fun j _=>hi _ j)]
  have HD(σ:S→Fin 2)(q:S→E)(i:S)(j:I):londonComplexSiteSlope (fun x=>g x σ) q i (b j)=fderiv ℝ (fun x=>g x σ) q (Pi.single i (b j)):=london_complex_site_slope_fderiv _ (hg σ) q i (b j)
  change (∑σ:S→Fin 2,∫q,(1/2:ℝ)*(∑i:S,∑j:I,‖londonComplexSiteSlope (fun x=>g x σ) q i (b j)‖^2)+londonLiteralCoulombPotential y q*‖g q σ‖^2 ∂ν)=_
  simp_rw [H,HD]
  rw [Finset.sum_add_distrib,Finset.mul_sum]

/-- Exact physical compact-to-weak approximation, including arbitrary
specified spin eigenspace, both norm and full Coulomb energy. -/
theorem actual_london_closed_spin_energy_approx [Nonempty S][Nonempty I]
    (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)(y:S→E)
    (U:LondonPhysicalWeakSpinData (S:=S) μ b)
    (A:(S→Fin 2)→(S→Fin 2)→ℂ)(c:ℂ)
    (hAnti:londonWeakFermionic μ U.wave)(hEigen:londonWeakSpinEigen μ A c U.wave):
    ∃g:ℕ→(S→E)→(S→Fin 2)→ℂ,
      (∀n σ,ContDiff ℝ 1 (fun q=>g n q σ)∧HasCompactSupport (fun q=>g n q σ))∧
      (∀n:ℕ,∀i j:S,i≠j→∀q σ,g n (fun k=>q (Equiv.swap i j k)) (fun k=>σ (Equiv.swap i j k))= -g n q σ)∧
      (∀n q σ,londonSpinMatrixAction A (g n q) σ=c*g n q σ)∧
      (∀σ,Integrable (fun q=>londonLiteralCoulombPotential y q*‖U.wave q σ‖^2) (londonManyMeasure μ S))∧
      Tendsto (fun n=>londonSpinfulMass μ (g n)) atTop (𝓝 (londonSpinfulMass μ U.wave)) ∧
      Tendsto (fun n=>londonSpinfulLiteralEnergy μ b (londonLiteralCoulombPotential y) (g n)) atTop
        (𝓝 (londonWeakSpinfulEnergy μ b y U)):=by
  let ν:=londonManyMeasure μ S
  let ε:=fun n:ℕ=>((n:ℝ)+1)⁻¹
  have hε(n:ℕ):0<ε n:=by unfold ε;positivity
  have hεT:Tendsto ε atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  choose g hg hA hE hF hG using fun n:ℕ=>actual_london_global_spin_sector_H1_dense μ b U A c hAnti hEigen (hε n)
  have hW(σ:S→Fin 2):Tendsto (fun n=>∫q,‖g n q σ-U.wave q σ‖^2 ∂ν) atTop (𝓝 0):=
    squeeze_zero (fun n=>integral_nonneg (fun q=>sq_nonneg _)) (fun n=>(hF n σ).le) hεT
  have hD(σ:S→Fin 2)(i:S)(j:I):Tendsto (fun n=>∫q,‖fderiv ℝ (fun x=>g n x σ) q (Pi.single i (b j))-U.slopes q σ i j‖^2 ∂ν) atTop (𝓝 0):=
    squeeze_zero (fun n=>integral_nonneg (fun q=>sq_nonneg _)) (fun n=>(hG n σ i j).le) hεT
  have hMass(σ:S→Fin 2):Tendsto (fun n=>∫q,‖g n q σ‖^2 ∂ν) atTop (𝓝 (∫q,‖U.wave q σ‖^2 ∂ν)):=
    london_L2_square_limit_complex ν _ (U.wave_memLp σ) _ (fun n=>(hg n σ).1.continuous.memLp_of_hasCompactSupport (hg n σ).2) (hW σ)
  have hKin(σ:S→Fin 2)(i:S)(j:I):
      Tendsto (fun n=>∫q,‖fderiv ℝ (fun x=>g n x σ) q (Pi.single i (b j))‖^2 ∂ν)
        atTop (𝓝 (∫q,‖U.slopes q σ i j‖^2 ∂ν)):=by
    apply london_L2_square_limit_complex ν _ (U.slopes_memLp σ i j) _ ?_ (hD σ i j)
    intro n
    exact (((hg n σ).1.continuous_fderiv le_rfl).clm_apply continuous_const).memLp_of_hasCompactSupport
      (((hg n σ).2.fderiv ℝ).comp_left (g:=fun A:(S→E)→L[ℝ]ℂ=>A (Pi.single i (b j))) (by simp))
  have hPot(σ:S→Fin 2):=actual_london_full_Coulomb_limit μ hDim b y _ (U.wave_memLp σ)
    (fun i j q=>U.slopes q σ i j) (U.slopes_memLp σ) (fun n q=>g n q σ)
    (fun n=>(hg n σ).1) (fun n=>(hg n σ).2) (hW σ) (hD σ)
  refine ⟨g,hg,hA,hE,fun σ=>(hPot σ).1,?_,?_⟩
  · exact tendsto_finset_sum Finset.univ (fun σ _=>hMass σ)
  · have HK:=tendsto_finset_sum Finset.univ (fun σ _=>tendsto_finset_sum Finset.univ (fun i _=>tendsto_finset_sum Finset.univ (fun j _=>hKin σ i j)))
    have HP:=tendsto_finset_sum Finset.univ (fun σ _=>(hPot σ).2)
    have H:=(HK.const_mul (1/2:ℝ)).add HP
    convert H using 1
    funext n
    exact london_compact_literal_energy_split μ hDim b y (g n) (fun σ=>(hg n σ).1) (fun σ=>(hg n σ).2)

/-- Full uniform London lower bound on the actual distributional
H¹ domain in every specified nonempty or empty spin eigenspace. -/
theorem actual_london_global_uniform_C6_weak_lower
    (hDim:Module.finrank ℝ E=3)(hVolume:μ.real (ball (0:E) 1)=4*Real.pi/3)
    (b:OrthonormalBasis (Fin 3) ℝ E)(e₀:E)(he₀:‖e₀‖=1){τ:ℝ}(hτ:0<τ):
    ∃R₀:ℝ,1<R₀∧∀(S:Type v)[Fintype S][DecidableEq S][Nonempty S],
    ∀(y:S→E)(R:ℝ),R₀≤R→(∀i:S,∃j:S,j≠i)→
    (∀i j:S,i≠j→R≤dist (y i) (y j))→
    ∀(U:LondonPhysicalWeakSpinData (S:=S) μ b)(A:(S→Fin 2)→(S→Fin 2)→ℂ)(c:ℂ),
    londonWeakFermionic μ U.wave→londonWeakSpinEigen μ A c U.wave→
    let m:=londonSpinfulMass μ U.wave
    let C6:=londonActualCanonicalC6 μ hDim b e₀ he₀
    let W6:=londonWeight (fun i j=>dist (y i) (y j));
    -(C6+τ)*W6*m≤londonWeakSpinfulEnergy μ b y U+(Fintype.card S:ℝ)/2*m:=by
  obtain ⟨R₀,hR₀,H⟩:=actual_london_global_uniform_C6_lower μ hDim hVolume b e₀ he₀ hτ
  refine ⟨R₀,hR₀,?_⟩
  intro S _ _ _ y R hR hOther hSep U A c hAnti hEigen m C6 W6
  obtain ⟨g,hg,hA,hE,hPot,hM,hEn⟩:=actual_london_closed_spin_energy_approx μ hDim b y U A c hAnti hEigen
  have hI(n:ℕ):-(C6+τ)*W6*londonSpinfulMass μ (g n)≤
      londonSpinfulLiteralEnergy μ b (londonLiteralCoulombPotential y) (g n)+(Fintype.card S:ℝ)/2*londonSpinfulMass μ (g n):=
    H S y R hR hOther hSep (g n) (fun σ=>(hg n σ).1) (fun σ=>(hg n σ).2) (hA n)
  exact le_of_tendsto_of_tendsto (hM.const_mul (-(C6+τ)*W6))
    (hEn.add (hM.const_mul ((Fintype.card S:ℝ)/2))) (Eventually.of_forall hI)

#print axioms actual_london_closed_spin_energy_approx
#print axioms actual_london_global_uniform_C6_weak_lower
end
end LondonLower
