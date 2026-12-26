import LondonActualPhysicalDipoleKernelBound
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 20000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S ι:Type*} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]

def londonPhysicalTruncatedDipole (T:S×Fin 3→S×Fin 3→ℝ)(χ:S×Fin 3→E→ℝ)(s t:S)(p:E×E):ℝ:=
  ∑k:Fin 3,∑l:Fin 3,χ (s,k) p.1*T (s,k) (t,l)*χ (t,l) p.2

lemma london_physical_dipole_matrix_factor (u:S→Option ι→Lp ℝ 2 μ)
    (χ:S×Fin 3→E→ℝ)(hχ:∀a,Measurable (χ a))(ell:S→ℝ)(hEll:∀s,0≤ell s)
    (hB:∀a x,|χ a x|≤ell a.1)
    (T:S×Fin 3→S×Fin 3→ℝ)(s t:S)(i j:ι):
    let L:=fun a:S×Fin 3=>londonBoundedScalarL2 μ (χ a) (hχ a) (hEll a.1) (hB a) (u a.1 none)
    londonSiteLocalPairMatrix μ (fun s i x=>u s i x) (londonPhysicalTruncatedDipole T χ s t) s t none none (some i) (some j)=
      ∑k:Fin 3,∑l:Fin 3,⟪L (s,k),u s (some i)⟫_ℝ*T (s,k) (t,l)*⟪L (t,l),u t (some j)⟫_ℝ:=by
  intro L
  let F:=fun (a:S×Fin 3) (z:ι) (x:E)=>χ a x*u a.1 none x*u a.1 (some z) x
  have hF(a:S×Fin 3)(z:ι):(fun x:E=>L a x*u a.1 (some z) x)=ᶠ[ae μ] F a z:=by
    filter_upwards [(london_bounded_scalar_multiplier_memLp μ (χ a) (hχ a) (hEll a.1) (hB a) (u a.1 none)).coeFn_toLp] with x hx
    change L a x=_ at hx
    simp only [F,hx,smul_eq_mul]
  have hI(a:S×Fin 3)(z:ι):Integrable (F a z) μ:=
    ((Lp.memLp (L a)).integrable_mul (Lp.memLp (u a.1 (some z)))).congr (hF a z)
  have hEq(a:S×Fin 3)(z:ι):(∫x:E,F a z x ∂μ)=⟪L a,u a.1 (some z)⟫_ℝ:=by
    rw [←integral_congr_ae (hF a z),london_l2_mass_pairing]
  let G:=fun (k l:Fin 3) (p:E×E)=>T (s,k) (t,l)*(F (s,k) i p.1*F (t,l) j p.2)
  have hG(k l:Fin 3):Integrable (G k l) (μ.prod μ):=((hI (s,k) i).mul_prod (hI (t,l) j)).const_mul _
  unfold londonSiteLocalPairMatrix
  rw [show (fun p:E×E=>londonPhysicalTruncatedDipole T χ s t p*(u s none p.1*u s (some i) p.1)*(u t none p.2*u t (some j) p.2))=
      (fun p:E×E=>∑k:Fin 3,∑l:Fin 3,G k l p) by
    funext p;unfold londonPhysicalTruncatedDipole
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl;intro k _
    apply Finset.sum_congr rfl;intro l _
    unfold G F;ring]
  rw [integral_finset_sum _ (fun k _=>integrable_finset_sum _ (fun l _=>hG k l))]
  simp_rw [integral_finset_sum _ (fun l _=>hG _ l)]
  apply Finset.sum_congr rfl;intro k _
  apply Finset.sum_congr rfl;intro l _
  unfold G
  rw [integral_const_mul,integral_prod_mul,hEq,hEq]
  ring

/-- Genuine bounded two-site dipole multiplication matrix is exactly
the Hessian pulled back through one-site physical transition moments.
The norm estimate is uniform in number of sites and Galerkin modes. -/
theorem actual_london_physical_dipole_kernel_bound (home:ι→S)
    (u:S→Option ι→Lp ℝ 2 μ)(hOrtho:∀s t z,⟪u s t,u s z⟫_ℝ=if t=z then 1 else 0)
    (χ:S×Fin 3→E→ℝ)(hχ:∀a,Measurable (χ a))(ell:S→ℝ)(hEll:∀s,0≤ell s)
    (hB:∀a x,|χ a x|≤ell a.1)(w:S→ℝ)(hw:∀s,0≤w s){σ C:ℝ}
    (hσ0:0≤σ)(hσ:∀s,w s*(ell s)^2≤σ)(hC:0≤C)
    (T:S×Fin 3→S×Fin 3→ℝ)(hZero:∀a b:S×Fin 3,a.1=b.1→T a b=0)
    (hSym:∀a b,T a b=T b a)
    (hT:∀p q,|tensorPair T p q|≤C*Real.sqrt (weightedSq (fun a:S×Fin 3=>w a.1) p)*
      Real.sqrt (weightedSq (fun a:S×Fin 3=>w a.1) q)):
    let K:=londonPhysicalModePairK μ home (fun s i x=>u s i x) (londonPhysicalTruncatedDipole T χ)
    (∀i j,K i j=K j i) ∧ (∀p q,|tensorPair K p q|≤3*C*σ*Real.sqrt (euclidSq p)*Real.sqrt (euclidSq q)):=by
  intro K
  let L:=fun a:S×Fin 3=>londonBoundedScalarL2 μ (χ a) (hχ a) (hEll a.1) (hB a) (u a.1 none)
  let d:=fun i k=>⟪L (home i,k),u (home i) (some i)⟫_ℝ
  have hK:K=londonModeDipoleKernel home T d:=by
    funext i j
    by_cases H:home i=home j
    · have Z(k l:Fin 3):T (home i,k) (home j,l)=0:=hZero (home i,k) (home j,l) H
      simp only [K,londonPhysicalModePairK,if_pos H,londonModeDipoleKernel,Z,mul_zero,zero_mul,Finset.sum_const_zero]
    · unfold K londonPhysicalModePairK
      rw [if_neg H,london_physical_dipole_matrix_factor μ u χ hχ ell hEll hB T]
      rfl
  rw [hK]
  constructor
  · intro i j
    unfold londonModeDipoleKernel
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro k _
    apply Finset.sum_congr rfl;intro l _
    rw [hSym (home i,l) (home j,k)]
    ring
  · intro p q
    rw [london_mode_dipole_pullback]
    have hp:=actual_london_physical_mode_dipole_pull_bound μ home u hOrtho χ hχ ell hEll hB w hw hσ p
    have hq:=actual_london_physical_mode_dipole_pull_bound μ home u hOrtho χ hχ ell hEll hB w hw hσ q
    have hLim(p:ι→ℝ):Real.sqrt (3*σ*euclidSq p)=Real.sqrt (3*σ)*Real.sqrt (euclidSq p):=
      Real.sqrt_mul (by positivity) _
    change weightedSq (fun a:S×Fin 3=>w a.1) (londonModeDipolePull home d p)≤_ at hp
    change weightedSq (fun a:S×Fin 3=>w a.1) (londonModeDipolePull home d q)≤_ at hq
    have H:=hT (londonModeDipolePull home d p) (londonModeDipolePull home d q)
    refine H.trans ?_
    have Hmul:=mul_le_mul (Real.sqrt_le_sqrt hp) (Real.sqrt_le_sqrt hq) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [hLim,hLim] at Hmul
    calc
      _=C*(Real.sqrt (weightedSq (fun a:S×Fin 3=>w a.1) (londonModeDipolePull home d p))*
        Real.sqrt (weightedSq (fun a:S×Fin 3=>w a.1) (londonModeDipolePull home d q))):=by ring
      _≤C*((Real.sqrt (3*σ)*Real.sqrt (euclidSq p))*(Real.sqrt (3*σ)*Real.sqrt (euclidSq q))):=mul_le_mul_of_nonneg_left Hmul hC
      _=_:=by
        rw [show (Real.sqrt (3*σ)*Real.sqrt (euclidSq p))*(Real.sqrt (3*σ)*Real.sqrt (euclidSq q))=
          (Real.sqrt (3*σ))^2*Real.sqrt (euclidSq p)*Real.sqrt (euclidSq q) by ring,Real.sq_sqrt (by positivity)]
        ring

#print axioms actual_london_physical_dipole_kernel_bound
end
end LondonLower
