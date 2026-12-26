import LondonActualPhysicalDipoleReadout

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Metric Module
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S]

def londonDipolePairForm (coord:E→Fin 3→ℝ)(F G:E→Fin 3→ℝ):ℝ:=
  (2*Real.pi)*(∫ξ,londonLongitudinalPair (coord ξ) (londonFourierComponent μ coord F ξ)
    (londonFourierComponent μ coord G ξ) ∂μ)

def londonHessianSitePair (coord:E→Fin 3→ℝ)(y:S→E)(p:S×Fin 3→ℝ)(i j:S):ℝ:=
  ∑k,∑l,p (i,k)*londonHessianTensor coord y (i,k) (j,l)*p (j,l)

lemma actual_london_site_pair_sum (coord:E→Fin 3→ℝ)(y:S→E)(p:S×Fin 3→ℝ):
    (∑i,∑j,londonHessianSitePair coord y p i j)=tensorPair (londonHessianTensor coord y) p p:=by
  unfold londonHessianSitePair tensorPair
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

/-- Literal full dipole field decomposes into self terms plus one half
the off-site Hessian tensor. Only the physical two-blob off-diagonal
harmonic/IBP identity is supplied per pair, not the global splitting. -/
theorem actual_london_dipole_split (coord:E→Fin 3→ℝ)(ζ:E→ℝ)(y:S→E)(s:S→ℝ)(p:S×Fin 3→ℝ)
    (hInt:∀ξ k i,Integrable (fun x=>(londonOneDipoleField ζ y s p i x k:ℂ)*
      Complex.exp (-Complex.I*((∑ j,coord x j*coord ξ j):ℝ))) μ)
    (hPair:∀i j,Integrable (fun ξ=>londonLongitudinalPair (coord ξ)
      (londonFourierComponent μ coord (londonOneDipoleField ζ y s p i) ξ)
      (londonFourierComponent μ coord (londonOneDipoleField ζ y s p j) ξ)) μ)
    (hHarm:∀i j,i≠j→londonDipolePairForm μ coord
      (londonOneDipoleField ζ y s p i) (londonOneDipoleField ζ y s p j)=
      (1/2:ℝ)*londonHessianSitePair coord y p i j):
    londonFourierCoulomb μ coord (londonDipoleField ζ y s p)=
      (∑i,londonFourierCoulomb μ coord (londonOneDipoleField ζ y s p i))+
      (1/2:ℝ)*tensorPair (londonHessianTensor coord y) p p:=by
  let F:=fun i=>londonOneDipoleField ζ y s p i
  have hE:londonFourierCoulomb μ coord (londonDipoleField ζ y s p)=
      ∑i,∑j,londonDipolePairForm μ coord (F i) (F j):=
    actual_london_fourier_energy_expand μ coord F hInt hPair
  have hT(i j:S):londonDipolePairForm μ coord (F i) (F j)=
    (if i=j then londonFourierCoulomb μ coord (F i) else 0)+
      (1/2:ℝ)*londonHessianSitePair coord y p i j:=by
    by_cases h:i=j
    · subst j
      simp [londonDipolePairForm,londonFourierCoulomb,actual_london_longitudinal_pair_self,
        londonHessianSitePair,londonHessianTensor]
    · simp [h,hHarm i j h,F]
  rw [hE]
  simp_rw [hT]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum]
  have H(i:S):(∑j,if i=j then londonFourierCoulomb μ coord (F i) else 0)=londonFourierCoulomb μ coord (F i):=by
    classical simp
  simp_rw [H]
  rw [actual_london_site_pair_sum]

/-- Analytic physical input remains explicitly per Fourier field and
each two-blob interaction; no global weighted bound is assumed. -/
structure LondonPhysicalDipoleInputs (coord:E→Fin 3→ℝ)(ζ:E→ℝ)(y:S→E)(s:S→ℝ):Prop where
  full : ∀p,LondonFourierReadout μ coord (londonDipoleField ζ y s p)
  one : ∀p i,LondonFourierReadout μ coord (londonOneDipoleField ζ y s p i)
  componentInt : ∀ p ξ k i,Integrable (fun x=>(londonOneDipoleField ζ y s p i x k:ℂ)*
      Complex.exp (-Complex.I*((∑ j,coord x j*coord ξ j):ℝ))) μ
  pairInt : ∀p i j,Integrable (fun ξ=>londonLongitudinalPair (coord ξ)
      (londonFourierComponent μ coord (londonOneDipoleField ζ y s p i) ξ)
      (londonFourierComponent μ coord (londonOneDipoleField ζ y s p j) ξ)) μ
  harmonicPair : ∀ p i j,i≠j→londonDipolePairForm μ coord
      (londonOneDipoleField ζ y s p i) (londonOneDipoleField ζ y s p j)=
      (1/2:ℝ)*londonHessianSitePair coord y p i j

/-- Literal physical negative Coulomb Hessian at arbitrarily separated
sites has the critical r^{-3} dimension-independent weighted bilinear
bound. Uses actual normalized 3D blob dilation, exact field L², true
Fourier projection and global pair expansion. Only classical
Plancherel, Fourier integrability and the per-pair harmonic/IBP
identity are supplied. -/
theorem actual_london_physical_weighted_dipole (hDim:Module.finrank ℝ E=3)
    (coord:E→Fin 3→ℝ)(ζ:E→ℝ)(y:S→E)(s:S→ℝ)
    (hs:∀i,0<s i)(hSep:∀i j,i≠j→s i≤dist (y i) (y j))
    (hζ:∀z,1≤‖z‖→ζ z=0)(hInt:Integrable (fun x=>(ζ x)^2) μ)
    (hAnalytic:LondonPhysicalDipoleInputs μ coord ζ y s)(p q:S×Fin 3→ℝ):
    let w:=fun u:S×Fin 3=>(s u.1^3)⁻¹
    |tensorPair (londonHessianTensor coord y) p q|≤
      (256*Real.pi*(∫x,(ζ x)^2 ∂μ))*Real.sqrt (weightedSq w p)*Real.sqrt (weightedSq w q):=by
  let C:=(2*Real.pi)*(64*(∫x,(ζ x)^2 ∂μ))
  let w:=fun u:S×Fin 3=>(s u.1^3)⁻¹
  let D:=fun p=>londonFourierCoulomb μ coord (londonDipoleField ζ y s p)
  let self:=fun p=>∑i,londonFourierCoulomb μ coord (londonOneDipoleField ζ y s p i)
  have hC:0≤C:=by
    have h:=integral_nonneg (fun x=>sq_nonneg (ζ x)) (μ:=μ)
    unfold C
    positivity
  have hB(p:S×Fin 3→ℝ): (0≤D p ∧ D p≤C*weightedSq w p) ∧
      0≤self p ∧ self p≤C*weightedSq w p:=
    actual_london_dipole_full_self_bounds μ hDim coord ζ y s p hs hSep hζ hInt
      (hAnalytic.full p) (hAnalytic.one p)
  have hE(p:S×Fin 3→ℝ):D p=self p+(1/2:ℝ)*tensorPair (londonHessianTensor coord y) p p:=
    actual_london_dipole_split μ coord ζ y s p (hAnalytic.componentInt p)
      (hAnalytic.pairInt p) (hAnalytic.harmonicPair p)
  have hQ:=actual_dipole_offdiagonal_quad w (londonHessianTensor coord y) D self
    (fun p=>(hB p).1) (fun p=>(hB p).2) hE
  have hW:∀u,0<w u:=fun u=>inv_pos.mpr (pow_pos (hs u.1) _)
  have H:=actual_weighted_tensor_bilinear w (londonHessianTensor coord y) hW
    (mul_nonneg (by norm_num:0≤(2:ℝ)) hC) (actual_london_hessian_symm coord y) hQ p q
  apply H.trans_eq
  unfold C
  ring

#print axioms actual_london_site_pair_sum
#print axioms actual_london_dipole_split
#print axioms actual_london_physical_weighted_dipole
end
end LondonLower
