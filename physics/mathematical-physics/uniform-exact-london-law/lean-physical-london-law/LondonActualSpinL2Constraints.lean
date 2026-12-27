import LondonActualSpinL2Sector
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter UniformSpace
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {S:Type*}[Fintype S][DecidableEq S][Nonempty S]
variable (μ:Measure LondonSpace)[IsAddHaarMeasure μ]

lemma londonSpinLp_sum_ae {T:Type*}(s:Finset T)(G:T→Lp ℂ 2 (londonManyMeasure μ S)):
    ∀ᵐq ∂londonManyMeasure μ S,((∑t∈s,G t):Lp ℂ 2 (londonManyMeasure μ S)) q=∑t∈s,G t q:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa only [Finset.sum_empty] using (Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=londonManyMeasure μ S))
  | @insert t s ht ih=>
      rw [Finset.sum_insert ht]
      filter_upwards [Lp.coeFn_add (G t) (∑t∈s,G t),ih] with q h1 h2
      rw [Finset.sum_insert ht]
      exact h1.trans (congrArg (fun w:ℂ=>G t q+w) h2)

lemma londonSpinLp_eq_zero_ae (G:Lp ℂ 2 (londonManyMeasure μ S)):
    G=0↔∀ᵐq ∂londonManyMeasure μ S,G q=0:=by
  constructor
  · intro h;rw [h];exact Lp.coeFn_zero ℂ 2 (londonManyMeasure μ S)
  · intro h;apply Lp.ext
    filter_upwards [h,Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=londonManyMeasure μ S)] with q hq hz
    exact hq.trans hz.symm

lemma londonSpinL2Exchange_ae (i j:S)(σ:S→Fin 2)(F:LondonSpinL2 μ S):
    ∀ᵐq ∂londonManyMeasure μ S,londonSpinL2Exchange μ i j σ F q=
      F (fun k=>σ (Equiv.swap i j k)) (londonSpatialPerm (Equiv.swap i j) q)+F σ q:=by
  let π:=Equiv.swap i j
  let G:=F (fun k=>σ (π k))
  let H:=londonSpinL2Spatial μ π G
  change ∀ᵐq ∂londonManyMeasure μ S,(H+F σ) q=G (londonSpatialPerm π q)+F σ q
  filter_upwards [Lp.coeFn_add H (F σ),
    Lp.coeFn_compMeasurePreserving G (londonSpinSpatialPreserving μ π)] with q h1 h2
  exact h1.trans (congrArg (fun z:ℂ=>z+F σ q) h2)

lemma londonSpinL2Eigen_ae (A:(S→Fin 2)→(S→Fin 2)→ℂ)(c:ℂ)(σ:S→Fin 2)(F:LondonSpinL2 μ S):
    ∀ᵐq ∂londonManyMeasure μ S,londonSpinL2Eigen μ A c σ F q=
      londonSpinMatrixAction A (fun t=>F t q) σ-c*F σ q:=by
  let G:=fun t:S→Fin 2=>A σ t•F t
  let H:=∑t:S→Fin 2,G t
  have hEq:londonSpinL2Eigen μ A c σ F=H-c•F σ:=by
    unfold londonSpinL2Eigen H G
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,londonSpinL2Coord_apply]
  rw [hEq]
  have hS:∀ᵐq ∂londonManyMeasure μ S,∀t:S→Fin 2,G t q=A σ t*F t q:=by
    rw [ae_all_iff]
    intro t
    exact Lp.coeFn_smul (A σ t) (F t)
  filter_upwards [Lp.coeFn_sub H (c•F σ),londonSpinLp_sum_ae μ Finset.univ G,Lp.coeFn_smul c (F σ),hS] with q h1 h2 h3 h4
  change _=(∑t:S→Fin 2,A σ t*F t q)-c*F σ q
  change (H-c•F σ) q=_
  rw [show (H-c•F σ) q=H q-(c•F σ) q from h1,h3]
  congr 1
  exact h2.trans (Finset.sum_congr rfl (fun t _=>h4 t))

/-- The kernel constraints and the conventional almost-everywhere
fermion/spin wavefunction relations are exactly equivalent, independent
of the choice of L² representative. -/
theorem londonSpinL2Sector_ae_iff (A:(S→Fin 2)→(S→Fin 2)→ℂ)(c:ℂ)(F:LondonSpinL2 μ S)
    (g:LondonRawSpinWave (S:=S))(hg:∀σ:S→Fin 2,∀ᵐq ∂londonManyMeasure μ S,F σ q=g q σ):
    F∈londonSpinL2Sector μ A c ↔ londonWeakFermionic μ g∧londonWeakSpinEigen μ A c g:=by
  rw [londonSpinL2Sector_mem]
  have hAll:∀ᵐq ∂londonManyMeasure μ S,∀t:S→Fin 2,F t q=g q t:=by rw [ae_all_iff];exact hg
  constructor
  · rintro ⟨ha,he⟩
    constructor
    · intro i j hij σ
      have hZ:∀ᵐq ∂londonManyMeasure μ S,londonSpinL2Exchange μ i j σ F q=0:=(londonSpinLp_eq_zero_ae μ _).1 (ha i j hij σ)
      filter_upwards [hZ,londonSpinL2Exchange_ae μ i j σ F,hg σ,
        (londonSpinSpatialPreserving μ (Equiv.swap i j)).quasiMeasurePreserving.ae (hg (fun k=>σ (Equiv.swap i j k)))] with q h0 h1 h2 h3
      rw [h0,h2,h3] at h1
      exact eq_neg_of_add_eq_zero_left h1.symm
    · intro σ
      have hZ:∀ᵐq ∂londonManyMeasure μ S,londonSpinL2Eigen μ A c σ F q=0:=(londonSpinLp_eq_zero_ae μ _).1 (he σ)
      filter_upwards [hZ,londonSpinL2Eigen_ae μ A c σ F,hAll] with q h0 h1 h2
      rw [h0,show (fun t=>F t q)=g q from funext h2,h2 σ] at h1
      exact sub_eq_zero.mp h1.symm
  · rintro ⟨ha,he⟩
    constructor
    · intro i j hij σ
      apply (londonSpinLp_eq_zero_ae μ _).2
      filter_upwards [ha i j hij σ,londonSpinL2Exchange_ae μ i j σ F,hg σ,
        (londonSpinSpatialPreserving μ (Equiv.swap i j)).quasiMeasurePreserving.ae (hg (fun k=>σ (Equiv.swap i j k)))] with q h0 h1 h2 h3
      rw [h1,h2,h3,h0,neg_add_cancel]
    · intro σ
      apply (londonSpinLp_eq_zero_ae μ _).2
      filter_upwards [he σ,londonSpinL2Eigen_ae μ A c σ F,hAll] with q h0 h1 h2
      rw [h1,show (fun t=>F t q)=g q from funext h2,h2 σ,h0,_root_.sub_self]

#print axioms londonSpinL2Sector_ae_iff
end
end LondonLower
