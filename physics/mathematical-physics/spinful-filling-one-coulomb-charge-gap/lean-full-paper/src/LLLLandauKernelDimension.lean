import LLLLandauFourierComplete
import LLLLandauThetaKernel
namespace LLLCharge
noncomputable section
open MeasureTheory Complex Set Filter
open scoped Topology ENNReal

theorem landau_square_fourier_unique {a L : ℝ} (hL : 0<L) (hd : a*L=2*Real.pi)
    (u : LandauL2 L)
    (hcoef : ∀ k : ℤ, landauCoeff L a k u =ᵐ[landauLineMeasure L] 0) :
    u=0 := by
  have hu := (Lp.stronglyMeasurable u).measurable
  have hI := (memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)
  have hslice := hI.prod_right_ae
  have hc : ∀ᵐ x ∂landauLineMeasure L, ∀ k : ℤ, landauCoeff L a k u x=0 :=
    ae_all_iff.mpr hcoef
  have E : ∀ᵐ x ∂landauLineMeasure L, ∀ᵐ y ∂landauLineMeasure L, u (x,y)=0 := by
    filter_upwards [hslice,hc] with x hx hco
    have hm : Measurable (fun y=>u (x,y)) := hu.comp (measurable_const.prodMk measurable_id)
    have hLp := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hx
    exact landau_interval_fourier_unique hL hd hm hLp hco
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  exact (Measure.ae_prod_iff_ae_ae (hu (measurableSet_singleton (0:ℂ)))).mpr E

theorem landau_kernel_zero_means {a L : ℝ} {M : ℕ} (hM : 0<M)
    (hL : 0<L) (hd : a*L=2*Real.pi) (hgrid : (M:ℝ)*a=L)
    {z : LandauAmbient L} (hz : z∈landauH1 L) (hzero : landauGraphFirst z=0)
    (hmean : ∀ i : Fin M, landauWeightedMean a (i.val:ℤ) z.1=0) :
    z=0 := by
  let A : ℤ→ℂ := fun k=>landauWeightedMean a k z.1
  have per : Function.Periodic A (M:ℤ) := by
    intro k
    have H := landau_kernel_mean_periodic hL hd hgrid hz hzero (k+(M:ℤ))
    simpa only [A,add_sub_cancel_right] using H
  have all (k : ℤ) : A k=0 := by
    have hMp : (0:ℤ)<(M:ℤ) := by exact_mod_cast hM
    let r := k%(M:ℤ)
    have hr0 : 0≤r := Int.emod_nonneg _ hMp.ne'
    have hrM : r<(M:ℤ) := Int.emod_lt_of_pos _ hMp
    have hnat : r.toNat < M := by
      exact_mod_cast (show (r.toNat:ℤ)<(M:ℤ) from by rw [Int.toNat_of_nonneg hr0]; exact hrM)
    let i : Fin M := ⟨r.toNat,hnat⟩
    have hi : (i.val:ℤ)=r := Int.toNat_of_nonneg hr0
    have H := per.sub_int_mul_eq (x:=k) (k/(M:ℤ))
    have E : k-k/(M:ℤ)*(M:ℤ)=r := by
      unfold r
      linarith [Int.emod_add_ediv_mul k (M:ℤ)]
    change A (k-k/(M:ℤ)*(M:ℤ))=A k at H
    rw [E] at H
    rw [← H,← hi]
    exact hmean i
  have H (k : ℤ) : landauCoeff L a k z.1 =ᵐ[landauLineMeasure L] 0 := by
    filter_upwards [landau_kernel_coeff_actual hL hd hz hzero k] with x hx
    rw [hx,show landauWeightedMean a k z.1=0 from all k,mul_zero]
    rfl
  have z0 := landau_square_fourier_unique hL hd z.1 H
  exact Prod.ext z0 (Prod.ext (landau_test_zero_Dx hL hz z0) (landau_test_zero_Dy hL hz z0))

#print axioms landau_square_fourier_unique
#print axioms landau_kernel_zero_means
end
end LLLCharge
