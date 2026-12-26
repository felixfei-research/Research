import KleinGordonWienerConvolution

open scoped ENNReal NNReal
open Finset
namespace KGActual

local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

theorem summable_norm_prod {ι κ : Type*} {a : ι→ℝ} {b : κ→ℝ} (ha : Summable a) (hb : Summable b)
    (hpa : ∀ i,0≤a i) (hpb : ∀ j,0≤b j) : Summable (fun p : ι×κ=>a p.1*b p.2) := by
  apply (summable_prod_of_nonneg (fun p=>mul_nonneg (hpa p.1) (hpb p.2))).mpr
  refine ⟨fun i=>hb.mul_left (a i),?_⟩
  simpa only [tsum_mul_left] using ha.mul_right (∑' j,b j)

theorem wienerConvolution_hasSum_prod {ι κ : Type*} (a : ι→Wiener) (b : κ→Wiener)
    (ha : Summable (fun i=>‖a i‖)) (hb : Summable (fun j=>‖b j‖)) :
    HasSum (fun p : ι×κ=>wienerConvolution (a p.1) (b p.2))
      (wienerConvolution (∑' i,a i) (∑' j,b j)) := by
  have hnorm : Summable (fun p : ι×κ=>‖wienerConvolution (a p.1) (b p.2)‖) :=
    (summable_norm_prod ha hb (fun _=>norm_nonneg _) (fun _=>norm_nonneg _)).of_nonneg_of_le (fun _=>norm_nonneg _) (fun _=>wienerConvolution_norm_le _ _)
  let S := ∑' p : ι×κ,wienerConvolution (a p.1) (b p.2)
  have hs : HasSum (fun p : ι×κ=>wienerConvolution (a p.1) (b p.2)) S := hnorm.of_norm.hasSum
  have hh (i : ι) : HasSum (fun j=>wienerConvolution (a i) (b j)) (wienerConvolution (a i) (∑' j,b j)) :=
    (wienerConvolutionCLM (a i)).hasSum hb.of_norm.hasSum
  have hs1 := hs.prod_fiberwise hh
  let L := (ContinuousLinearMap.apply ℂ Wiener (∑' j,b j)).comp wienerConvolutionCLM
  have hs2 : HasSum (fun i=>wienerConvolution (a i) (∑' j,b j)) (wienerConvolution (∑' i,a i) (∑' j,b j)) := L.hasSum ha.of_norm.hasSum
  exact (hs1.unique hs2) ▸ hs

/-- Regroup an arbitrary summable pair-indexed Wiener family by total degree. -/
theorem wiener_hasSum_antidiagonal (f : ℕ×ℕ→Wiener) {s : Wiener} (h : HasSum f s) :
    HasSum (fun n=>∑ p∈Finset.antidiagonal n,f p) s := by
  let a : (Σ n : ℕ, Finset.antidiagonal n) → Wiener := fun p=>f p.2
  have ha : Summable a := Finset.sigmaAntidiagonalEquivProd.summable_iff.mpr h.summable
  have hb : Summable (fun n=>∑ p∈Finset.antidiagonal n,f p) := by
    have hh := ha.sigma' (fun n=>(hasSum_fintype _).summable)
    simpa [a,tsum_fintype,Finset.sum_finset_coe,Finset.sum_attach] using hh
  have hsum : (∑' n,∑ p∈Finset.antidiagonal n,f p)=s := by
    have hh := ha.tsum_sigma' (fun n=>(hasSum_fintype _).summable)
    rw [show (∑' p,a p)=(∑' p,f p) from Finset.sigmaAntidiagonalEquivProd.tsum_eq f,h.tsum_eq] at hh
    simpa [a,tsum_fintype,Finset.sum_finset_coe,Finset.sum_attach] using hh.symm
  exact hsum ▸ hb.hasSum

end KGActual

#print axioms KGActual.wienerConvolution_hasSum_prod
#print axioms KGActual.wiener_hasSum_antidiagonal
