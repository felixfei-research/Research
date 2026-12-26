import KleinGordonPhysicalAxisSymmetry
import KleinGordonGGSZSineNormAdapter

open Set Filter MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1800000

/-- Lower original z-domain pulled back by r=i z. For e=−i the
unstable lower-left bank and e=i the stable lower-right bank are
represented by a single actual open half-plane. -/
def ggszBankDomain (e : ℂ) (T κ : ℝ) : Set ℂ :=
  {r | κ<r.re+e.im*T*r.im}

def inwardLaplaceDomain (p : ℂ) (N : ℝ) : Set ℂ :=
  {r | N<(r*p).re}

theorem ggszBankDomain_open_convex (e : ℂ) (T κ : ℝ) :
    IsOpen (ggszBankDomain e T κ) ∧ Convex ℝ (ggszBankDomain e T κ) := by
  let L : ℂ→L[ℝ] ℝ := Complex.reCLM+(e.im*T) • Complex.imCLM
  change IsOpen {r | κ<L r} ∧ Convex ℝ {r | κ<L r}
  exact ⟨isOpen_lt continuous_const L.continuous,convex_halfSpace_gt (.mk (fun x y=>L.map_add x y) (fun c x=>L.map_smul c x)) κ⟩

theorem inwardLaplaceDomain_open_convex (p : ℂ) (N : ℝ) :
    IsOpen (inwardLaplaceDomain p N) ∧ Convex ℝ (inwardLaplaceDomain p N) := by
  let L : ℂ→L[ℝ] ℝ := Complex.reCLM.comp ((ContinuousLinearMap.mul ℂ ℂ p).restrictScalars ℝ)
  have he : (fun r:ℂ=>L r)=(fun r:ℂ=>(r*p).re) := funext (fun r=>by change (p*r).re=(r*p).re;rw [mul_comm])
  change IsOpen {r | N<(r*p).re} ∧ Convex ℝ {r | N<(r*p).re}
  have hset : {r : ℂ | N<(r*p).re}={r : ℂ | N<L r} := by
    ext r
    change (N<(r*p).re)↔N<L r
    rw [congrFun he r]
  rw [hset]
  exact ⟨isOpen_lt continuous_const L.continuous,convex_halfSpace_gt (.mk (fun x y=>L.map_add x y) (fun c x=>L.map_smul c x)) N⟩

/-- Exact implication to the original GGSZ domains, including both physical
banks; r↦−i r is the inverse coordinate map z. -/
theorem ggsz_bank_subset_original (e : ℂ) (θ κ : ℝ) (he : e=Complex.I ∨ e= -Complex.I)
    (r : ℂ) (hr : r∈ggszBankDomain e (Real.tan θ) κ) :
    (e= -Complex.I→-Complex.I*r∈ggszUnstableDomain θ κ) ∧
    (e=Complex.I→-Complex.I*r∈ggszStableDomain θ κ) := by
  change κ<r.re+e.im*Real.tan θ*r.im at hr
  constructor
  · intro he'
    subst e
    change abs (-Complex.I*r).im>Real.tan θ*(-Complex.I*r).re+κ
    simp [Complex.mul_re,Complex.mul_im] at hr ⊢
    have hh := le_abs_self r.re
    linarith
  · intro he'
    subst e
    change abs (-(-Complex.I*r)).im>Real.tan θ*(-(-Complex.I*r)).re+κ
    simp [Complex.mul_re,Complex.mul_im] at hr ⊢
    have hh := le_abs_self r.re
    linarith

/-- Analytic identity on the actual intersection of the GGSZ bank and
a directional Laplace half-plane. Equality on the physical real tail
r=e x accumulates inside the convex common domain; hence equality also
holds on the positive real r-axis, the original negative imaginary
physical axis z=−ir. -/
theorem ggsz_bank_analytic_matching (V W : ℂ→Wiener) (e p : ℂ) (T κ N R : ℝ)
    (he : e=Complex.I ∨ e= -Complex.I)
    (hT : 0<T) (hκ : 0≤κ) (hN : 0≤N)
    (hp : 0<p.re) (hep : 0<(e*p).re)
    (hV : AnalyticOnNhd ℂ V (inwardLaplaceDomain p N))
    (hW : AnalyticOnNhd ℂ W (ggszBankDomain e T κ))
    (hEq : ∀ x:ℝ,R<x→V (e*(x:ℂ))=W (e*(x:ℂ))) :
    ∃ R' : ℝ,0<R' ∧ ∀ r : ℝ,R'<r→V (r:ℂ)=W (r:ℂ) := by
  let D := ggszBankDomain e T κ ∩ inwardLaplaceDomain p N
  have hD := (ggszBankDomain_open_convex e T κ).2.inter (inwardLaplaceDomain_open_convex p N).2
  have hVc : AnalyticOnNhd ℂ V D := hV.mono inter_subset_right
  have hWc : AnalyticOnNhd ℂ W D := hW.mono inter_subset_left
  let x0 := max R (max (κ/T) (N/(e*p).re))+1
  have hxR : R<x0 := by unfold x0;linarith [le_max_left R (max (κ/T) (N/(e*p).re))]
  have hxT : κ/T<x0 := by unfold x0;linarith [(le_max_left (κ/T) (N/(e*p).re)).trans (le_max_right R _)]
  have hxP : N/(e*p).re<x0 := by unfold x0;linarith [(le_max_right (κ/T) (N/(e*p).re)).trans (le_max_right R _)]
  let z0 := e*(x0:ℂ)
  have hz0 : z0∈D := by
    constructor
    · change κ<(e*(x0:ℂ)).re+e.im*T*(e*(x0:ℂ)).im
      have ht := (div_lt_iff₀ hT).1 hxT
      rcases he with rfl|rfl <;> simp [Complex.mul_re,Complex.mul_im] <;> linarith
    · change N<(e*(x0:ℂ)*p).re
      have ht := (div_lt_iff₀ hep).1 hxP
      rw [show e*(x0:ℂ)*p=(e*p)*(x0:ℂ) by ring]
      simpa [Complex.mul_re,mul_comm x0] using ht
  have heNorm : ‖e‖=1 := by rcases he with rfl|rfl <;> simp
  have hcl : z0∈closure ({z | V z=W z}\{z0}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let x := x0+ε/2
    let z := e*(x:ℂ)
    have hne : z≠z0 := by
      intro h
      have he0 : e≠0 := norm_ne_zero_iff.mp (by rw [heNorm];norm_num)
      have hh := mul_left_cancel₀ he0 h
      have hreal := Complex.ofReal_injective hh
      unfold x at hreal
      linarith
    refine ⟨z,⟨hEq x (by unfold x;linarith),hne⟩,?_⟩
    rw [dist_comm,dist_eq_norm]
    have hdiff : z-z0=e*((ε/2:ℝ):ℂ) := by unfold z z0 x;push_cast;ring
    rw [hdiff,norm_mul,heNorm,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    linarith
  have heq := hVc.eqOn_of_preconnected_of_mem_closure hWc hD.isPreconnected hz0 hcl
  refine ⟨max κ (N/p.re)+1,by linarith [le_max_left κ (N/p.re)],?_⟩
  intro r hr
  apply heq
  constructor
  · change κ<(r:ℂ).re+e.im*T*(r:ℂ).im
    simp
    linarith [le_max_left κ (N/p.re)]
  · change N<((r:ℂ)*p).re
    simp [Complex.mul_re]
    have hh : N/p.re<r := by linarith [le_max_right κ (N/p.re)]
    exact (div_lt_iff₀ hp).1 hh

end KGActual
#print axioms KGActual.ggsz_bank_subset_original
#print axioms KGActual.ggsz_bank_analytic_matching
