import KleinGordonHolomorphicSegmentIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log

open scoped ENNReal NNReal
open Set Filter
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

def resonanceLogStrip (R : ℝ) : Set ℂ :=
  {w : ℂ | w.re<Real.log R ∧ |w.im|<Real.pi}

noncomputable def resonancePoint (w : ℂ) : ℂ := (firstOddResonance:ℂ)-Complex.exp w

def complexSegment (x y : ℂ) (t : ℂ) : ℂ := x+t*(y-x)

theorem resonanceLogStrip_open (R : ℝ) : IsOpen (resonanceLogStrip R) := by
  exact (Complex.continuous_re.isOpen_preimage _ isOpen_Iio).inter
    ((continuous_abs.comp Complex.continuous_im).isOpen_preimage _ isOpen_Iio)

theorem resonanceLogStrip_convex (R : ℝ) : Convex ℝ (resonanceLogStrip R) := by
  intro x hx y hy a b ha hb hab
  change x.re<Real.log R ∧ |x.im|<Real.pi at hx
  change y.re<Real.log R ∧ |y.im|<Real.pi at hy
  change (a • x+b • y).re<Real.log R ∧ |(a • x+b • y).im|<Real.pi
  simp only [Complex.add_re,Complex.add_im,Complex.real_smul,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  constructor
  · have hh : max x.re y.re < Real.log R := max_lt hx.1 hy.1
    calc
      _ ≤ a*max x.re y.re+b*max x.re y.re :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha) (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      _ = max x.re y.re := by rw [←add_mul,hab,one_mul]
      _ < _ := hh
  · have h := abs_add_le (a*x.im) (b*y.im)
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] at h
    have hx' := abs_lt.mp hx.2
    have hy' := abs_lt.mp hy.2
    have hh : max |x.im| |y.im|<Real.pi := max_lt hx.2 hy.2
    calc
      _ ≤ a*|x.im|+b*|y.im| := h
      _ ≤ a*max |x.im| |y.im|+b*max |x.im| |y.im| :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha) (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      _ = max |x.im| |y.im| := by rw [←add_mul,hab,one_mul]
      _ < _ := hh

theorem resonanceLogStrip_segment (R : ℝ) (x y : ℂ) (hx : x∈resonanceLogStrip R)
    (hy : y∈resonanceLogStrip R) (t : ℝ) (ht : t∈Icc 0 1) :
    complexSegment x y (t:ℂ)∈resonanceLogStrip R := by
  have he : complexSegment x y (t:ℂ)=(1-t) • x+t • y := by
    rw [complexSegment,Complex.real_smul,Complex.real_smul]
    push_cast;ring
  rw [he]
  exact resonanceLogStrip_convex R hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)

theorem resonanceLogStrip_exp_bound (R : ℝ) (hR : 0<R) (w : ℂ) (hw : w∈resonanceLogStrip R) :
    ‖Complex.exp w‖<R := by
  rw [Complex.norm_exp,←Real.exp_log hR]
  exact Real.exp_lt_exp.mpr hw.1

theorem resonancePoint_dist (w : ℂ) :
    ‖resonancePoint w-(firstOddResonance:ℂ)‖=‖Complex.exp w‖ := by
  rw [resonancePoint,show (firstOddResonance:ℂ)-Complex.exp w-(firstOddResonance:ℂ)= -Complex.exp w by ring,norm_neg]

theorem resonancePoint_domain (R : ℝ) (hR : 0<R) (hRμ : R<firstOddResonance) (w : ℂ)
    (hw : w∈resonanceLogStrip R) : resonancePoint w∈FirstOpenDomain ∧ resonancePoint w≠0 := by
  have he := resonanceLogStrip_exp_bound R hR w hw
  have hμ : 0<firstOddResonance := by linarith [firstOddResonance_range.1]
  have hne : resonancePoint w≠0 := by
    intro hz
    have hh := resonancePoint_dist w
    rw [hz,zero_sub,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hμ] at hh
    linarith
  refine ⟨?_,hne⟩
  by_cases hi : w.im=0
  · right
    have hwr : w=(w.re:ℂ) := by apply Complex.ext <;> simp [hi]
    rw [show resonancePoint w=((firstOddResonance-Real.exp w.re:ℝ):ℂ) by
      rw [resonancePoint,show Complex.exp w=(Real.exp w.re:ℂ) from by rw [Complex.ofReal_exp,←hwr]];push_cast;rfl]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by rw [Complex.norm_exp] at he;linarith)]
    linarith [Real.exp_pos w.re]
  · left
    change (resonancePoint w).im≠0
    rw [resonancePoint,Complex.sub_im,Complex.ofReal_im,zero_sub,neg_ne_zero,Complex.exp_im]
    apply mul_ne_zero (Real.exp_pos _).ne'
    rcases lt_or_gt_of_ne hi with hn|hp
    · have h : 0< -w.im := by linarith
      have hpi : -w.im<Real.pi := by linarith [(abs_lt.mp hw.2).1]
      have hs := Real.sin_pos_of_pos_of_lt_pi h hpi
      rw [Real.sin_neg] at hs
      linarith
    · exact (Real.sin_pos_of_pos_of_lt_pi hp (abs_lt.mp hw.2).2).ne'

theorem resonanceLogStrip_real_base (R : ℝ) (hR : 0<R) :
    ((Real.log (R/2):ℝ):ℂ)∈resonanceLogStrip R := by
  refine ⟨?_,?_⟩
  · change Real.log (R/2)<Real.log R
    exact Real.log_lt_log (by positivity) (by linarith)
  · simp [Real.pi_pos]

theorem resonancePoint_base (R : ℝ) (hR : 0<R) :
    resonancePoint (Real.log (R/2):ℂ)=((firstOddResonance-R/2:ℝ):ℂ) := by
  rw [resonancePoint,←Complex.ofReal_exp,Real.exp_log (by positivity)]
  push_cast;rfl

/-- Every point in the punctured first-resonance disk slit to the right
has log-strip coordinates, on the principal branch. -/
theorem resonanceLogStrip_covers_slit (R : ℝ) (hR : 0<R) (z : ℂ)
    (hz : ‖z-(firstOddResonance:ℂ)‖<R)
    (hslit : (firstOddResonance:ℂ)-z∈Complex.slitPlane) :
    ∃ w∈resonanceLogStrip R,resonancePoint w=z := by
  let v : ℂ := (firstOddResonance:ℂ)-z
  have hv : v≠0 := Complex.slitPlane_ne_zero hslit
  have hn : ‖v‖<R := by simpa [v,norm_sub_rev] using hz
  refine ⟨Complex.log v,?_,?_⟩
  · refine ⟨?_,?_⟩
    · rw [Complex.log_re];exact Real.log_lt_log (norm_pos_iff.mpr hv) hn
    · rw [Complex.log_im,abs_lt]
      exact ⟨Complex.neg_pi_lt_arg v,lt_of_le_of_ne (Complex.arg_le_pi v) (Complex.slitPlane_arg_ne_pi hslit)⟩
  · rw [resonancePoint,Complex.exp_log hv]
    dsimp [v];ring

end KGActual
#print axioms KGActual.resonanceLogStrip_covers_slit
#print axioms KGActual.resonancePoint_domain
