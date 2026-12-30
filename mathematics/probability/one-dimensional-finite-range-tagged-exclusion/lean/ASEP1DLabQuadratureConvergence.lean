import ASEP1DLabFutureQuadrature
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
theorem labQuadSample_meshRight (s t:NNReal) (v:ℝ) (hv:v∈Ioc (s:ℝ) (t:ℝ)) (n:ℕ):
    v≤(labQuadSample s t n (labQuadIndex s n v):ℝ) ∧
    (labQuadSample s t n (labQuadIndex s n v):ℝ)<v+1/(n+1:ℕ):=by
  let y:ℝ:=(v-(s:ℝ))*((n:ℝ)+1)
  let d:ℝ:=(n:ℝ)+1
  have hd:0<d:=by unfold d;positivity
  have hy:0≤y:=mul_nonneg (sub_nonneg.mpr hv.1.le) hd.le
  have hceil:y≤(⌈y⌉₊:ℝ):=Nat.le_ceil _
  have hceil2:(⌈y⌉₊:ℝ)<y+1:=Nat.ceil_lt_add_one hy
  unfold labQuadSample labQuadIndex
  push_cast
  change v≤min (t:ℝ) ((s:ℝ)+(⌈y⌉₊:ℝ)/d) ∧ min (t:ℝ) ((s:ℝ)+(⌈y⌉₊:ℝ)/d)<v+1/d
  have h1:v-(s:ℝ)≤(⌈y⌉₊:ℝ)/d:=(le_div_iff₀ hd).mpr hceil
  have h2:(⌈y⌉₊:ℝ)/d<v-(s:ℝ)+1/d:=by
    apply (div_lt_iff₀ hd).mpr
    have H:(v-(s:ℝ)+1/d)*d=y+1:=by unfold y d;field_simp
    rw [H];exact hceil2
  exact ⟨le_min hv.2 (by linarith),lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
theorem labQuadValue_eventually (s t:NNReal) (F:(ℤ→Bool)→ℝ) (a:LabTrajectory)
    (hRight:∀u:NNReal,∃r:NNReal,u<r∧∀v:NNReal,u≤v→v<r→F (a v)=F (a u))
    (v:ℝ) (hv:v∈Ioc (s:ℝ) (t:ℝ)):
    ∀ᶠn:ℕ in atTop,labQuadValue s t n F a v=F (a v.toNNReal):=by
  have hv0:0≤v:=(NNReal.coe_nonneg s).trans hv.1.le
  have he:((v.toNNReal:NNReal):ℝ)=v:=Real.coe_toNNReal _ hv0
  obtain ⟨r,hr,h⟩:=hRight v.toNNReal
  have hr':0<(r:ℝ)-v:=by
    have :=NNReal.coe_lt_coe.mpr hr
    rw [he] at this
    linarith
  obtain ⟨N,hN⟩:=exists_nat_gt (1/((r:ℝ)-v))
  apply eventually_atTop.mpr
  refine ⟨N,fun n hn=>?_⟩
  have hd:0<(n+1:ℕ):=Nat.succ_pos _
  have Hn:1/((r:ℝ)-v)<(n+1:ℕ):=hN.trans_le (by exact_mod_cast hn.trans (Nat.le_succ n))
  have H:(1:ℝ)/(n+1:ℕ)<(r:ℝ)-v:=by
    apply (div_lt_iff₀ (by positivity : (0:ℝ)<(n+1:ℕ))).mpr
    have H':(1:ℝ)<(n+1:ℕ)*((r:ℝ)-v):=(div_lt_iff₀ hr').mp Hn
    linarith
  have hb:=labQuadSample_meshRight s t v hv n
  unfold labQuadValue
  apply h
  · apply NNReal.coe_le_coe.mp
    rw [he]
    exact hb.1
  · apply NNReal.coe_lt_coe.mp
    linarith [hb.2]
#print axioms labQuadSample_meshRight
#print axioms labQuadValue_eventually
end
end ASEP1D
