import OseenActualFullPaperMain
open MeasureTheory Filter Set Metric Function ContinuousLinearMap
open scoped ContDiff Convolution
noncomputable section
namespace OseenStability

def smoothInfiniteBallCore (v:V→V):Prop :=
    (∀ i,ContDiff ℝ ∞ (fun x=>v x i)) ∧ (∀ i,HasCompactSupport (fun x=>v x i)) ∧ supportK v⊆Ball
def standardH10 (v:V→V) (J:V→M):Prop :=
    ∃ a:ℕ→V→V,(∀ n,smoothInfiniteBallCore (a n)) ∧
    (∀ i,L2Converges (fun n x=>a n x i) (fun x=>v x i)) ∧
    (∀ i j,L2Converges (fun n x=>jet (a n) x i j) (fun x=>J x i j))

theorem mollify_smooth_infinite (δ:ℝ) (hδ:0<δ) (n:ℕ) (f:V→ℝ) (hf:LocallyIntegrable f volume):
    ContDiff ℝ ∞ (mollify δ hδ n f) :=
  (mollKernel_compact δ hδ n).contDiff_convolution_left _ ((mollBump δ hδ n).contDiff_normed) hf

theorem ordinaryCore_standardH10 (v:V→V) (hv:ordinaryBallCore v):
    standardH10 v (jet v) := by
  have hK:IsCompact (supportK v):=isCompact_iUnion hv.2.1
  have hB:IsOpen Ball := by
    change IsOpen {x|r2 x<1}
    exact isOpen_lt r2_contDiff.continuous continuous_const
  obtain ⟨δ,hδ,hδK⟩:=hK.exists_cthickening_subset_open hB hv.2.2
  have hvm(i:Fin 3):L2mem (fun x=>v x i):=mem_l2_cont_compact _ (hv.1 i).continuous (hv.2.1 i)
  have hjm(i j:Fin 3):L2mem (fun x=>jet v x i j):=
    mem_l2_cont_compact _ (pd_cont _ ((hv.1 i).of_le (by norm_num)) j) (pd_support _ (hv.2.1 i) j)
  let a(n:ℕ)(x:V):V:=fun i=>mollify δ hδ n (fun x=>v x i) x
  have hsup(n:ℕ)(i:Fin 3):tsupport (fun x=>a n x i)⊆cthickening δ (supportK v) :=
    mollify_tsupport δ hδ n _ hK (fun _ hx=>mem_iUnion.mpr ⟨i,subset_closure hx⟩)
  have hac(n:ℕ):smoothInfiniteBallCore (a n):=by
    refine ⟨fun i=>mollify_smooth_infinite δ hδ n _ (l2_loc _ (hvm i)),
      fun i=>mollify_compact δ hδ n _ (hv.2.1 i),?_⟩
    intro x hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp hx
    exact hδK (hsup n i hi)
  refine ⟨a,hac,fun i=>mollify_L2 δ hδ _ (hvm i),?_⟩
  intro i j
  apply (mollify_L2 δ hδ _ (hjm i j)).congr
  · intro n;apply Eventually.of_forall;intro x
    have hweak:weakPartial (fun x=>v x i) (fun x=>jet v x i j) j := by
      intro φ hφ hc
      exact actual_ibp _ φ ((hv.1 i).of_le (by norm_num)) hφ (hv.2.1 i) hc j
    exact (mollify_derivative δ hδ n _ _ (hvm i) (hjm i j) j hweak x).symm
  · exact EventuallyEq.rfl

theorem standardH10_iff_ordinary (v:V→V) (J:V→M):standardH10 v J↔ordinaryH10 v J := by
  constructor
  · rintro ⟨a,ha,hv,hj⟩
    exact ⟨a,fun n=>⟨fun i=>(contDiff_infty.mp ((ha n).1 i)) 3, (ha n).2.1,(ha n).2.2⟩,hv,hj⟩
  · rintro ⟨a,ha,hv,hJ⟩
    have hstd(n:ℕ):standardH10 (a n) (jet (a n)):=ordinaryCore_standardH10 _ (ha n)
    choose b hb using hstd
    let ε(n:ℕ):ℝ:=1/((n:ℝ)+1)
    have hε(n:ℕ):0<ε n:=by unfold ε;positivity
    have hεt:Tendsto ε atTop (nhds 0) := by
      unfold ε
      have h:=tendsto_natCast_atTop_atTop (R:=ℝ)
      simpa [one_div] using tendsto_inv_atTop_zero.comp (h.atTop_add (tendsto_const_nhds (x:=(1:ℝ))))
    have hclose(n:ℕ):∃ m:ℕ,
        (∀ i,‖asL2 (fun x=>b n m x i) (((hb n).2.1 i).choose m)-
          asL2 (fun x=>a n x i) ((hv i).choose n)‖<ε n) ∧
        (∀ i j,‖asL2 (fun x=>jet (b n m) x i j) (((hb n).2.2 i j).choose m)-
          asL2 (fun x=>jet (a n) x i j) ((hJ i j).choose n)‖<ε n) := by
      have h1(i:Fin 3):∀ᶠ m in atTop,‖asL2 (fun x=>b n m x i) (((hb n).2.1 i).choose m)-
        asL2 (fun x=>a n x i) ((hv i).choose n)‖<ε n :=
        ((hb n).2.1 i).close_bound _ (hε n)
      have h2(i j:Fin 3):∀ᶠ m in atTop,‖asL2 (fun x=>jet (b n m) x i j) (((hb n).2.2 i j).choose m)-
        asL2 (fun x=>jet (a n) x i j) ((hJ i j).choose n)‖<ε n :=
        ((hb n).2.2 i j).close_bound _ (hε n)
      exact ((eventually_all.2 h1).and (eventually_all.2 (fun i=>eventually_all.2 (h2 i)))).exists
    choose m hm using hclose
    let c(n:ℕ):V→V:=b n (m n)
    refine ⟨c,fun n=>(hb n).1 (m n),?_ ,?_⟩
    · intro i
      refine ⟨fun n=>((hb n).2.1 i).choose (m n),(hv i).choose_spec.choose,?_⟩
      apply tendsto_iff_norm_sub_tendsto_zero.2
      have h0:=tendsto_iff_norm_sub_tendsto_zero.1 (hv i).choose_spec.choose_spec
      apply squeeze_zero (fun n=>norm_nonneg _) (fun n=>?_ ) (by simpa using hεt.add h0)
      exact ((by simpa [dist_eq_norm] using (dist_triangle (asL2 (fun x=>c n x i) (((hb n).2.1 i).choose (m n))) (asL2 (fun x=>a n x i) ((hv i).choose n)) (asL2 (fun x=>v x i) ((hv i).choose_spec.choose)))) : _ ≤ _).trans
        (add_le_add_right ((hm n).1 i).le _)
    · intro i j
      refine ⟨fun n=>((hb n).2.2 i j).choose (m n),(hJ i j).choose_spec.choose,?_⟩
      apply tendsto_iff_norm_sub_tendsto_zero.2
      have h0:=tendsto_iff_norm_sub_tendsto_zero.1 (hJ i j).choose_spec.choose_spec
      apply squeeze_zero (fun n=>norm_nonneg _) (fun n=>?_ ) (by simpa using hεt.add h0)
      exact ((by simpa [dist_eq_norm] using (dist_triangle (asL2 (fun x=>jet (c n) x i j) (((hb n).2.2 i j).choose (m n))) (asL2 (fun x=>jet (a n) x i j) ((hJ i j).choose n)) (asL2 (fun x=>J x i j) ((hJ i j).choose_spec.choose)))) : _ ≤ _).trans
        (add_le_add_right ((hm n).2 i j).le _)

#print axioms standardH10_iff_ordinary
end OseenStability
