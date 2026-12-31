import OseenActualCutoffApprox
open MeasureTheory Filter Set
noncomputable section
namespace OseenStability
open OseenRecovery
def ordinaryBallCore (v:V→V):Prop :=
    (∀ i,ContDiff ℝ 3 (fun x=>v x i)) ∧ (∀ i,HasCompactSupport (fun x=>v x i)) ∧ supportK v⊆Ball
def ordinaryH10 (v:V→V) (J:V→M):Prop :=
  ∃ a:ℕ→V→V,(∀ n,ordinaryBallCore (a n)) ∧
    (∀ i,L2Converges (fun n x=>a n x i) (fun x=>v x i)) ∧
    (∀ i j,L2Converges (fun n x=>jet (a n) x i j) (fun x=>J x i j))

theorem cutField_core (v:V→V) (hv:ordinaryBallCore v) (n:ℕ):
    smoothBallCore (cutField n v) := by
  have h3(i:Fin 3):ContDiff ℝ 3 (fun x=>cutField n v x i):=(cutoffC3 n).mul (hv.1 i)
  refine ⟨⟨fun i=>(h3 i).of_le (by norm_num),fun i=>(hv.2.1 i).mul_left,?_⟩,h3,?_⟩
  · intro i
    filter_upwards [cutoffNearZero n] with x hx
    change cutoff n x=0 at hx
    simp [cutField,hx]
  · intro x hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp hx
    apply hv.2.2
    exact mem_iUnion.mpr ⟨i,tsupport_mul_subset_right hi⟩

theorem cutField_L2 (v:V→V) (hv:ordinaryBallCore v) (i:Fin 3):
    L2Converges (fun n x=>cutField n v x i) (fun x=>v x i) :=
  cutoff_L2 _ (mem_l2_cont_compact _ (hv.1 i).continuous (hv.2.1 i))

theorem cutField_gradient_L2 (v:V→V) (hv:ordinaryBallCore v) (i j:Fin 3):
    L2Converges (fun n x=>jet (cutField n v) x i j) (fun x=>jet v x i j) := by
  have hc:Continuous (fun x=>jet v x i j):=pd_cont _ ((hv.1 i).of_le (by norm_num)) j
  have hs:HasCompactSupport (fun x=>jet v x i j):=pd_support _ (hv.2.1 i) j
  have h1:=cutoff_L2 _ (mem_l2_cont_compact _ hc hs)
  have h2:=cutoff_grad_term _ (hv.1 i).continuous (hv.2.1 i)
    (fun x hx=>hv.2.2 (mem_iUnion.mpr ⟨i,hx⟩)) j
  apply (h1.add h2).congr
  · intro n;apply Eventually.of_forall;intro x
    exact (cutField_jet v (fun i=>(hv.1 i).differentiable (by norm_num)) n x i j).symm
  · apply Eventually.of_forall;intro x;simp

theorem L2Converges.close_bound {f:ℕ→V→ℝ} {u:V→ℝ}
    (h:L2Converges f u) (ε:ℝ) (hε:0<ε) :
    ∀ᶠ n in atTop,‖asL2 (f n) (h.choose n)-asL2 u h.choose_spec.choose‖<ε := by
  have ht:=tendsto_iff_norm_sub_tendsto_zero.1 h.choose_spec.choose_spec
  exact ht.eventually (gt_mem_nhds hε)

theorem ordinaryH10_to_punctured (v:V→V) (J:V→M) (h:ordinaryH10 v J) :
    puncturedH10 v J := by
  obtain ⟨a,ha,hv,hJ⟩:=h
  let ε(n:ℕ):ℝ:=1/((n:ℝ)+1)
  have hε(n:ℕ):0<ε n:=by unfold ε;positivity
  have hεt:Tendsto ε atTop (nhds 0) := by
    unfold ε
    have h:=tendsto_natCast_atTop_atTop (R:=ℝ)
    simpa [one_div] using tendsto_inv_atTop_zero.comp (h.atTop_add (tendsto_const_nhds (x:=(1:ℝ))))
  have hclose(n:ℕ):∃ m:ℕ,
      (∀ i,‖asL2 (fun x=>cutField m (a n) x i) ((cutField_L2 (a n) (ha n) i).choose m)-
        asL2 (fun x=>a n x i) ((hv i).choose n)‖<ε n) ∧
      (∀ i j,‖asL2 (fun x=>jet (cutField m (a n)) x i j) ((cutField_gradient_L2 (a n) (ha n) i j).choose m)-
        asL2 (fun x=>jet (a n) x i j) ((hJ i j).choose n)‖<ε n) := by
    have h1(i:Fin 3):∀ᶠ m in atTop,‖asL2 (fun x=>cutField m (a n) x i) ((cutField_L2 (a n) (ha n) i).choose m)-
      asL2 (fun x=>a n x i) ((hv i).choose n)‖<ε n :=
      (cutField_L2 (a n) (ha n) i).close_bound _ (hε n)
    have h2(i j:Fin 3):∀ᶠ m in atTop,‖asL2 (fun x=>jet (cutField m (a n)) x i j) ((cutField_gradient_L2 (a n) (ha n) i j).choose m)-
      asL2 (fun x=>jet (a n) x i j) ((hJ i j).choose n)‖<ε n :=
      (cutField_gradient_L2 (a n) (ha n) i j).close_bound _ (hε n)
    have hE:∀ᶠ m in atTop, (∀ i,‖asL2 (fun x=>cutField m (a n) x i) ((cutField_L2 (a n) (ha n) i).choose m)-
        asL2 (fun x=>a n x i) ((hv i).choose n)‖<ε n) ∧
      (∀ i j,‖asL2 (fun x=>jet (cutField m (a n)) x i j) ((cutField_gradient_L2 (a n) (ha n) i j).choose m)-
        asL2 (fun x=>jet (a n) x i j) ((hJ i j).choose n)‖<ε n) :=
      (eventually_all.2 h1).and (eventually_all.2 (fun i=>eventually_all.2 (h2 i)))
    exact hE.exists
  choose m hm using hclose
  let b(n:ℕ):V→V:=cutField (m n) (a n)
  refine ⟨b,fun n=>cutField_core _ (ha n) _,?_ ,?_⟩
  · intro i
    refine ⟨fun n=>(cutField_L2 (a n) (ha n) i).choose (m n),(hv i).choose_spec.choose,?_⟩
    apply tendsto_iff_norm_sub_tendsto_zero.2
    have h0:=tendsto_iff_norm_sub_tendsto_zero.1 (hv i).choose_spec.choose_spec
    apply squeeze_zero (fun n=>norm_nonneg _) (fun n=>?_ ) (by simpa using hεt.add h0)
    exact ((by simpa [dist_eq_norm] using (dist_triangle (asL2 (fun x=>b n x i) ((cutField_L2 (a n) (ha n) i).choose (m n))) (asL2 (fun x=>a n x i) ((hv i).choose n)) (asL2 (fun x=>v x i) ((hv i).choose_spec.choose)))) : _ ≤ _).trans
      (add_le_add_right ((hm n).1 i).le _)
  · intro i j
    refine ⟨fun n=>(cutField_gradient_L2 (a n) (ha n) i j).choose (m n),(hJ i j).choose_spec.choose,?_⟩
    apply tendsto_iff_norm_sub_tendsto_zero.2
    have h0:=tendsto_iff_norm_sub_tendsto_zero.1 (hJ i j).choose_spec.choose_spec
    apply squeeze_zero (fun n=>norm_nonneg _) (fun n=>?_ ) (by simpa using hεt.add h0)
    exact ((by simpa [dist_eq_norm] using (dist_triangle (asL2 (fun x=>jet (b n) x i j) ((cutField_gradient_L2 (a n) (ha n) i j).choose (m n))) (asL2 (fun x=>jet (a n) x i j) ((hJ i j).choose n)) (asL2 (fun x=>J x i j) ((hJ i j).choose_spec.choose)))) : _ ≤ _).trans
      (add_le_add_right ((hm n).2 i j).le _)

theorem ordinaryH10_iff_punctured (v:V→V) (J:V→M):ordinaryH10 v J↔puncturedH10 v J := by
  refine ⟨ordinaryH10_to_punctured v J,?_⟩
  rintro ⟨a,ha,hv,hj⟩
  exact ⟨a,fun n=>⟨(ha n).2.1,(ha n).1.2.1,(ha n).2.2⟩,hv,hj⟩

theorem ordinaryH10_strict_stability (k:V) (hk:∀ i,0<k i) (hm:0<8*(k 1-k 0)+k 2)
    (v:V→V) (J:V→M) (h:ordinaryH10 v J) (ht:∀ᵐ x ∂volume,dot (radial x) (v x)=0)
    (hv:¬v=ᵐ[volume]0):0<QH k v J :=
  actual_H1_strict_Q k hk hm v J (ordinaryH10_to_punctured v J h) ht hv

#print axioms ordinaryH10_iff_punctured
#print axioms ordinaryH10_strict_stability
end OseenStability
