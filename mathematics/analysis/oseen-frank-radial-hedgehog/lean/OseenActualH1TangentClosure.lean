import OseenActualWeakGradientClosure
import OseenActualTangentProjection
import OseenActualBallEnergyBridge
open MeasureTheory Filter Set
open scoped ContDiff
noncomputable section
namespace OseenStability

def smoothBallCore (v:V→V):Prop := compactCore v ∧ (∀ i,ContDiff ℝ 3 (fun x=>v x i)) ∧ supportK v⊆Ball

def puncturedH10 (v:V→V) (J:V→M):Prop :=
  ∃ a:ℕ→V→V,(∀ n,smoothBallCore (a n)) ∧
    (∀ i,L2Converges (fun n x=>a n x i) (fun x=>v x i)) ∧
    (∀ i j,L2Converges (fun n x=>jet (a n) x i j) (fun x=>J x i j))

theorem L2Converges.const_mul {f:ℕ→V→ℝ} {u:V→ℝ} (hf:L2Converges f u) (a:ℝ) :
    L2Converges (fun n x=>a*f n x) (fun x=>a*u x) :=
  hf.mul_bounded _ aestronglyMeasurable_const ‖a‖ (norm_nonneg _) (Eventually.of_forall (fun _=>le_rfl))

theorem L2Converges.radial_dot {a:ℕ→V→V} {v:V→V} (h:∀ i,L2Converges (fun n x=>a n x i) (fun x=>v x i)):
    L2Converges (fun n x=>dot (radial x) (a n x)) (fun x=>dot (radial x) (v x)) :=
  (((h 0).radial_mul 0).add ((h 1).radial_mul 1)).add ((h 2).radial_mul 2)

theorem weighted_component_converges (a:ℕ→V→V) (v:V→V) (J:V→M)
    (ha:∀ n,compactCore (a n))
    (hv:∀ i,L2Converges (fun n x=>a n x i) (fun x=>v x i))
    (hJ:∀ i j,L2Converges (fun n x=>jet (a n) x i j) (fun x=>J x i j)) (i:Fin 3) :
    L2Converges (fun n=>radialQuotient (fun x=>a n x i)) (radialQuotient (fun x=>v x i)) := by
  let f(n:ℕ):V→ℝ:=fun x=>a n x i
  have hf(n:ℕ):scalarCore (f n):=⟨((ha n).1 i).of_le (by norm_num),(ha n).2.1 i,(ha n).2.2 i⟩
  obtain ⟨hfm,hu,ht⟩:=hv i
  have hJm(n:ℕ)(j:Fin 3):L2mem (fun x=>jet (a n) x i j):= (hJ i j).choose n
  have hG(j:Fin 3):L2mem (fun x=>J x i j):=(hJ i j).choose_spec.choose
  have hconv(j:Fin 3):Tendsto (fun n=>asL2 (fun x=>jet (a n) x i j) (hJm n j)) atTop
      (nhds (asL2 (fun x=>J x i j) (hG j))):=(hJ i j).choose_spec.choose_spec
  have hh:=radialL2_tendsto hJm hG hconv
  have hc:CauchySeq (fun n=>asL2 (radialDerivative (f n)) (rdL2mem _ (hf n))) :=
    hh.cauchySeq
  obtain ⟨hq,hqconv⟩:=scalar_weighted_closure f hf (fun x=>v x i) hu ht hc
  exact ⟨fun n=>rqL2mem _ (hf n),hq,hqconv⟩

theorem project_converges (a:ℕ→V→V) (v:V→V) (hv:∀ i,L2Converges (fun n x=>a n x i) (fun x=>v x i)) (i:Fin 3) :
    L2Converges (fun n x=>project (a n) x i) (fun x=>project v x i) :=
  (hv i).sub ((L2Converges.radial_dot hv).radial_mul i)

theorem projected_gradient_converges (a:ℕ→V→V) (v:V→V) (J:V→M)
    (ha:∀ n,compactCore (a n))
    (hv:∀ i,L2Converges (fun n x=>a n x i) (fun x=>v x i))
    (hJ:∀ i j,L2Converges (fun n x=>jet (a n) x i j) (fun x=>J x i j)) (i j:Fin 3) :
    L2Converges (fun n x=>projGrad (a n) (jet (a n)) x i j) (fun x=>projGrad v J x i j) := by
  have hw(l:Fin 3):L2Converges (fun n=>radialQuotient (fun x=>a n x l)) (radialQuotient (fun x=>v x l)) :=
    weighted_component_converges a v J ha hv hJ l
  have hp:=L2Converges.radial_dot hw
  have hq:=((hJ 0 j).radial_mul 0).add ((hJ 1 j).radial_mul 1) |>.add ((hJ 2 j).radial_mul 2)
  have hR:= (hp.const_mul (if i=j then 1 else 0)).sub ((hp.radial_mul j).radial_mul i)
  have hS:= ((hw j).sub (hp.radial_mul j)).radial_mul i
  have hFin:=(((hJ i j).sub (hq.radial_mul i)).sub hR).sub hS
  apply hFin.congr
  · intro n;apply Eventually.of_forall;intro x;by_cases hij:i=j <;> simp [hij,projGrad,proj,matVec,trans,dot] <;> ring
  · apply Eventually.of_forall;intro x;by_cases hij:i=j <;> simp [hij,projGrad,proj,matVec,trans,dot] <;> ring

theorem tangent_density (v:V→V) (J:V→M) (h:puncturedH10 v J)
    (ht:∀ᵐ x ∂volume,dot (radial x) (v x)=0) :
    ∃ a:ℕ→V→V,(∀ n,smoothBallCore (a n) ∧ tangentCore (a n)) ∧
      (∀ i,L2Converges (fun n x=>a n x i) (fun x=>v x i)) ∧
      (∀ i j,L2Converges (fun n x=>jet (a n) x i j) (fun x=>J x i j)) := by
  obtain ⟨a,ha,hv,hJ⟩:=h
  let b(n:ℕ):V→V:=project (a n)
  have hbc(n:ℕ):compactCore (b n):=project_compactCore _ (ha n).1 (ha n).2.1
  have hbs(n:ℕ)(i:Fin 3):ContDiff ℝ 3 (fun x=>b n x i):=project_smooth _ (ha n).1 (ha n).2.1 i
  have hbv(i:Fin 3):L2Converges (fun n x=>b n x i) (fun x=>v x i) := by
    apply (project_converges a v hv i).congr (fun _=>EventuallyEq.rfl)
    filter_upwards [ht] with x hx
    rw [project_eq_self v x hx]
  have hbJ(i j:Fin 3):L2Converges (fun n x=>jet (b n) x i j) (fun x=>projGrad v J x i j) := by
    apply (projected_gradient_converges a v J (fun n=>(ha n).1) hv hJ i j).congr
    · intro n
      apply Eventually.of_forall;intro x
      rw [show jet (b n)=projGrad (a n) (jet (a n)) from actual_project_gradient _ (ha n).1]
    · exact EventuallyEq.rfl
  have hJeq(i j:Fin 3):(fun x=>projGrad v J x i j)=ᵐ[volume](fun x=>J x i j) := by
    have h1:=weakPartial_of_approx _ _ j (fun n x=>a n x i)
      (fun n=>((ha n).1.1 i).of_le (by norm_num)) (fun n=>(ha n).1.2.1 i) (hv i) (hJ i j)
    have h2:=weakPartial_of_approx _ _ j (fun n x=>b n x i)
      (fun n=>((hbc n).1 i).of_le (by norm_num)) (fun n=>(hbc n).2.1 i) (hbv i) (hbJ i j)
    exact weakPartial_unique _ _ _ j (hbJ i j).choose_spec.choose (hJ i j).choose_spec.choose h2 h1
  refine ⟨b,fun n=>⟨⟨hbc n,hbs n,?_⟩,⟨hbc n,project_tangent _⟩⟩,hbv,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp hx
    exact (ha n).2.2 (project_supportK (a n) (ha n).1 i hi)
  · intro i j
    exact (hbJ i j).congr (fun _=>EventuallyEq.rfl) (hJeq i j)

#print axioms tangent_density
end OseenStability
