import Q5Bounds.Q5.Lower.Frontend.ForcingSignedAt

/-! A universally quantified truth test is read at every ordered pair of a fresh variable and the previous point. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.DoughertyJech.Embeddings.Relations (formula resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Order.Compose (Hit Goal done)
open GroundRules (Rule Ready)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n} {e H U V A B R A' B' R' x y z : Fin n}
    {i : Basic}

namespace Calc
variable {σ τ φ ψ : Fin r → Fin n}

def Rows (Γ : List (HF.Formula n)) (i : Basic) (U : Fin n) (σ φ : Fin r → Fin n) :=
  ∀ j, Pf Γ (output i U (σ j) (σ j) (φ j)) 0

theorem Rows.map (t : Rows Γ i U σ φ) (a : Force.extend f Γ Δ) :
    Rows Δ i (f U) (f ∘ σ) (f ∘ φ) := by
  intro j
  have u := carry a (t j)
  rw [outputMap] at u
  exact u

theorem vector (a : Scope Γ e H U V h) (i : Basic)
    (links : ∀ j, Pf Γ (entry e (σ j) (τ j)) h)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ φ ψ : Fin r → Fin m, (∀ j, Pf Δ (entry (f e) (φ j) (ψ j)) h) →
        Rows Δ i (f U) (f ∘ σ) φ → Rows Δ i (f V) (f ∘ τ) ψ →
        Pf Δ .bot d) :
    Pf Γ .bot (max h d + r*2^20) := by
  induction r generalizing n with
  | zero =>
    have keep : Force.extend id Γ Γ := Atoms.EqLogic.keep fun _ a => a
    exact Force.pad (body keep Fin.elim0 Fin.elim0 (fun j => j.elim0) (fun j => j.elim0)
      (fun j => j.elim0)) (by omega)
  | succ r ih =>
    refine Force.pad (withSet (d:=max h d+r*2^20) a i (links 0) (links 0) ?_) (by omega)
    intro m Δ f j R R' edge l t
    refine ih (σ:=f ∘ σ ∘ Fin.succ) (τ:=f ∘ τ ∘ Fin.succ) (a.map j)
      (fun y => carry j (links y.succ)) ?_
    intro o Ξ g v X Y k l' t'
    have u := carry v l
    have w := carry v t
    rw [outputMap] at u w
    exact body (Force.comp j v) (Fin.cases (g R) X) (Fin.cases (g R') Y)
      (Fin.cases (carry v edge) k) (Fin.cases u l') (Fin.cases w t')

private theorem sameDirection {M P Q : HF.Formula (n+1)}
    (a : Pf (M :: Γ.map (rename Fin.succ)) (P.imp Q) h)
    (guard : depth M = 0) (l : depth P ≤ k) (r : depth Q ≤ k) (sm : k ≤ 2^240) :
    Pf Γ ((HF.Formula.all (M.imp P)).imp (.all (M.imp Q))) (h+16) := by
  let H := HF.Formula.all (M.imp P)
  let Ξ := M :: (H :: Γ).map (rename Fin.succ)
  have j : ∀ u ∈ M :: Γ.map (rename Fin.succ), u ∈ Ξ := by
    intro u i
    rcases List.mem_cons.mp i with rfl|i
    · exact List.mem_cons_self
    exact .tail _ (.tail _ i)
  have t : Pf (H :: Γ) H 0 := get List.mem_cons_self
  have b : Pf Ξ (M.imp P) 2 := by
    apply (t.fresh.weaken (Θ:=Ξ) (fun _ l => .tail _ l)).enlarge _ le_rfl
    simp only [price,K,depth,guard]; omega
  have act := Force.ap (a.weaken j) (Force.ap b (get (d:=0) List.mem_cons_self))
  apply act.impI.allI.impI.enlarge
  · simp only [price,K,depth,H,guard]; omega
  · omega

theorem sameGuard {M P Q : HF.Formula (n+1)}
    (a : Reading (M :: Γ.map (rename Fin.succ)) P Q k h)
    (guard : depth M = 0) (sm : k ≤ 2^240) :
    Reading Γ (.all (M.imp P)) (.all (M.imp Q)) (k+2) (h+16) := by
  have l := a.left
  have r := a.right
  exact ⟨by simp only [depth,guard]; omega,by simp only [depth,guard]; omega,
    sameDirection a.read guard l r sm, sameDirection a.write guard r l sm⟩

def point (x y A : Fin n) := ex (andF (ordered y.succ x.succ 0) (.mem 0 A.succ))

theorem throughPair (pair : Order.pairLaw n ∈ Γ)
    (sm : depth P ≤ k) (lo : 128 ≤ k) (hi : k ≤ 2^240)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ p, Pf Δ (ordered (f y) (f x) p) 24 →
        Reading Δ (rename f P) (.mem p (f A)) k h) :
    Reading Γ P (point x y A) k (h+512) := by
  let M := ordered y.succ x.succ 0
  let W := andF M (.mem 0 A.succ)
  have b : depth (point x y A) ≤ 128 := of_decide_eq_true rfl
  refine ⟨sm,b.trans lo,?_,?_⟩
  · let j := Force.comp (Force.addContext Γ P) (Order.added M (P :: Γ))
    have t := body j 0 (get List.mem_cons_self)
    have a := Force.ap t.read (carry (Order.added M (P :: Γ))
      (get (u:=P) (d:=0) List.mem_cons_self))
    have row : Goal (M :: (P :: Γ).map (rename Fin.succ))
        (entry A.succ y.succ x.succ) (max 0 (max h 0+1)+24+12) :=
      Goal.witness 0 ((done (get (d:=0) List.mem_cons_self)).leftRight (done a))
    have p := (Order.makePairs (List.mem_cons_of_mem P pair) y x).exE (q:=point x y A)
      (row (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    apply p.impI.enlarge _ (by omega)
    simp only [price,K,depth]; omega
  · let j := Force.comp (Force.addContext Γ (point x y A))
      (Order.added W (point x y A :: Γ))
    have u : Hit (W :: (point x y A :: Γ).map (rename Fin.succ)) W 0 :=
      ⟨get List.mem_cons_self,of_decide_eq_true rfl⟩
    have t := body j 0 u.left.pf
    have orig : Pf (point x y A :: Γ) (ex W) 0 := get List.mem_cons_self
    have p := orig.exE (q:=P) (Force.ap t.write u.right.pf)
      (of_decide_eq_true rfl) (by simp only [price,K]; omega)
    apply p.impI.enlarge _ (by omega)
    simp only [price,K,depth]; omega

end Calc
end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
