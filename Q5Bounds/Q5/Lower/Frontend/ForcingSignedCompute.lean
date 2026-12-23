import Q5Bounds.Q5.Lower.Frontend.ForcingSignedRead

/-! The compiled table query uses the carrier at slot 1 as its evaluation point. -/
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

open GraphKit.Table (compile hasF)
open private twoMore from Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinTests

private theorem compileBound (a : HF.Formula r) (p c d s e b : Fin n) (σ : Fin r → Fin n) :
    depth (compile a p c d s e b σ) ≤ 32 + 4 * depth a := by
  induction a generalizing n with
  | bot => exact Nat.zero_le _
  | eq i j | mem i j =>
    have sm (w : Fin n) : depth (hasF w p (σ i) (σ j)) = 30 := rfl
    simp only [compile,sm,depth]
    decide
  | imp a b l v =>
    have a₁ := l 0 c.succ d.succ s.succ e.succ b.succ (Fin.succ ∘ σ)
    have b₁ := v 0 c.succ d.succ s.succ e.succ b.succ (Fin.succ ∘ σ)
    have sm : depth (entry d.succ 0 p.succ) = 24 := rfl
    simp only [compile,depth,sm]
    omega
  | all a l =>
    have a₁ := l p.succ c.succ d.succ s.succ e.succ b.succ (Fin.cases 0 (Fin.succ ∘ σ))
    simp only [compile,depth]
    omega

private theorem witnessAt {P : HF.Formula (n+1)} (f : Fin n → Fin m) (x : Fin m)
    (s : depth P ≤ 8192) (w : Pf Δ (rename (Fin.cases x f) P) d) :
    Pf Δ (rename f (ex P)) (d+12) := by
  rw [Line.rename_ex]
  refine Deriv.exI x ?_ (by simp only [price,K,depth_ex,depth_rename]; omega)
  have e : atSlot x ∘ Fin.cases 0 (Fin.succ ∘ f) = Fin.cases x f :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [Line.rename_comp,e]
  exact w

private theorem writeValue {u v : HF.Formula n} (a : Reading Γ u v 2200 h) :
    Pf Γ (value u v) (h+24) := by
  have l := a.left
  have r := a.right
  exact Force.pad (a.read.andI a.write (by simp only [price,K,depth_and,depth]; omega)) (by omega)

private theorem packValues (t : Pf Γ (entry e R R') h)
    (l : Reading Γ P (.mem x R) 2200 d)
    (v : Reading Γ Q (.mem y R') 2200 d) (pay : h ≤ d) :
    Pf Γ (andF (entry e R R') (andF (value P (.mem x R)) (value Q (.mem y R'))))
      (d+72) := by
  have s := l.left
  have r := v.left
  have ent : depth (entry e R R') = 24 := rfl
  have both := (writeValue l).andI (writeValue v) (by
    simp only [price,K,value,depth_and,depth]; omega)
  exact Force.pad (t.andI both (by simp only [price,K,value,depth_and,depth,ent]; omega)) (by omega)

private def testPair (P Q : HF.Formula n) (e x y : Fin n) :=
  andF (entry e.succ.succ 1 0)
    (andF (value (rename twoMore P) (.mem x.succ.succ 1))
      (value (rename twoMore Q) (.mem y.succ.succ 0)))

private theorem testPairAt (f : Fin n → Fin m) (u v : Fin m) :
    rename (Fin.cases v (Fin.cases u f)) (testPair P Q e x y) =
      andF (entry (f e) u v) (andF (value (rename f P) (.mem (f x) u))
        (value (rename f Q) (.mem (f y) v))) := by
  have g : Fin.cases v (Fin.cases u f) ∘ twoMore = f := rfl
  simp only [testPair,value,Line.rename_and,rename,Line.rename_comp,g]
  rfl

private theorem twoWitnesses {p : HF.Formula (n+2)} (f : Fin n → Fin m) (u v : Fin m)
    (s : depth p ≤ 4096) (w : Pf Δ (rename (Fin.cases v (Fin.cases u f)) p) d) :
    Pf Δ (rename f (ex (ex p))) (d+24) :=
  witnessAt (P:=ex p) f u (by rw [depth_ex]; omega)
    (witnessAt (P:=p) (Fin.cases u f) v (s.trans (by decide)) w)

private theorem paired {u v : Fin m} (f : Fin n → Fin m)
    (s : depth (testPair P Q e x y) ≤ 4096) (t : Pf Δ (entry (f e) u v) h)
    (l : Reading Δ (rename f P) (.mem (f x) u) 2200 (h+2^80))
    (r : Reading Δ (rename f Q) (.mem (f y) v) 2200 (h+2^80)) :
    Pf Δ (rename f (ex (ex (testPair P Q e x y)))) (h+2^90) := by
  refine Force.pad (twoWitnesses (d:=h+2^80+72) f u v s ?_) (by omega)
  rw [testPairAt]
  exact packValues t l r (Nat.le_add_right ..)

theorem Scope.computeFrom (run : Calc.PointTransfer) (b : Scope Γ e H U V (12*T))
    (E F : Site n) (X Y Z W p q : Fin n) (σ τ : Fin 3 → Fin n) (a : HF.Formula 3)
    (sa : depth a ≤ 100) (live : ∀ j, Pf Γ (.mem (args E X Y p σ j) U) (12*T))
    (links : ∀ j, Pf Γ (entry e (args E X Y p σ j) (args F Z W q τ j)) (12*T)) :
    Pf Γ (computation E F U X Y V Z W e p q σ τ a) (14*T) := by
  have bound : depth (GraphKit.Table.run a) ≤ 1024 := by
    unfold GraphKit.Table.run
    exact (compileBound ..).trans (by omega)
  let P := testPair (test E U X Y p σ a) (test F V Z W q τ a) e E.carrier F.carrier
  have size : depth P ≤ 4096 := by
    have l := Measure.relDepth (GraphKit.Table.run a) U (args E X Y p σ)
    have r := Measure.relDepth (GraphKit.Table.run a) V (args F Z W q τ)
    have ent : depth (entry e.succ.succ 1 0) = 24 := rfl
    simp only [P,testPair,value,test,depth_and,depth,depth_rename,ent]
    omega
  have s : depth (ex (ex P)) ≤ 8192 := by rw [depth_ex,depth_ex]; omega
  refine Force.pad (b.proveFrom (P:=ex (ex P)) run (GraphKit.Table.run a) 1 bound (by decide) (Calc.massRun a sa)
    (σ:=args E X Y p σ) (τ:=args F Z W q τ) live links s ?_) (by decide)
  intro m Δ f _ R R' t l v
  exact paired f size t l v

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
