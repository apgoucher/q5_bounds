import Q5Bounds.Q5.Lower.Frontend.CodeDecideChildren
import Q5Bounds.Q5.Lower.Frontend.CodeSetOrderPairs
import Q5Bounds.Q5.Lower.Frontend.CodeCheckAdjoinBase

/-! # A check row with an empty tag is active at every condition

Use Pairing to build a tagged pair for the requested child. The graph
will supply its membership in the parent. The empty alternative in
the active-child formula then makes the condition irrelevant.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename)
open GraphKit (depth depth_ex)
open Order.Compose (Hit Goal done)
open private CodeInduction.Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Force
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p c y z t : Fin n} {f : Fin n → Fin m}

private theorem emptyAlternative {v : HF.Formula n} (e : Pf Γ (empty c) 0)
    (sm : depth v ≤ 100) : Pf Γ (orF (empty c) v) 16 := by
  let a := N (empty c)
  have bad : Pf (a :: Γ) .bot 1 := ap (get (d:=0) List.mem_cons_self) (Order.extra a e)
  apply (Order.extra (N v) bad).impI.classical.impI.enlarge
  · have l : depth (empty c) = 2 := rfl
    simp only [price,a,depth,K]
    omega
  · omega

private def singleton (w : Site n) (p c : Fin n) : HF.Formula n :=
  ex (andF (doubleton 0 0 c.succ) (andF (.mem 0 w.carrier.succ)
    (Certificate.belowF p.succ 0 w.carrier.succ w.order.succ)))

private theorem activeEntry (w : Site n) (p : Fin n)
    (e : Pf Γ (empty c) 0) (h : Pf Γ (entry z y c) d) :
    Pf Γ (child w p y z) (max d 16 + 36) := by
  have a : Pf Γ (orF (empty c) (singleton w p c)) 16 :=
    emptyAlternative e (of_decide_eq_true rfl)
  have out : Goal Γ (child w p y z) (max d 16 + 36) := by
    refine Goal.witness c ?_
    rw [CodeInduction.Line.rename_and,entryEq]
    exact (done h).leftRight (done a)
  exact out ((Atoms.EqLogic.activeDepth ..).trans (by decide))

private theorem activatePair (w : Site n) (p : Fin n)
    (e : Pf Γ (empty c) 0) (a : Pf Γ (ordered y c t) 0)
    (l : Pf Γ (.mem t z) d) : Pf Γ (child w p y z) (d+72) := by
  exact pad (activeEntry w p e (entryIntro a l)) (by omega)

private theorem givenTag (e : Pf Γ (empty c) 0) (o : Pf Γ (ordered y c t) 0) :
    Pf Γ (tag y t) 36 := by
  have out : Goal Γ (tag y t) 36 := by
    refine Goal.witness c ?_
    rw [CodeInduction.Line.rename_and,orderedEq]
    exact (done e).leftRight (done o)
  exact out (of_decide_eq_true rfl)

private theorem pairPrice (y c : Fin n) : price (Order.pairs y c) + 64 ≤ K := by
  have w := ordDepth y.succ c.succ 0
  rw [price,Order.pairs,depth_ex]
  unfold K
  omega

private theorem activePrice (w : Site n) (p y z : Fin n) :
    price (child w p y z) + 64 ≤ K :=
  Order.room ((Atoms.EqLogic.activeDepth w p y z).trans (by decide))

theorem carryPair (i : Force.extend f Γ Δ) (pair : Order.pairLaw n ∈ Γ) :
    Order.pairLaw m ∈ Δ := i (Order.pairLaw n) pair

/-- To prove activity it suffices that any pair tagged by the empty
set belongs to the parent. Both witnesses remain local to this proof. -/
theorem fromTags (w : Site n) (p y z : Fin n) (pair : Order.pairLaw n ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512)
    (give : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ t, Pf Δ (tag (f y) t) 512 → Pf Δ (.mem t (f z)) d) :
    Pf Γ (child w p y z) (max d 512 + 168) := by
  let A := empty (0 : Fin (n+1))
  let Δ := A :: Γ.map (rename Fin.succ)
  let B := ordered y.succ.succ 1 0
  let Θ := B :: Δ.map (rename Fin.succ)
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=A)
  have j := Atoms.Mem.bind (Γ:=Δ) (a:=B)
  have e : Pf Θ (empty 1) 0 := carry j (get (u:=A) List.mem_cons_self)
  have o : Pf Θ B 0 := get List.mem_cons_self
  have h := givenTag (y:=y.succ.succ) (t:=0) e o
  have l : Pf Θ (.mem 0 z.succ.succ) d := give (comp i j) 0 (pad h (by decide))
  have ac := activatePair (y:=y.succ.succ) (z:=z.succ.succ) (t:=0) ((w.map Fin.succ).map Fin.succ) p.succ.succ e o l
  have r := (Order.makePairs (carryPair i pair) y.succ 0).exE
    (q:=child (w.map Fin.succ) p.succ y.succ z.succ) ac
    (pairPrice _ _) (activePrice _ _ _ _)
  exact pad (zero.exE (q:=child w p y z) r (of_decide_eq_true rfl)
    (activePrice _ _ _ _)) (by omega)

end Q5Bounds.Frontend.SetProof.Decide.Graph
end
