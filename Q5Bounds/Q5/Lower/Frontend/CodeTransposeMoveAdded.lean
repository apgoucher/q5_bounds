import Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveBefore
import Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveBelow
import Q5Bounds.Q5.Lower.Frontend.CodeTransposeMovePiece

/-! # Admissibility after adjoining a missing key

Below an old key the new pair cannot occur, since the original
graph already covers every earlier key. Below the new key itself,
irreflexivity excludes the pair. Both recursion equations therefore
transfer by agreement on earlier entries.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf N get pad carry)
open SetArithmetic (three)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Hit)
open Table (admissible noSelf renAdm)
variable {n : Nat} {Γ : List (HF.Formula n)}
  {G D i j x y τ β : Fin n}

private theorem existing (e : EqEnv Γ) (g : Pf Γ (admissible G τ β) 0)
    (absent : Pf Γ (N (ex (entry G.succ i.succ 0))) 0)
    (z : Inserted Γ G i j D) (a : Pf Γ (entry G x y) 0) :
    Pf Γ (piece D τ β x y) (2^192) := by
  have r : BelowEntries Γ D G x := by
    apply z.before
    intro m Δ f h t p q
    have v := carry h g
    rw [renAdm] at v
    exact notEarlier (i:=f i) (u:=f y) (e.map h) v (carry h absent) (carry h a) p q
  exact carryPiece (z.includes x) r (pad (readPiece g a).pf (by decide))

private theorem insertedAt (e : EqEnv Γ) (irr : Order.closed n noSelf ∈ Γ)
    (q : Pf Γ (piece G τ β i j) (2^140)) (z : Inserted Γ G i j D)
    (h : Pf Γ (andF (.eq x i) (.eq y j)) 0) :
    Pf Γ (piece D τ β x y) (2^192+12200) := by
  have r : BelowEntries Γ D G i := by
    apply z.before
    intro m Δ f a t p b
    exact notSelf (e.map a) (a _ irr) p b
  have v := carryPiece (z.includes i) r q
  have l := e.symm (h.left (of_decide_eq_true rfl))
  have w := e.symm (h.right (of_decide_eq_true rfl))
  exact changeTwo e (piece (2 : Fin 5) 3 4 0 1) ((sizePiece ..).trans (by decide))
    (three D τ β) l w v

private theorem adjoinAt (e : EqEnv Γ) (irr : Order.closed n noSelf ∈ Γ)
    (g : Pf Γ (admissible G τ β) 0) (absent : Pf Γ (N (ex (entry G.succ i.succ 0))) 0)
    (q : Pf Γ (piece G τ β i j) (2^140)) (z : Inserted Γ G i j D)
    (a : Pf Γ (entry D x y) 0) : Pf Γ (piece D τ β x y) (2^193) := by
  let P := entry G x y
  let Q := andF (.eq x i) (.eq y j)
  have k : Hit Γ (orF P Q) 1800 := ⟨z.invert a,of_decide_eq_true rfl⟩
  have left := existing (x:=x) (y:=y) (e.push P) (extra P g) (extra P absent)
    (z.map (Force.addContext Γ P)) (get List.mem_cons_self)
  have right := insertedAt (x:=x) (y:=y) (e.push Q) (.tail _ irr) (extra Q q)
    (z.map (Force.addContext Γ Q)) (get List.mem_cons_self)
  exact pad (Decide.Graph.casesOr (R:=piece D τ β x y) k
    ((sizePiece ..).trans (by decide)) left right) (by decide)

theorem adjoin (e : EqEnv Γ) (irr : Order.closed n Table.noSelf ∈ Γ)
    (g : Pf Γ (Table.admissible G τ β) 0)
    (absent : Pf Γ (N (ex (entry G.succ i.succ 0))) 0)
    (q : Pf Γ (piece G τ β i j) (2^140)) (z : Inserted Γ G i j D) :
    Pf Γ (Table.admissible D τ β) (2^201) := by
  refine pad (buildGraph (G:=D) (τ:=τ) (β:=β) (d:=2^193) ?_) (by decide)
  intro m Δ f h x y a
  have v := carry h g
  have w := carry h q
  rw [renAdm] at v
  rw [renPiece] at w
  exact adjoinAt (i:=f i) (e.map h) (h _ irr) v (carry h absent) w (z.map h) a

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
