import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapPack
import Q5Bounds.Q5.Lower.Frontend.GenericZFDCCase

/-! # Introducing the five witnesses of a stage case

The last two slots are exactly the queried ordinal and critical point.
The other slots name the two actual levels, the image of the critical
point, the restricting graph and the target ordinal, newest first.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.DoughertyJech.Embeddings.Relations (certificateFormula)
open GraphKit
open Force (Pf K pad)
open Source.Forcing.Realize.Critical (caseDepth)
open private Line.rename_comp Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Prepared.Part Prepared.both Prepared.one
  from Q5Bounds.Q5.Lower.Frontend.CodePreparedPack

variable {n : Nat} {Γ : List (HF.Formula n)} {γ κ β E l U V : Fin n}

private def witness : HF.Formula 7 :=
  andF (ordinalFormula 4) <| andF (Order.Compose.level 5 1) <|
  andF (Order.Compose.level 4 0) <| andF (rename (three 1 0 3) certificateFormula) <|
  andF (entry 3 6 2) <| andF (.mem 5 2) (fixedOn 3 6)

private theorem bound : depth (Prepared.telescope 2 5 witness) ≤ 500 := by
  have g := caseDepth
  change depth ((ordinalFormula (0 : Fin 2)).imp
    ((HF.Formula.mem 1 0).imp (Prepared.telescope 2 5 witness))) ≤ 500 at g
  simp only [depth] at g
  omega

theorem stageWitness (ord : Pf Γ (ordinalFormula β) (2^231))
    (src : Pf Γ (Order.Compose.level γ U) 0)
    (dst : Pf Γ (Order.Compose.level β V) 0)
    (cert : Pf Γ (rename (three U V E) certificateFormula) (2^231))
    (kl : Pf Γ (entry E κ l) 1200) (gh : Pf Γ (.mem γ l) 1600)
    (fixed : Pf Γ (fixedOn E κ) 1000) :
    Pf Γ (Measure.Pinned.binary stageCase γ κ) (2^232) := by
  let f : Fin 7 → Fin n :=
    Fin.cases V (Fin.cases U (Fin.cases l (Fin.cases E (Fin.cases β (two γ κ)))))
  have rows : Prepared.Part Γ (rename f witness) (2^231) 144 := by
    simp only [witness,Order.Compose.level,Line.rename_and,Line.rename_comp,
      SetArithmetic.two_map,SetArithmetic.three_map]
    have piece {p : HF.Formula n} {d : Nat} (h : Pf Γ p d) (b : d ≤ 2^231) :=
      Prepared.one (pad h b)
    exact Prepared.both (Prepared.one ord) <| Prepared.both (piece src (by decide)) <|
      Prepared.both (piece dst (by decide)) <| Prepared.both (Prepared.one cert) <|
      Prepared.both (piece kl (by decide)) <| Prepared.both (piece gh (by decide))
        (piece fixed (by decide))
  have size := bound
  have packet := Prepared.closeBlock (r:=2) (m:=5) (u:=witness) (f:=f)
    (rows (capGap (by rw [depth_rename];rw [Prepared.telescopeDepth] at size;omega)))
    (capGap (size.trans (by decide)))
  have tail : f ∘ Prepared.shiftSlots 2 5 = two γ κ :=
    funext (Fin.cases rfl fun i => Fin.cases rfl (fun j => j.elim0) i)
  rw [tail] at packet
  let Δ := HF.Formula.mem κ γ :: ordinalFormula γ :: Γ
  have i : ∀ p ∈ Γ, p ∈ Δ := fun _ h => .tail _ (.tail _ h)
  change Pf Γ ((ordinalFormula γ).imp ((HF.Formula.mem κ γ).imp
    (rename (two γ κ) (Prepared.telescope 2 5 witness)))) (2^232)
  apply (packet.weaken i).impI.impI.enlarge _ (by decide)
  have h : depth (ordinalFormula γ) ≤ 20 := by
    simp only [ordinalFormula,Q5Bounds.Theory.transitiveFormula,depth_and,depth]
    decide
  simp only [K,price,depth,depth_rename]
  omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end
