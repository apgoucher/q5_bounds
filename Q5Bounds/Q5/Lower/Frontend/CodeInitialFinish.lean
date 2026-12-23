import Q5Bounds.Q5.Lower.Frontend.CodeInitialCases
import Q5Bounds.Q5.Lower.Frontend.CodeInitialReflect
import Q5Bounds.Q5.Lower.Frontend.CodeInitialRegular
import Q5Bounds.Q5.Lower.Frontend.CodeInitialLimit
import Q5Bounds.Q5.Lower.Frontend.CodeInitialOps

/-! # Both order laws at the critical rank -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf K get ap pad extend carry comp)
open Measure.Pinned (registered binary image ready emptyTail emptyProof renBinary bothWays)
open GraphKit.Premise (atIndex)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Q5Bounds.DoughertyJech.Embeddings.Relations (Basic resultF subF certificateFormula)
open Order.Compose (Hit done small sub level renLevel)
open Order.Compose
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E x y z u v w κ l W R U L Y i a b r t : Fin n}
  {p q : HF.Formula n}

def Tests (Γ : List (HF.Formula n)) (E : Fin n) : Prop :=
  ∀ q ∈ ops, Pf Γ (registered E q) 0

private theorem Tests.receipt (t : Tests Γ E) (i : Fin 17) :
    Pf Γ (registered E (ops.get i)) 0 :=
  t _ (List.get_mem ..)

theorem Tests.subset (t : Tests Γ E) :
    Pf Γ (registered E (.move (subF 0 1 : HF.Formula 2))) 0 := t.receipt 8

theorem Tests.laws (t : Tests Γ E) (op : Basic) :
    Pf Γ (registered E (.move (resultF op 0 1 2 3 : HF.Formula 4))) 0 := by
  apply t
  apply List.mem_append_right
  apply List.mem_map_of_mem
  cases op <;> simp

private theorem stageTogether
    (ord : Pf Γ (ordinalFormula κ) (2^238))
    (lim : Pf Γ (.all (.imp (.mem 0 κ.succ) (binary GraphKit.between 0 κ.succ))) (2^238))
    (cases : Pf Γ (.all (binary stageCase 0 κ.succ)) (2^238)) :
    Pf Γ (atIndex stage κ) (2^239) := by
  have sz := sizeCase (0 : Fin (n+1)) κ.succ
  have os : depth (ordinalFormula κ) ≤ 40 := of_decide_eq_true rfl
  have ls : depth (.all (.imp (.mem 0 κ.succ) (binary GraphKit.between 0 κ.succ))) ≤ 40 :=
    of_decide_eq_true rfl
  simp only [depth] at ls
  have second := lim.andI cases (capGap (by rw [depth_and]; simp only [depth]; omega))
  have both := ord.andI second (capGap (by simp only [depth_and,depth]; omega))
  exact pad both (by decide)

theorem ordersFit : depth Orders.both ≤ 750 := by
  have b := Source.Forcing.Realize.Critical.stageTight
  rw [Source.Forcing.Realize.dcStage,depth_and] at b
  omega

theorem Context.both (c : Context Γ E W R L Y κ l) (t : Tests Γ E)
    (r : Pf Γ (atIndex (Binary.law Orders.badF) R) 0) :
    Pf Γ (atIndex Orders.both κ) (2^241) := by
  have kl := c.toCore.ranks.1
  have st := c.toCore.critical
  have ord := pad (c.toCore.ord c.first) (show max 4 0 + 1 ≤ 2^238 by decide)
  have ne := Initial.nonempty kl st (c.operations .bot)
  have lim := Initial.limit kl st (t.receipt 0) c.fixedHead
  have reg : Regular Γ E R κ l :=
    ⟨c.upper.eq,c.domain,c.part.back,r,t.receipt 4,t.receipt 5,t.receipt 6,t.receipt 7,
      pad st (by decide),pad kl (by decide),
      fun j _ hx => pad ((c.toCore.map j).fixed hx) (by decide),
      fun j _ hx => pad ((c.toCore.map j).levelFixed hx) (by decide)⟩
  have a := reg.limitStage ord ne lim
  have b := allCases c.firstMove c.part.stairs c.domain c.part.back (t.receipt 1) (t.receipt 2)
    (t.receipt 3) (fun j _ h => (c.map j).casesIn h)
  have head := stageTogether ord lim b
  have sz : depth Orders.both ≤ 1000 := ordersFit.trans (by decide)
  rw [atIndex,Orders.both,Line.rename_and]
  exact pad (head.andI a (capGap (by
    unfold atIndex
    rw [← Line.rename_and,depth_rename]
    exact sz))) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end
