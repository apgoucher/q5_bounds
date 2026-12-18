import Q5Bounds.Q5.Lower.Frontend.CodeRowGateBinary
import Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderStack

/-! # Evaluating an implication under a quantifier

Bind a new member of the universe, then bind any stack representing
that extension. The stack is live by pair closure and uniqueness. Cut
this fact into the context before applying the decoder equation, so
the local rule uses the same guard as it does at the parent assignment.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open SetArithmetic (rename)
open GraphKit (depth)
open Strong (Pf get pad extra fit bind carry)
open MP (sat satDepth)
open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open Propositional (law combine lawSize)

variable {n m : Nat} {Γ : List (HF.Formula n)} {U D a x y t r σ : Fin n}

def allImp (U D a x y σ : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 U.succ)
    (.all (.imp (ordered 1 σ.succ.succ 0)
      (.imp (sat U.succ.succ D.succ.succ a.succ.succ 0)
        (.imp (sat U.succ.succ D.succ.succ x.succ.succ 0)
          (sat U.succ.succ D.succ.succ y.succ.succ 0))))))

theorem allImpMap (f : Fin n → Fin m) (U D a x y σ : Fin n) :
    rename f (allImp U D a x y σ) = allImp (f U) (f D) (f a) (f x) (f y) (f σ) := by
  simp only [allImp,rename,MP.satMap,Order.renameOrdered]
  rfl

private theorem impAt (A : Base Γ) (G : Ground Γ U)
    (live : Pf Γ (.mem σ U) 8192) (na : Pf Γ (number a) 512)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (tag : Pf Γ (numeralF t 7) 0) (outer : Pf Γ (pairF t r a) 0)
    (inner : Pf Γ (pairF x y r) 0) :
    Pf Γ ((sat U D a σ).imp ((sat U D x σ).imp (sat U D y σ))) (2^233+24) := by
  have e := binary (D:=D) 7 (by decide) A G live na nx ny tag outer inner
  exact e.left (fit ((lawSize (by rw [satDepth]; decide) ((satCombineSize ..).trans (by decide))).trans (by decide)))

theorem stackImp (A : Base Γ) (G : Ground Γ U)
    (live : Pf Γ (.mem σ U) 8192) (na : Pf Γ (number a) 512)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (tag : Pf Γ (numeralF t 7) 0) (outer : Pf Γ (pairF t r a) 0)
    (inner : Pf Γ (pairF x y r) 0) :
    Pf Γ (allImp U D a x y σ) (2^234) := by
  let p := HF.Formula.mem 0 U.succ
  let q := ordered 1 σ.succ.succ 0
  let s := HF.Formula.mem 0 U.succ.succ
  let Δ := p :: Γ.map (rename Fin.succ)
  let Θ := q :: Δ.map (rename Fin.succ)
  have i := Force.comp (bind Γ p) (bind Δ q)
  have head : Pf Δ p 0 := get List.mem_cons_self
  have added : Pf Θ s 8448 := liveStack (h:=1) (x:=σ.succ.succ) (τ:=0)
    (G.map i) (carry i live) (Strong.raise q head) (get List.mem_cons_self)
  have j := Force.comp i (Force.addContext Θ s)
  have h := impAt (D:=D.succ.succ) (σ:=0) (A.map j) (G.map j)
    (get List.mem_cons_self) (MP.numMap j na) (MP.numMap j nx) (MP.numMap j ny)
    (MP.Tag.mapLit j tag) (MP.Tag.mapPair j outer) (MP.Tag.mapPair j inner)
  have out := h.inlineProof added
  apply out.impI.allI.impI.allI.enlarge
  · simp only [price,p,q,Strong.K,Function.comp_apply,id_eq,depth,satDepth,DecoderLookup.orderedDepth]
    omega
  · decide

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end
