import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflZero
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupTop

/-! # Common use of the term and formula rows at depth zero -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (tagged)
open Propositional (law)
open Term (tripleMap)
open GraphKit (depth_ex)
open private Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {A B C L M s z b τ : Fin n} {insert form : Bool}

open MatrixEval.RejectPath
variable {ps : List (HF.Formula 5)}

theorem tested (rule : Head) (rows : CertifiedRows ps)
    (e : Force.extend f seeded Γ) (paid : Paid Γ ps) (test : Tester Inst.bad Γ f)
    (q : Query Γ f 0 x x x) (p : Query Γ f 1 x a b)
    (nx : Pf Γ (number x) 512) (na : Pf Γ (number a) 512) (nb : Pf Γ (number b) 512)
    (val : Pf Γ (tripleF (f (site 4)) x (f 9) v) 0)
    (head : Pf Γ (.mem v (f (site 2))) 0) (stack : Pf Γ (ordered v (f 9) s) 24)
    (live : Pf Γ (.mem s (f (site 2))) 24)
    (nz : Pf Γ (number z) 0) (zero : Pf Γ (empty z) 0) :
    Pf Γ (law (sat (f (site 2)) (f (site 3)) a s)
      (sat (f (site 2)) (f (site 3)) b (f 9))) (rowCost+8458) := by
  have u := rows e paid test q q nx nx nx nz zero
  have r := rows e paid test q p nx na nb nz zero
  have eq := rootAlignment rule Vac.explicitTail
    (lookupBase.map e) (decoderGround.map e) paid.adjoin (Refl.terms e)
    (pad live (by decide)) (carry e liveAssignment) head stack zero val u
  exact rowUse (insert:=true) (form:=true) r eq

theorem fromRows (rows : CertifiedRows ps) : Substitute ps := by
  have rule : Head := by
    intro m Θ U T v t s a z A G paid terms live head stack na tag zero
    exact Unary.Lookup.top A G paid terms live head stack na tag zero
  intro n Γ f e paid test x a b v s q p nx na nb val head stack live
  let U := f (site 2)
  let D := f (site 3)
  let Q := law (sat U D a s) (sat U D b (f 9))
  have sz : depth Q ≤ 194 := by simp only [Q,law,depth_and,depth,satDepth];decide
  let N := number (0 : Fin (n+1))
  let E := empty (0 : Fin (n+1))
  let P := andF N E
  let Δ := P :: Γ.map (rename Fin.succ)
  have i := Force.comp (Strong.bind Γ P)
    (Force.comp (Force.addContext Δ N) (Force.addContext (N :: Δ) E))
  have tr := carry i val
  rw [tripleMap] at tr
  have ord := carry i stack
  rw [Order.renameOrdered] at ord
  have w := tested rule rows (Force.comp e i) (paid.map i) (test.map i)
    (q.map i) (p.map i) (MP.numMap i nx) (MP.numMap i na) (MP.numMap i nb)
    tr (carry i head) ord (carry i live) (z:=0) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have z : Pf Δ P 0 := get List.mem_cons_self
  have c : price P ≤ Strong.K := of_decide_eq_true rfl
  have t : Pf Δ (rename Fin.succ Q) (rowCost+8600) := by
    simp only [Q,law,Line.rename_and,rename,MP.satMap]
    exact pad ((w.inlineProof (extra N (z.right c))).inlineProof (z.left c)) (by decide)
  have exz := (DecoderArithmetic.Values.zero (lookupBase.map e).facts.data).enlarge
    (show AddSeed.K ≤ Strong.K by decide) le_rfl
  have result := exz.exE (q:=Q) t (of_decide_eq_true rfl) (Strong.room (sz.trans (by decide)))
  exact ⟨pad (result.left (fit (sz.trans (by decide)))) (by decide),
    pad (result.right (fit (sz.trans (by decide)))) (by decide)⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
