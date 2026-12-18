import Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnaryMatch
import Q5Bounds.Q5.Lower.Frontend.CodeRowGateSelect
import Q5Bounds.Q5.Lower.Frontend.CodeRowGatePositiveLaw

/-! # Truth equations for negation and the two nullary gates

All three cases use the actual satisfaction histories. The zero and
negation cases rule out the same six alternatives in the parser.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MP.Witness.Reach (Base)
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf K ap get extra pad carry fit)
open HistoryAgreement.Graph (Ground formulaView formulaViewDepth)
open MP (sat satDepth satMap Move)
open private Line.rename_or Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  Line.rename_num Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {U D a b c i j x y u v t σ z : Fin n}

open Propositional (law signed)

/-- At labels ≤ 4, a true formula can only be an atom or a negation. -/
theorem nonbinary (L : Label Γ U a k) (small : k ≤ 4)
    (atom : Move Γ (andF (rename (two D a) decoder.atomic)
      (rename (Decoder.four U D a σ) decoder.value)) q d)
    (unary : Move Γ (notCase U D a σ) q e)
    (bounds : max d e ≤ 2^225+10000) : Move Γ (formulaView U D a σ) q (2^226) := by
  rw [formulaView]
  refine selectMoves (dc:=2^225+120) (dd:=2^225+120) (de:=2^225+120)
    (df:=2^225+120) (dg:=2^225+66) (dh:=2^225+66) atom unary ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact Move.eliminate (Move.eliminate (L.fresh.fresh.pairCase 5 (by decide) (by omega)))
  · exact Move.eliminate (Move.eliminate (L.fresh.fresh.pairCase 6 (by decide) (by omega)))
  · exact Move.eliminate (Move.eliminate (L.fresh.fresh.pairCase 7 (by decide) (by omega)))
  · exact Move.eliminate (Move.eliminate (L.fresh.fresh.pairCase 8 (by decide) (by omega)))
  · exact Move.eliminate (L.fresh.oneCase 9 (by decide) (by omega))
  · exact Move.eliminate (L.fresh.oneCase 10 (by decide) (by omega))
  · omega

theorem fromNeg (C : MP.Context Γ U) (tag : Pf Γ (numeralF t 4) 0)
    (outer : Pf Γ (pairF t x a) 0) :
    Move Γ (formulaView U D a σ) ((sat U D x σ).imp .bot) (2^226) := by
  have L := Label.ofPair C (pad tag (by decide)) (pad outer (by decide)) (by decide)
  refine nonbinary (e:=2^225+6400+54) L (by decide) (L.atomCase (by decide)) ?_ ?_
  · unfold notCase
    apply Move.eliminate
    rw [rename,satMap,rename]
    have h : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) :=
      fun _ i => List.mem_map_of_mem i
    exact negMatch (C.map h) (MP.Tag.mapPair h outer)
  · decide

theorem fromFalse (C : MP.Context Γ U) (tag : Pf Γ (numeralF t 0) 0)
    (outer : Pf Γ (pairF t x a) 0) :
    Move Γ (formulaView U D a σ) .bot (2^226) := by
  have L := Label.ofPair C (pad tag (by decide)) (pad outer (by decide)) (by decide)
  refine nonbinary (e:=2^225+12+54) L (by decide) (falseAtom L) ?_ ?_
  · unfold notCase
    exact Move.eliminate (L.fresh.oneCase 4 (by decide) (by decide))
  · decide

theorem negShort (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (_nt : Pf Γ (number t) 512) (nx : Pf Γ (number x) 512)
    (tag : Pf Γ (numeralF t 4) 0) (outer : Pf Γ (pairF t x a) 0) :
    Pf Γ (law (sat U D a σ) ((sat U D x σ).imp .bot)) (2^232+2048) := by
  let Q := (sat U D x σ).imp .bot
  refine lawOfViewShort G na (by rw [depth,satDepth,depth]; decide)
    (fromNeg (baseContext A G) tag outer) ?_
  exact pad (negInto (D:=D) (A.map (Force.addContext Γ Q)) (extra Q live)
    (extra Q nx) (extra Q tag) (extra Q outer) (get List.mem_cons_self)) (by decide)

theorem neg (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (_nt : Pf Γ (number t) 512) (nx : Pf Γ (number x) 512)
    (tag : Pf Γ (numeralF t 4) 0) (outer : Pf Γ (pairF t x a) 0) :
    Pf Γ (law (sat U D a σ) ((sat U D x σ).imp .bot)) (2^233) :=
  pad (negShort A G live na _nt nx tag outer) (by decide)

theorem constantShort (v : Bool) (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (_nt : Pf Γ (number t) 512) (nx : Pf Γ (number x) 512)
    (tag : Pf Γ (numeralF t (if v then 1 else 0)) 0) (outer : Pf Γ (pairF t x a) 0)
    (_zero : Pf Γ (numeralF x 0) 0) :
    Pf Γ (signed v (sat U D a σ)) (2^232+2048) := by
  have h := formulaViewDepth U D a σ
  have s : price (DecoderLookup.iffF (sat U D a σ) (formulaView U D a σ)) ≤ K :=
    fit (by rw [DecoderLookup.iffDepth,satDepth]; omega)
  have eq := G.formulaEquation na D σ
  cases v with
  | true => exact pad (ap (eq.right s) (trueInto live nx tag outer)) (by decide)
  | false =>
    let P := sat U D a σ
    have f := fromFalse (D:=D) (σ:=σ) (baseContext A G) tag outer
      ((formulaViewDepth ..).trans (by decide)) (of_decide_eq_true rfl)
    have bad := ap (extra P f) (ap (extra P (eq.left s)) (get (d:=0) List.mem_cons_self))
    exact pad (Recognize.close ((satDepth ..).le.trans (by decide))
      (of_decide_eq_true rfl) bad) (by decide)

theorem constant (v : Bool) (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (_nt : Pf Γ (number t) 512) (nx : Pf Γ (number x) 512)
    (tag : Pf Γ (numeralF t (if v then 1 else 0)) 0) (outer : Pf Γ (pairF t x a) 0)
    (_zero : Pf Γ (numeralF x 0) 0) :
    Pf Γ (signed v (sat U D a σ)) (2^233) :=
  pad (constantShort v A G live na _nt nx tag outer _zero) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end
