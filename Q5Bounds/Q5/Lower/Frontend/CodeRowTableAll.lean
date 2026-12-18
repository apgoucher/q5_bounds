import Q5Bounds.Q5.Lower.Frontend.CodeRowTableAllSix
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableBinary
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableBinder

/-! # All nine comparison rules in a shared table -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P)
open Trail (Stage Fits)
open Calc (Tree)
open Recognize (site)

variable {B : SortContext sig} {n m : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {ρ : Fin 17 → Fin n} {μ : Mode n}
  {L R l M c v : Fin n} {p : P}

theorem Live.shared (rules : ShortRules)
    (scope : Force.extend ρ seeded Γ) (paid : Paid Γ additional)
    (out : Output Γ t f L R l M c v) (radius : Tree Γ t.slots f t.reg (.var 14) R 3)
    (data : μ.Holds Γ ρ l M v) (stable : μ.Stable Γ ρ) :
    Stage.Shared Γ t f L μ.cap := by
  have both (flag : Bool) : Stage.Test Γ t f L
      (Stage.Clause.hit 1 (constantExpr flag) (constantExpr flag)) μ.cap := by
    intro w Δ g e z a b x y k hz _ _ _ _ _
    have i := Force.comp scope e
    have s := atSix (out.map e) (radius.map e) (contextAt i) (decoderGround.map i)
      (data.contents.map e) z a b x y k hz
    exact (s.constant flag).pad μ.room
  have useRule {p : P} (run : SixOperands p) : Stage.Test Γ t f L p μ.cap :=
    Live.launch scope paid out radius data stable run
  refine ⟨?_,useRule ?_,both false,both true,useRule ?_,useRule ?_,useRule ?_,
    useRule ?_,useRule ?_⟩
  · intro w Δ g e z a b x y k hz ha hb hx hy hk
    exact (boundRule scope paid out radius data.contents e z a b x y k hz ha hb hx hy hk).pad μ.room
  · exact fun r a _ x _ _ _ => (rules.app r a x).pad (Mode.room _)
  · exact fun r a b x y _ _ => (rules.relation r a b x y).pad (Mode.room _)
  · exact fun r a b x y _ _ => (rules.equality r a b x y).pad (Mode.room _)
  · exact fun r a _ x _ _ _ => (rules.negation r a x).pad (Mode.room _)
  · exact fun r a b x y k _ => (r.binary a b x y k).pad (Mode.room _)
  · exact fun r a _ x _ k s => r.binder a x k s

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
