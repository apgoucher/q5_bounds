import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryWrongStep
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySelectWeaken
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryReport

/-! # A wrong weakening arity gives an actual failed shape test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MP.Witness.Reach (Base)
open Trail (Fits Stage)
open Calc (Tree)
open AddSeed (Pf pad)

variable {n : Nat} {Γ : List (HF.Formula n)}
  {L Z X l D M i h k u c d v x y a r q : Fin n}

open MatrixEval.RejectPath.Unary (shapeTest)
open GraphKit (depth depth_and)
open Strong (get ap extra)
variable {b e : Fin n}

theorem limits30 (A : Base Γ) (B : Bounded Γ L X i h k u) (data : LineData Γ X b e i h k u)
    (nv : Pf Γ (number v) 0) (low : Pf Γ (.mem v L) 66000)
    (header : Parts Γ c x h) (child : Parts Γ a y q) (payload : Parts Γ q r u) :
    Limits Γ L c c v x y a r := by
  have hd := header.below A B.nl (pad data.head (by decide)) B.head
  have pl := payload.below A B.nl (pad data.payload (by decide)) B.payload
  have cd := child.below A B.nl payload.left pl.1
  have s := smallOf A B.nl header.left hd.1 (by decide)
  exact ⟨s,s,smallOf A B.nl (pad nv (by decide)) low (by decide),
    smallOf A B.nl header.right hd.2 (by decide),smallOf A B.nl child.right cd.2 (by decide),
    smallOf A B.nl child.left cd.1 (by decide),smallOf A B.nl payload.right pl.2 (by decide)⟩

private theorem lastWrong {α β γ : HF.Formula n}
    (tag : Fits Γ α (2^230)) (no : Fits Γ (β.imp .bot) (2^236)) :
    Fits Γ ((andF γ (α.imp β)).imp .bot) (2^238) := by
  intro sz
  let C := andF γ (α.imp β)
  have size : price C ≤ Strong.K ∧ price (C.imp .bot) ≤ Strong.K ∧
      depth α ≤ 2^245 ∧ depth (β.imp .bot) ≤ 2^245 := by
    simp only [price,Strong.K,C,depth,depth_and] at sz ⊢
    omega
  obtain ⟨sc,sr,sa,sb⟩ := size
  have z : Strong.Pf (C :: Γ) C 0 := get List.mem_cons_self
  have h := ap (z.right sc) (extra C (tag sa))
  exact (ap (extra C (no sb)) h).impI.enlarge (max_le le_rfl sr) (by decide)

theorem wrong30 (A : Base Γ) (nk : Pf Γ (number k) 0)
    (tag : Strong.Pf Γ (numeralF k 30) 0)
    (no : Strong.Pf Γ ((successor c a).imp .bot) 0) :
    Fits Γ ((stage.view (slots L Z X l D M i h k u c c v x y a r) shapeTest).imp .bot)
      (2^238) := by
  let f := slots L Z X l D M i h k u c c v x y a r
  have src : Flag.Register stage f 9 c := ⟨.there (.there (.there (.there (.there (.there .here))))),rfl,rfl⟩
  have dst : Flag.Register stage f 22 a := ⟨.there .here,rfl,rfl⟩
  have kt : Fits Γ (stage.view f (.eq (.var 7) (.lit 30))) (2^230) :=
    tagLiteral A 30 (by decide) nk tag
  exact lastWrong (γ:=stage.view f (.imp (.eq (.var 7) (.lit 29))
    (.both (.eq (.var 10) (.bin .add (.var 9) (.lit 1)))
      (.eq (.var 22) (.lit 9))))) kt (wrongStep A src dst no)

theorem reject30 (A : Base Γ) (B : Bounded Γ L X i h k u) (data : LineData Γ X b e i h k u)
    (nv : Pf Γ (number v) 0) (low : Pf Γ (.mem v L) 0)
    (zero : Strong.Pf Γ (numeralF v 0) 0) (tag : Strong.Pf Γ (numeralF k 30) 0)
    (header : Parts Γ c x h) (child : Parts Γ a y q) (payload : Parts Γ q r u)
    (no : Strong.Pf Γ ((successor c a).imp .bot) 0) :
    Strong.Pf Γ (bad MatrixEval.RejectPath.Unary.bad L Z X l D M i h k u) (2^238+4096) :=
  shapeSmall (limits30 A B data nv (pad low (by decide)) header child payload)
    (select30 A data.head data.label data.payload tag nv zero header child payload)
    (wrong30 A data.label tag no)
end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
end
