import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialOutputMul

/-! # Stable address coordinates under the quotient binder -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Strong (Pf pad get extra carry fit ap)
open SetArithmetic (Slots rename three)
open GraphKit (depth depth_ex depth_rename depth_and)
open MatrixEval (Arg E P)
open MatrixEval.Limited (wks top graph)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Mod Div)
open Calc (test openRegister openLiteral)
open Flag.Read (Reg)
open Unread (Output)
open private Line.rename_prod Line.rename_ex Line.rename_and Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m d e j k : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z a r i h w v U T D M q l L c b u t : Fin n} {p : HF.Formula n}
  {α β γ : E} {insert form : Bool}

open Alignment (Address)
open MatrixEval.Coding (pair)
variable {st : Trail.Stage B m}

/-- A source coordinate is stable even after register 11 has been rebound. -/
structure Coordinate (Γ : List (HF.Formula n)) (st : Trail.Stage B m) (f : Fin m → Fin n)
    (α : E) (x : Fin n) : Prop where
  here : Known Γ st.slots f st.reg α x (2^229)
  under : ∀ {m' : Nat} {Δ : List (HF.Formula m')} {g : Fin n → Fin m'},
    Force.extend g Γ Δ → ∀ y,
      Known Δ (st.push 11).slots (Fin.cases y (g ∘ f)) (st.push 11).reg α (g x) (2^229)

theorem Coordinate.reg (r : Reg st.slots f st.reg j x) (ne : j ≠ 11) :
    Coordinate Γ st f (.var j) x := by
  refine ⟨Known.pad (e:=2^229) (Known.reg r) (by decide),?_⟩
  intro m' Δ g _ y
  have rp : Flag.Register st f j x := r
  intro _ _ _ ext
  exact Known.pad (e:=2^229) (Known.reg ((rp.map g).push y ne)) (by decide) ext

theorem Coordinate.lit (r : Pf Γ (numeralF x j) 24) (small : j ≤ 1) :
    Coordinate Γ st f (.lit j) x := by
  refine ⟨Known.pad (e:=2^229) (Known.lit r small) (by decide),?_⟩
  intro m' Δ g e _
  have t := carry e r
  rw [Line.rename_num] at t
  intro _ _ _ ext
  exact Known.pad (e:=2^229) (Known.lit t small) (by decide) ext

theorem Coordinate.next (r : Reg st.slots f st.reg j x) (ne : j ≠ 11)
    (p : Pf Γ (successor x y) 24) :
    Coordinate Γ st f (.bin .add (.var j) (.lit 1)) y := by
  refine ⟨Known.pad (e:=2^229) (Known.next (Known.reg r) p) (by decide),?_⟩
  intro m' Δ g e z
  have rp : Flag.Register st f j x := r
  have t : Pf Δ (successor (g x) (g y)) 24 := carry e p
  intro _ _ _ ext
  exact Known.pad (e:=2^229) (Known.next (Known.reg ((rp.map g).push z ne)) t) (by decide) ext

def location (j : Nat) (α β γ : E) := pair (E.lit j) (pair α (pair β γ))

def divisor (α : E) := MatrixEval.Table.plus
  (MatrixEval.Table.times (.var 4) (MatrixEval.Table.plus α (.lit 1))) (.lit 1)

theorem knownLocation (q : Address Γ j i z a b h r w) (small : j ≤ 1)
    (dz : Known Γ s f ρ α z (2^229)) (aa : Known Γ s f ρ β a (2^229))
    (bb : Known Γ s f ρ γ b (2^229)) :
    Known Γ s f ρ (location j α β γ) i (2^230) := by
  exact Known.pad (e:=2^230) (Known.pair (Known.lit q.label small)
    (Known.pair dz (Known.pair aa bb q.inner) q.middle) q.outer) (by decide)

theorem knownModulus (r : Reg s f ρ 4 M) (md : Mod Γ M i t u b)
    (a : Known Γ s f ρ α i (2^230)) :
    Known Γ s f ρ (divisor α) b (2^231-2^228) := by
  have s : Pf Γ (successor i t) 24 := md.first.enlarge (by decide) (by decide)
  have p : Pf Γ (prodF M t u) 24 := md.product.enlarge (by decide) (by decide)
  have h : Pf Γ (successor u b) 24 := md.last.enlarge (by decide) (by decide)
  intro _ _ _ ext
  exact Known.pad (e:=2^231-2^228) (Known.next (Known.mul (Known.reg r) (Known.next a s) p) h) (by decide) ext

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
