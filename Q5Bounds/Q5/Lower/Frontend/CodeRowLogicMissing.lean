import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialCounter

/-! # Sending a finite comparison table to the substitution scanner

Choose the four table parameters first. The scanner may subsequently
increase its search limit or assign its other registers. All four
parameters are bounded by one old number, independent of that choice.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MatrixEval (P E)
open MatrixEval.RejectPath
open MP.Witness.Reach (Base)
open Trail (Fits Stage Small)
open DecoderArithmetic.Unpair (before)
open AddSeed (Pf pad)
open SetArithmetic (rename)
open private Line.rename_or from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {s L u r l c b x y t : Fin n} {ρ : Fin 20 → Fin n}

def stage := (((queryStage.push 14).push 2).push 3).push 4

def slots (ρ : Fin 20 → Fin n) (r l c b : Fin n) : Fin 24 → Fin n :=
  Fin.cases b (Fin.cases c (Fin.cases l (Fin.cases r ρ)))

def covers := P.lt (MatrixEval.Table.plus (MatrixEval.Table.plus
  (.lit 0) (.var 13)) (.var 21)) (.var 14)

def absent (k : Nat) := P.neg (MatrixEval.Table.row k (.lit 0) (.var 13) (.var 21))

def priceLimit : Nat := 2^232 + 2^225

theorem send (lim : queryStage.Limit ρ L)
    (R : Small Γ L r (2^230)) (A : Small Γ L l (2^230))
    (C : Small Γ L c (2^230)) (B : Small Γ L b (2^230))
    (h : Fits Γ (stage.view (slots ρ r l c b) covers) priceLimit)
    (closed : Fits Γ (stage.view (slots ρ r l c b) Inst.closeCheck) priceLimit)
    (no : Fits Γ (stage.view (slots ρ r l c b) (absent k)) priceLimit) :
    Fits Γ (queryStage.view ρ (Inst.missing k)) (2^232+2^226) := by
  let p := P.both covers (.both Inst.closeCheck (absent k))
  have e := lim.push r 14
  have a := e.push l 2
  have w := Stage.pick (j:=4) (p:=p) (a.push c 3) B
    (Stage.both h (Stage.both closed no))
  have j := Stage.pick (j:=3) (p:=.ex 4 p) a C w
  have i := Stage.pick (j:=2) (p:=.ex 3 (.ex 4 p)) e A j
  exact (Stage.pick (j:=14) (p:=.ex 2 (.ex 3 (.ex 4 p))) lim R i).pad (by decide)

structure Entry (Γ : List (HF.Formula n)) (s u : Fin n) : Prop where
  numberAt : Pf Γ (number u) 48
  le : Pf Γ (before u s) (2^227)

theorem Entry.access {L : Fin m} (a : Entry Γ s u) (e : Force.extend g Γ Δ) (A : Base Δ)
    (ns : Pf Γ (number s) 0) (nl : Pf Δ (number L) 0) (h : Pf Δ (.mem (g s) L) 0) :
    Small Δ L (g u) (2^230) := by
  have b := DecoderArithmetic.Values.carry e a.le
  rw [before,Line.rename_or,rename,rename] at b
  have t := MP.Strict.weakStrict A.facts
    (pad (DecoderArithmetic.Values.num e ns) (by decide)) (pad nl (by decide)) b h
  exact smallOf A nl (DecoderArithmetic.Values.num e a.numberAt) t (by decide)

/-- The four witnesses are chosen in the original context. -/
structure Packet (Γ : List (HF.Formula n)) (s r l c b : Fin n) : Prop where
  index : Pf Γ (number s) 0
  radius : Entry Γ s r
  length : Entry Γ s l
  value : Entry Γ s c
  modulus : Entry Γ s b

def Valid (Γ : List (HF.Formula n)) (k : Nat) (ρ : Fin 20 → Fin n)
    (r l c b : Fin n) :=
  Fits Γ (stage.view (slots ρ r l c b) covers) priceLimit ∧
  Fits Γ (stage.view (slots ρ r l c b) Inst.closeCheck) priceLimit ∧
  Fits Γ (stage.view (slots ρ r l c b) (absent k)) priceLimit

theorem Packet.missing {f : Fin 17 → Fin n} (p : Packet Γ s r l c b)
    (run : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → Base Δ → ∀ L Z l₀ D M h o a b₀ z w,
      Bounded Δ L (g (f 12)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
      Parts Δ h (g (f 10)) (g (f 6)) → Pf Δ (.mem (g s) L) 0 →
      Pf Δ (number o) 0 → Pf Δ (Source.Forcing.Arithmetic.Test.numeralF o k) 0 →
      Room Δ L (if k = 0 then o else g t) o (g x) (g y) a b₀ z w →
      Valid Δ k (querySlots (g ∘ f) L Z l₀ D M h (if k = 0 then o else g t)
        o (g x) (g y) a b₀ z w) (g r) (g l) (g c) (g b)) :
    Missing Γ f k t x y s := by
  intro m Δ g e A L Z l₀ D M h o a b₀ z w bounds head H no lit room
  let i := if k = 0 then o else g t
  have lim := Logic.limit (g ∘ f) L Z l₀ D M h
  have v := (((((((lim.push i 12).push o 22).push (g x) 13).push (g y) 21).push a 23).push b₀ 24).push z 25).push w 26
  obtain ⟨size,cls,miss⟩ := run e A L Z l₀ D M h o a b₀ z w bounds head H no lit room
  exact send v (p.radius.access e A p.index bounds.nl H)
    (p.length.access e A p.index bounds.nl H) (p.value.access e A p.index bounds.nl H)
    (p.modulus.access e A p.index bounds.nl H) size cls miss

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
