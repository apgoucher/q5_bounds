import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCounter
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissing

/-! # One prechosen comparison table for the unary rejection test

The four parameters are bounded by s independently of the later search
limit. At each admissible limit the same witnesses therefore pass all
four bounded existential guards, including after renaming.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open MatrixEval (P)
open MP.Witness.Reach (Base)
open Trail (Stage Fits Small)
open AddSeed (Pf)
open Logic.Special.Counter (Entry)
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {c d v x y a r s R l C M : Fin n} {ρ : Fin 17 → Fin n}

def check := (((One.stage.push 14).push 2).push 3).push 4

def table (ρ : Fin 17 → Fin n) (R l C M : Fin n) : Fin 21 → Fin n :=
  Fin.cases M (Fin.cases C (Fin.cases l (Fin.cases R ρ)))

def covers := Logic.Special.Counter.covers

def fails := P.either (Logic.Special.Counter.absent 1)
  (.both (.eq (.var 7) (.lit 31)) (.neg (MatrixEval.Table.row 4 (.var 10) (.var 12) (.lit 0))))

def bound : Nat := 2^237 + 2^236

def Valid (Γ : List (HF.Formula n)) (ρ : Fin 17 → Fin n) (R l C M : Fin n) : Prop :=
  let u := table ρ R l C M
  Fits Γ (check.view u covers) bound ∧
  Fits Γ (check.view u (.lt (.var 12) (.var 14))) bound ∧
  Fits Γ (check.view u (.lt (.var 10) (.var 14))) bound ∧
  Fits Γ (check.view u MatrixEval.RejectPath.Unary.extraCheck) bound ∧
  Fits Γ (check.view u MatrixEval.RejectPath.Unary.closeCheck) bound ∧
  Fits Γ (check.view u fails) bound

structure Packet (Γ : List (HF.Formula n)) (s R l C M : Fin n) : Prop where
  index : Pf Γ (number s) 0
  radius : Entry Γ s R
  length : Entry Γ s l
  value : Entry Γ s C
  modulus : Entry Γ s M

theorem Packet.access {L : Fin m} (p : Packet Γ s R l C M)
    (e : Force.extend g Γ Δ) (A : Base Δ)
    (nl : Pf Δ (number L) 0) (H : Pf Δ (.mem (g s) L) 0) :
    Small Δ L (g R) (2^230) ∧ Small Δ L (g l) (2^230) ∧
    Small Δ L (g C) (2^230) ∧ Small Δ L (g M) (2^230) :=
  ⟨p.radius.access e A p.index nl H, p.length.access e A p.index nl H,
    p.value.access e A p.index nl H, p.modulus.access e A p.index nl H⟩

theorem send {L : Fin n} (lim : One.stage.Limit ρ L)
    (bR : Small Γ L R (2^230)) (bl : Small Γ L l (2^230))
    (bC : Small Γ L C (2^230)) (bM : Small Γ L M (2^230))
    (u : Valid Γ ρ R l C M) :
    Fits Γ (One.stage.view ρ MatrixEval.RejectPath.Unary.missing) (2^238) := by
  let p := P.both covers (.both (.lt (.var 12) (.var 14))
    (.both (.lt (.var 10) (.var 14)) (.both MatrixEval.RejectPath.Unary.extraCheck
      (.both MatrixEval.RejectPath.Unary.closeCheck fails))))
  obtain ⟨size,terms,arity,extra,closed,miss⟩ := u
  have e := lim.push R 14
  have a := e.push l 2
  have w := Stage.pick (j:=4) (p:=p) (a.push C 3) bM
    (Stage.both size (Stage.both terms (Stage.both arity
      (Stage.both extra (Stage.both closed miss)))))
  have j := Stage.pick (j:=3) (p:=.ex 4 p) a bC w
  have i := Stage.pick (j:=2) (p:=.ex 3 (.ex 4 p)) e bl j
  exact (Stage.pick (j:=14) (p:=.ex 2 (.ex 3 (.ex 4 p))) lim bR i).pad (by decide)

theorem Packet.missing {f : Fin 17 → Fin n} (p : Packet Γ s R l C M)
    (run : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → Base Δ → ∀ L Z l₀ D M₀,
      Bounded Δ L (g (f 12)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
      Pf Δ (.mem (g s) L) 0 →
      Valid Δ (One.slots L Z (g (f 12)) l₀ D M₀ (g (f 11)) (g (f 6))
        (g (f 5)) (g (f 4)) (g c) (g d) (g v) (g x) (g y) (g a) (g r))
        (g R) (g l) (g C) (g M)) :
    Missing Γ f c d v x y a r s := by
  intro m Δ g e A L Z l₀ D M₀ b H
  obtain ⟨bR,bl,bC,bM⟩ := p.access e A b.nl H
  have h := ((((Trail.onPath L Z (g (f 12)) l₀ D M₀).push (g (f 11)) 5).push
    (g (f 6)) 6).push (g (f 5)) 7).push (g (f 4)) 8
  have lim := ((((((h.push (g c) 9).push (g d) 10).push (g v) 12).push
    (g x) 13).push (g y) 21).push (g a) 22).push (g r) 23
  exact send lim bR bl bC bM (run e A L Z l₀ D M₀ b H)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
