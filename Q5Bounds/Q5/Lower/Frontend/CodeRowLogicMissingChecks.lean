import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingLength
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflCounter
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflQuantHole

/-! # Reading a countertable at the scanner's actual bound -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename)
open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open SetArithmetic (rename)
open Strong (Pf pad)
open DecoderArithmetic.Values (num)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open GraphKit (depth_and depth_ex)
open Strong (get fit room extra)
open private Line.rename_pair Line.rename_plus Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Alignment (Compressed code)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {n d : Nat} {Γ : List (HF.Formula n)} {q : HF.Formula n}
  {U T D r l c b s : Fin n} {insert : Bool}

variable {x y z : Fin n}

variable {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}

open Recognize (site)
open Alignment (row rowMap)
open DecoderArithmetic.Values (carry succMap)
open Trail (Fits Small)
open MatrixEval.RejectPath
variable {k : Nat} {f : Fin 17 → Fin n} {i a v M : Fin n}

structure Record (Γ : List (HF.Formula n)) (k : Nat) (f : Fin 17 → Fin n)
    (x z a b r l c M v : Fin n) : Prop where
  scope : Force.extend f seeded Γ
  paid : Paid Γ additional
  kind : k ≤ 1
  term : Pf Γ (number x) 512
  stationary : Alignment.Stationary Γ (k == 1) (f (site 2)) (f (site 4)) (f (site 3)) x
  length : Length Γ r l
  span : ∃ i j, Span Γ r z i j a b
  size : AddSeed.Pf Γ (number l) 0
  factor : AddSeed.Pf Γ (number M) 0
  prod : AddSeed.Pf Γ (number v) 0
  value : AddSeed.Pf Γ (number c) 0
  succ : AddSeed.Pf Γ (successor v c) 0
  table : Compressed Γ (k == 1) (f (site 2)) (f (site 4)) (f (site 3)) x l M v
  denied : Pf Γ ((row (k == 1) (k == 1) (f (site 2)) (f (site 4))
    (f (site 3)) x z a b).imp .bot) 0

theorem Record.map (u : Record Γ k f x z a b r l c M v) (j : Force.extend g Γ Δ) :
    Record Δ k (g ∘ f) (g x) (g z) (g a) (g b) (g r) (g l) (g c) (g M) (g v) := by
  have t := Strong.carry j u.denied
  rw [rename, rowMap, rename] at t
  obtain ⟨i,h,p⟩ := u.span
  exact ⟨Force.comp u.scope j,u.paid.map j,u.kind,MP.numMap j u.term,
    u.stationary.map j,u.length.map j,
    ⟨g i,g h,p.map j⟩,num j u.size,num j u.factor,num j u.prod,num j u.value,
    succMap j u.succ,u.table.map j,t⟩

/-- Only two tests inside the four bounded quantifiers remain. The range
guard and all seven bounds on registers are supplied by the caller. -/
def Checks : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n}
    {k : Nat} {x z a b r l c M v : Fin n},
    Record Γ k f x z a b r l c M v →
    ∀ L Z l₀ D M₀ h o p q u w,
    Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4) →
    Parts Γ h (f 10) (f 6) →
    AddSeed.Pf Γ (number o) 0 → AddSeed.Pf Γ (numeralF o k) 0 →
    Room Γ L (if k = 0 then o else x) o a b p q u w →
    Small Γ L r (2^230) → Small Γ L l (2^230) → Small Γ L c (2^230) → Small Γ L M (2^230) →
    let σ := slots (querySlots f L Z l₀ D M₀ h (if k = 0 then o else x)
      o a b p q u w) r l c M
    Fits Γ (stage.view σ Inst.closeCheck) priceLimit ∧ Fits Γ (stage.view σ (absent k)) priceLimit

theorem Record.missing (u : Record Γ k f x z a b r l c M v)
    (t : Checks) (p : Packet Γ s r l c M) : Missing Γ f k x a b s := by
  refine p.missing ?_
  intro m Δ g j A L Z l₀ D M₀ h o a₀ b₀ z₀ w bounds head H no lit room
  obtain ⟨i,h',pref⟩ := u.span
  refine ⟨(pref.map j).check A,?_⟩
  exact t (u.map j) L Z l₀ D M₀ h o a₀ b₀ z₀ w bounds head no lit room
    (p.radius.access j A p.index bounds.nl H) (p.length.access j A p.index bounds.nl H)
    (p.value.access j A p.index bounds.nl H) (p.modulus.access j A p.index bounds.nl H)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
