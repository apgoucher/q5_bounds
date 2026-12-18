import Q5Bounds.Q5.Lower.Frontend.CodeInitialListingFinish
import Q5Bounds.Q5.Lower.Frontend.CodeInitialListingProgress
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryTruncation

/-! # The checked-index data needed to extend a history

The hypothesis about moves describes their occurrence at some listed
index. Minimality will follow by an ordinary ground induction. -/
set_option pp.maxSteps 2000
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth)
open HeadForcing
open HeadForcing.Dependent (History Link openEx openBoth)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (eqAt memAt carryEq)
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Foundation (carryMem)
open Order.Compose (Hit Goal done small)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {q p r s t x y z a b i j u v Y B F S σ T η : Fin n}

open GroundRules (Ready)
open private Short.rawLinkSlots from Q5Bounds.Q5.Lower.Frontend.CodeHeadShortEarlier
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown

namespace Coverage
variable {l h c I J L R X : Fin n}

def Hits (Γ : List (HF.Formula n)) (w : Site n) (q η Y B F σ : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ a i T v, Pf Δ (.mem a (f η)) 0 → Pf Δ (checkAt i a) 0 →
      Pf Δ (History (w.map f) (f q) i (f Y) T) (2^248+2^247+10214) →
      Pf Δ (Force.valid (w.map f) v) 512 → Pf Δ (edge (w.map f) v (f q)) 0 →
      (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
        ∀ p b j x, Pf Ξ (Force.valid (w.map (g ∘ f)) p) 512 →
          Pf Ξ (edge (w.map (g ∘ f)) p (g v)) (2^249) →
          Pf Ξ (.mem b (g (f σ))) (2^249) → Pf Ξ (checkAt j b) (2^249) →
          Pf Ξ (memAt (w.map (g ∘ f)) p x (g (f Y))) (2^249) →
          Pf Ξ (Link (w.map (g ∘ f)) p (g (f B)) (g T) x) (2^249) →
          Pf Ξ (Link (w.map (g ∘ f)) p (g (f F)) j x) (2^249) →
          Pf Ξ .bot (2^249+2^246+2^245)) →
      Pf Δ .bot (2^249+2^247)

namespace Completion
def seq : HF.Formula 3 := seqFormula 0 1 2
def move : HF.Formula 9 :=
  andF (entry 3 2 0) (rename (slots 1 0 5 6 7 8) pick)
def rows : HF.Formula 9 :=
  andF (rename (three 3 1 2) agrees) move
def facts : HF.Formula 9 :=
  andF (rename (three 1 2 5) seq) rows
def step : HF.Formula 7 := ex (ex facts)
def more : HF.Formula 6 := .all (.imp (.mem 0 2) step)

theorem shape : legal = andF (rename (three 0 1 2) seq) more := rfl

def stepAt (w : Site n) (p j T i Y B F S : Fin n) :=
  tr p w.carrier w.order (Fin.cases j (slots T i Y B F S)) step

theorem indices (f : Fin n → Fin m) :
    f ∘ Fin.cases j (slots T i Y B F S) =
      Fin.cases (f j) (slots (f T) (f i) (f Y) (f B) (f F) (f S)) := by
  rw [← slotsMap]
  exact funext (Fin.cases rfl fun _ => rfl)

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

local notation "A₀" => (2^249+2^245)

theorem record (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (i : Fin n) (hist : Pf Γ (History w p j Y s) (2^241))
    (common : Pf Γ (tr p w.carrier w.order (three T s j) agrees) A₀)
    (hit : Pf Γ (Link w p T j x) (2^249))
    (sel : Pf Γ (pickAt w p s x Y B F S) 0) :
    Pf Γ (stepAt w p j T i Y B F S) (A₀+7800) := by
  refine forceEx (φ:=ex facts) (d:=A₀+6300) (i:=s) C.O vp .arrow (by decide +kernel) ?_
  refine forceEx (φ:=facts) (d:=A₀+4800) (i:=x) C.O vp .arrow (by decide +kernel) ?_
  refine forceBoth (P:=rename (three (1:Fin 9) 2 5) seq) (S:=rows)
    (d:=A₀) (e:=A₀+3200) C.A C.O vp (.inl .arrow) .arrow (by decide +kernel) ?_ ?_
  · rw [reindex,SetArithmetic.three_map]
    exact pad hist (by decide)
  refine forceBoth (P:=rename (three (3:Fin 9) 1 2) agrees) (S:=move)
    (d:=A₀) (e:=A₀+1600) C.A C.O vp (.inl (.every .arrow)) .arrow (by decide +kernel) ?_ ?_
  · rw [reindex,SetArithmetic.three_map]
    exact common
  refine forceBoth (P:=entry (3:Fin 9) 2 0) (S:=rename (slots 1 0 5 6 7 8) pick)
    (d:=A₀) (e:=A₀) C.A C.O vp (.inl .arrow) .arrow (by decide +kernel) ?_ ?_
  · rw [Short.rawLinkSlots]
    exact pad hit (by decide)
  rw [reindex,slotsMap]
  exact pad sel (by decide)

theorem transfer (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (same : Pf Γ (eqAt w p z j) 512)
    (ans : Pf Γ (stepAt w p j T i Y B F S) (A₀+7800)) :
    Pf Γ (stepAt w p z T i Y B F S) (A₀+8000) := by
  have self (a : Fin n) : Pf Γ (eqAt w p a a) (2^245) :=
    pad (ap (C.A.here.refl p a) vp) (by decide)
  let ρ := slots T i Y B F S
  have law : EqualAt Γ w p (Fin.cases j ρ) (Fin.cases z ρ) (2^245) :=
    ⟨Fin.cases (pad (C.A.symmetry vp same) (by decide)) (fun a => self (ρ a)),
     Fin.cases (pad same (by decide)) (fun a => self (ρ a))⟩
  have small : depth step ≤ 140 := by decide +kernel
  exact pad (ap (law.transfer C.A vp (by decide) small) ans) (by omega)

end Completion
end Coverage
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
