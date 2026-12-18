import Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsCloseCases

/-! # Public prefix and step tests without spare slots -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}

def prefixArgs (i s U B T t : Fin n) : Fin 6 → Fin n :=
  Fin.cases i (Fin.cases s (Fin.cases U (three B T t)))

def validPrefix : HF.Formula 6 := good 0 1 2 3 4 5
def validStep : HF.Formula 7 := next 1 2 0 3 4 5 6

abbrev GoodAt (w : Site n) (p i s U B T t : Fin n) :=
  tr p w.carrier w.order (prefixArgs i s U B T t) validPrefix

abbrev StepAt (w : Site n) (p i s y U B T t : Fin n) :=
  tr p w.carrier w.order (Fin.cases y (prefixArgs i s U B T t)) validStep

theorem prefixMap (f : Fin n → Fin m) (i s U B T t : Fin n) :
    f ∘ prefixArgs i s U B T t = prefixArgs (f i) (f s) (f U) (f B) (f T) (f t) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))))

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate
namespace Cases

private theorem seqMap (σ : Fin 10 → Fin n) :
    tr p w.carrier w.order σ sequence = History w p (σ 0) (σ 5) (σ 1) := by
  rw [show sequence = rename (three 1 0 5) (seqFormula 0 1 2) by rfl,
    reindex,SetArithmetic.three_map]

private theorem preMap (σ : Fin 10 → Fin n) :
    tr p w.carrier w.order σ admissible =
      GoodAt w p (σ 0) (σ 1) (σ 6) (σ 7) (σ 8) (σ 9) := by
  rw [show admissible = rename (prefixArgs 0 1 6 7 8 9) validPrefix by rfl,
    reindex,prefixMap]

private theorem notMap (σ : Fin 10 → Fin n) :
    tr p w.carrier w.order σ (admissible.imp .bot) =
      tr p w.carrier w.order (prefixArgs (σ 0) (σ 1) (σ 6) (σ 7) (σ 8) (σ 9))
        (validPrefix.imp .bot) := by
  rw [show admissible.imp .bot =
    rename (prefixArgs 0 1 6 7 8 9) (validPrefix.imp .bot) by rfl,reindex,prefixMap]

private theorem stepMap (σ : Fin 10 → Fin n) :
    tr p w.carrier w.order σ fresh =
      StepAt w p (σ 0) (σ 1) (σ 2) (σ 6) (σ 7) (σ 8) (σ 9) := by
  rw [show fresh =
    rename (Fin.cases 2 (prefixArgs 0 1 6 7 8 9)) validStep by rfl,reindex]
  have h : σ ∘ Fin.cases 2 (prefixArgs 0 1 6 7 8 9) =
      Fin.cases (σ 2) (σ ∘ prefixArgs 0 1 6 7 8 9) := funext (Fin.cases rfl (fun _ => rfl))
  rw [h,prefixMap]

end Cases

theorem offerSuccess (κ : Fin n) (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (hist : Pf Γ (History w p i X s) d) (mem : Pf Γ (memAt w p y X) d)
    (pre : Pf Γ (GoodAt w p i s U B T t) d) (step : Pf Γ (StepAt w p i s y U B T t) d) :
    Pf Γ (offer w p i s κ X U B T t) (max d (2^244)+7900) := by
  let σ : Fin 10 → Fin n := Fin.cases i (arguments s y s κ X U B T t)
  have a : Pf Γ (tr p w.carrier w.order σ Cases.sequence) d := by
    rw [Cases.seqMap (w:=w)]; exact hist
  have b : Pf Γ (tr p w.carrier w.order σ Cases.admissible) d := by
    rw [Cases.preMap (w:=w)]; exact pre
  have c : Pf Γ (tr p w.carrier w.order σ Cases.fresh) d := by
    rw [Cases.stepMap (w:=w)]; exact step
  have v : Pf Γ (memAt w p (σ 2) (σ 5)) d := mem
  have u := Cases.success A O vp a v b c
  exact pad (propose (i:=i) (s:=s) (y:=y) (b:=s) (κ:=κ) (X:=X)
    (U:=U) (B:=B) (T:=T) (t:=t) O vp u) (by omega)

theorem offerFallback (κ : Fin n) (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (hist : Pf Γ (History w p i X s) d) (mem : Pf Γ (memAt w p t X) d)
    (no : Pf Γ (tr p w.carrier w.order (prefixArgs i s U B T t) (validPrefix.imp .bot)) d) :
    Pf Γ (offer w p i s κ X U B T t) (max d (2^244)+7900) := by
  let σ : Fin 10 → Fin n := Fin.cases i (arguments s t s κ X U B T t)
  have a : Pf Γ (tr p w.carrier w.order σ Cases.sequence) d := by
    rw [Cases.seqMap (w:=w)]; exact hist
  have b : Pf Γ (tr p w.carrier w.order σ (Cases.admissible.imp .bot)) d := by
    rw [Cases.notMap (w:=w)]; exact no
  have v : Pf Γ (memAt w p (σ 2) (σ 5)) d := mem
  have u := Cases.fallback A O vp a v rfl b
  exact pad (propose (i:=i) (s:=s) (y:=t) (b:=s) (κ:=κ) (X:=X)
    (U:=U) (B:=B) (T:=T) (t:=t) O vp u) (by omega)

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end

