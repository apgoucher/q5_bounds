import Q5Bounds.Q5.Lower.Frontend.CodeRowTermInductBase
import Q5Bounds.Q5.Lower.Frontend.CodeGuardRewriteLookup

/-! # The two separated triple tables use the same layout -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Term
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad ap fit room get)
open DecoderLookup (orderedDepth)
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m : Nat} {Γ : List (HF.Formula n)} {i s x U L v w : Fin n}
    {σ : Fin 4 → Fin n} {q : HF.Formula 7}

def tripleSlots (σ : Fin 4 → Fin n) (i s x : Fin n) : Fin 7 → Fin n :=
  Fin.cases x (Fin.cases s (Fin.cases i σ))

def dropCodes := tripleSlots (n:=9)
  (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ) 3 2 1

def tripleSelector (q : HF.Formula 7) := DecoderLookup.tripleTest (rename dropCodes q)

def payload (q : HF.Formula 7) (σ : Fin 4 → Fin n) (i s x : Fin n) :=
  rename (tripleSlots σ i s x) q

def triplePoint (q : HF.Formula 7) (σ : Fin 4 → Fin n) (i s x v w : Fin n) :=
  andF (ordered i v w) (andF (ordered s x v) (payload q σ i s x))

def tripleHits (q : HF.Formula 7) (σ : Fin 4 → Fin n) (w : Fin n) :=
  ex (ex (ex (ex (triplePoint q (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ σ)
    3 2 1 0 w.succ.succ.succ.succ))))

theorem payloadMap (f : Fin n → Fin m) :
    rename f (payload q σ i s x) = payload q (f ∘ σ) (f i) (f s) (f x) := by
  rw [payload,Line.rename_comp,payload]
  exact congrArg (fun t => rename t q)
    (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))))

theorem triplePointMap (f : Fin n → Fin m) :
    rename f (triplePoint q σ i s x v w) =
      triplePoint q (f ∘ σ) (f i) (f s) (f x) (f v) (f w) := by
  rw [triplePoint,Line.rename_and,Line.rename_and,payloadMap]
  rfl

theorem tripleShape (q : HF.Formula 7) (σ : Fin 4 → Fin n) (w : Fin n) :
    Strong.test (tripleSelector q) σ w = tripleHits q σ w := by
  unfold Strong.test tripleSelector DecoderLookup.tripleTest tripleHits triplePoint payload
  rw [Line.rename_ex,Line.rename_ex,Line.rename_ex,Line.rename_ex,
    Line.rename_and,Line.rename_and,Line.rename_comp]
  congr 7
  exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))

theorem triplePointSize (sm : depth q ≤ 500) (σ : Fin 4 → Fin n) (i s x v w : Fin n) :
    depth (triplePoint q σ i s x v w) ≤ 550 := by
  simp only [triplePoint,payload,depth_and,orderedDepth,depth_rename]
  omega

theorem tripleSelectorSize (sm : depth q ≤ 500) : depth (tripleSelector q) ≤ 1000 := by
  simp only [tripleSelector,DecoderLookup.tripleTest,depth_ex,depth_and,orderedDepth,depth_rename]
  omega

def lookupPayload : HF.Formula 7 := GuardRewrite.Lookup.raw 1 2 0
def termPayload : HF.Formula 7 := DecoderLookup.readF 4 3 1 2 0

theorem lookupPayloadSize : depth lookupPayload ≤ 500 :=
  (GuardRewrite.Lookup.rawDepth ..).le.trans (by decide)
theorem termPayloadSize : depth termPayload ≤ 500 :=
  (DecoderLookup.readDepth ..).le.trans (by decide)

theorem lookupSelector : DecoderLookup.lookupTest = tripleSelector lookupPayload := by
  rw [tripleSelector,lookupPayload,GuardRewrite.Lookup.raw,Line.rename_comp,SetArithmetic.three_map]
  rfl

theorem lookupActual (σ : Fin 4 → Fin n) (i s x : Fin n) :
    payload lookupPayload σ i s x = GuardRewrite.Lookup.raw s i x := by
  rw [payload,lookupPayload,GuardRewrite.Lookup.raw,Line.rename_comp,SetArithmetic.three_map]
  rfl

open private Line.rename_or from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem readFMap (f : Fin n → Fin m) :
    rename f (DecoderLookup.readF L U s i x) =
      DecoderLookup.readF (f L) (f U) (f s) (f i) (f x) := by
  simp only [DecoderLookup.readF,DecoderLookup.histF,DecoderLookup.matchesF,
    DecoderLookup.iffF,DecoderLookup.stepF,Line.rename_ex,Line.rename_and,
    Line.rename_or,rename,Line.rename_comp,SetArithmetic.two_map]
  rfl

theorem termSelector : DecoderLookup.termTest = tripleSelector termPayload := by
  rw [tripleSelector,termPayload,readFMap]
  rfl

theorem termActual (σ : Fin 4 → Fin n) (i s x : Fin n) :
    payload termPayload σ i s x = DecoderLookup.readF (σ 1) (σ 0) s i x := by
  rw [payload,termPayload,readFMap]
  rfl

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end
