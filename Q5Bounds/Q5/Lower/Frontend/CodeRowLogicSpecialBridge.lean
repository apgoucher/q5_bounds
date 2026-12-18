import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialMap
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialLive
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicFees
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflBase
import Q5Bounds.Q5.Lower.Frontend.CodeRowTester

/-! # Specialise the substitution comparison at the actual term value

The comparison is required only for the annotation of this very row,
once its syntax, the value of its annotation and a live stack extending
the old assignment with that value are in the context together.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf pad get ap extra fit room carry)
open HistoryAgreement.Graph (Ground)
open DecoderArithmetic (Build done)
open Source.Forcing.Arithmetic.Test (numeralF)
open Children (up bindSlots)
open MP (sat satDepth satMap)
open Recognize (site)
open MatrixEval.RejectPath
open private Line.rename_ex Line.rename_and Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d j : Nat} {Γ : List (HF.Formula n)}
  {U D T σ τ x y a l v : Fin n} {f : Fin 17 → Fin n}

def Shape (Γ : List (HF.Formula n)) (a x y : Fin n) (j : Nat) : Prop :=
  ∃ z w, Read Γ x y z w (Pattern.logical j) a

theorem Shape.map {Δ : List (HF.Formula m)} {g : Fin n → Fin m}
    (h : Shape Γ a x y j) (e : Force.extend g Γ Δ) : Shape Δ (g a) (g x) (g y) j := by
  obtain ⟨z,w,r⟩ := h
  exact ⟨g z,g w,r.map e⟩

/-- The two specialisation queries use the same substitution test.
Tag 20 compares the body x to its instance y. Tag 23 compares the
instance x to its body y. The annotation in slot 4 is the substituend. -/
def Transfer (ps : List (HF.Formula 5)) (j : Nat) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n},
    Force.extend f seeded Γ → Paid Γ ps → Tester Inst.bad Γ f → Pf Γ (numeralF (f 5) j) 0 →
    ∀ x y v τ, Shape Γ (f 10) x y j →
    Pf Γ (tripleF (f (site 4)) (f 4) (f 9) v) 0 →
    Pf Γ (.mem v (f (site 2))) 0 → Pf Γ (ordered v (f 9) τ) 24 →
    Pf Γ (.mem τ (f (site 2))) 24 →
    Pf Γ (transfer j (f (site 2)) (f (site 3)) (f 9) x y τ) (2^233)

variable {ps : List (HF.Formula 5)}

theorem annotation (e : Force.extend f seeded Γ) : Pf Γ (number (f 4)) 512 :=
  MP.numMap e (pad (extra _ (Recognize.numbers (rowOf lookupLaws)).payload) (by decide))

private theorem atValue (h : Transfer ps j)
    (e : Force.extend f seeded Γ) (paid : Paid Γ ps) (test : Tester Inst.bad Γ f)
    (tag : Pf Γ (numeralF (f 5) j) 0) (shape : Shape Γ (f 10) x y j)
    (val : Pf Γ (tripleF (f (site 4)) (f 4) (f 9) v) 0) :
    Pf Γ (across j (f (site 2)) (f (site 3)) (f 9) x y) (2^233+10000) := by
  have live : Pf Γ (.mem (f 9) (f (site 2))) 8192 := carry e liveAssignment
  have l := Term.outputLive (Refl.terms e) live (annotation e) val
  refine pad (Term.atExtension (d:=2^233+72) (decoderGround.map e) live l
    ((acrossSize ..).trans (by decide)) ?_) (by decide)
  intro m Δ g ext τ b pair t
  rw [acrossMap]
  have v' := carry ext val
  rw [Term.tripleMap] at v'
  have t1 := MP.Tag.mapLit ext tag
  have t2 := shape.map ext
  exact extend b pair (h (f:=g ∘ f) (Force.comp e ext) (paid.map ext) (test.map ext)
    t1 _ _ _ τ t2 v' b pair t)

theorem fromTerm (h : Transfer ps j)
    (e : Force.extend f seeded Γ) (paid : Paid Γ ps) (test : Tester Inst.bad Γ f)
    (tag : Pf Γ (numeralF (f 5) j) 0) (shape : Shape Γ (f 10) x y j)
    (val : Pf Γ (Term.total (f (site 4)) (f 4) (f 9)) (2^232)) :
    Pf Γ (across j (f (site 2)) (f (site 3)) (f 9) x y) (2^234) := by
  let P := tripleF (f (site 4)).succ (f 4).succ (f 9).succ 0
  let q := across j (f (site 2)) (f (site 3)) (f 9) x y
  have i := Strong.bind Γ P
  have k : Pf (P :: Γ.map (rename Fin.succ)) (rename Fin.succ q) (2^233+10000) := by
    unfold q
    rw [acrossMap]
    have t1 := MP.Tag.mapLit i tag
    have t2 := shape.map i
    exact atValue (f:=Fin.succ ∘ f) (v:=0) h (Force.comp e i)
      (paid.map i) (test.map i) t1 t2 (get List.mem_cons_self)
  exact pad (val.exE (p:=P) (q:=q) k (of_decide_eq_true rfl)
    (room ((acrossSize ..).trans (by decide)))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
end
