import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflDiagram
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicDistributionRead
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicFees
import Q5Bounds.Q5.Lower.Frontend.CodeRowTester

/-! # The substitution transfer needed by the equality axiom

The proof-code pattern alone leaves Z and W independent. The required
substitution test is used only after the equality diagram has returned
a single value shared by X and Y. Each row is available as a hypothesis
at that point, as is the original tag.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Equal
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

variable {ps : List (HF.Formula 5)}

def Transfer (ps : List (HF.Formula 5)) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n},
    Force.extend f seeded Γ → Paid Γ ps → Tester MatrixEval.RejectPath.Inst.bad Γ f →
    Pf Γ (numeralF (f 5) 25) 0 →
    ∀ X Y Z W, Read Γ X Y Z W (Pattern.logical 25) (f 10) →
    ∀ v, Pf Γ (tripleF (f (site 4)) X (f 9) v) 0 →
      Pf Γ (tripleF (f (site 4)) Y (f 9) v) 0 →
      Pf Γ ((sat (f (site 2)) (f (site 3)) Z (f 9)).imp
            (sat (f (site 2)) (f (site 3)) W (f 9))) (2^233)

theorem Transfer.use (run : Transfer ps)
    (e : Force.extend f seeded Γ) (paid : Paid Γ ps)
    (test : Tester MatrixEval.RejectPath.Inst.bad Γ f) (tag : Pf Γ (numeralF (f 5) 25) 0)
    (h : Read Γ X Y Z W (Pattern.logical 25) (f 10))
    (eq : Pf Γ (common (f (site 4)) X Y (f 9)) (2^233+32)) :
    Pf Γ ((sat (f (site 2)) (f (site 3)) Z (f 9)).imp
            (sat (f (site 2)) (f (site 3)) W (f 9))) (2^233+128) := by
  let T := f (site 4)
  let L := tripleF T.succ X.succ (f 9).succ 0
  let R := tripleF T.succ Y.succ (f 9).succ 0
  let P := andF L R
  let Δ := P :: Γ.map (rename Fin.succ)
  let q := (sat (f (site 2)) (f (site 3)) Z (f 9)).imp (sat (f (site 2)) (f (site 3)) W (f 9))
  have i := Force.comp (Strong.bind Γ P)
    (Force.comp (Force.addContext Δ L) (Force.addContext (L :: Δ) R))
  have p : Pf Δ P 0 := get List.mem_cons_self
  have c : price P ≤ Strong.K := by
    change price (andF L R) ≤ Strong.K
    have sl : depth L = 30 := rfl
    have sr : depth R = 30 := rfl
    rw [price,depth_and,sl,sr]
    decide
  have named := mapLit i tag
  have ie := Force.comp e i
  have step := run (f:=Fin.succ ∘ f) ie (paid.map i) (test.map i) named
    _ _ _ _ (h.map i) 0 (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have val : Pf Δ (rename Fin.succ q) (2^233+48) := by
    simp only [q,rename,MP.satMap]
    have t := step.inlineProof (extra L (p.right c))
    have u := t.inlineProof (p.left c)
    exact pad u (by decide)
  exact pad (eq.exE (p:=P) (q:=q) val (Strong.room (by rw [GraphKit.depth_ex]; have := commonDepth T X Y (f 9); rw [common,GraphKit.depth_ex] at this; unfold P L R; omega))
    (Strong.room (by simp only [q,depth,satDepth];decide))) (by decide)

def Equality (Γ : List (HF.Formula n)) (a X Y : Fin n) :=
  ∃ t r, Pf Γ (number X) 0 ∧ Pf Γ (number Y) 0 ∧ Pf Γ (numeralF t 3) 0 ∧
    Pf Γ (pairF t r a) 0 ∧ Pf Γ (pairF X Y r) 0

theorem parse (h : Read Γ X Y Z W (Pattern.logical 25) (f 10)) :
    ∃ a b, Imp Γ (f 10) a b ∧ Equality Γ a X Y ∧ Imp Γ b Z W := by
  change Read Γ X Y Z W (.node (.lit 7) (.node (.node (.lit 3) (.node .x .y))
    (.node (.lit 7) (.node .z .w)))) (f 10) at h
  obtain ⟨a,b,root,l,r⟩ := h.impOut
  obtain ⟨z,w,p,hz,hw⟩ := r.impOut
  rw [hz.zEq,hw.wEq] at p
  refine ⟨a,b,root,?_,p⟩
  cases l with
  | pair _ _ out ht hh =>
    cases ht with
    | lit tag =>
      cases hh with
      | pair nx ny inner l r =>
        rw [l.xEq] at nx inner
        rw [r.yEq] at ny inner
        exact ⟨_,_,nx,ny,tag,out,inner⟩

theorem Transfer.truth (run : Transfer ps)
    (e : Force.extend f seeded Γ) (paid : Paid Γ ps)
    (test : Tester MatrixEval.RejectPath.Inst.bad Γ f) (tag : Pf Γ (numeralF (f 5) 25) 0)
    (h : Read Γ X Y Z W (Pattern.logical 25) (f 10)) :
    Pf Γ (sat (f (site 2)) (f (site 3)) (f 10) (f 9)) (2^233+160) := by
  obtain ⟨a,b,root,⟨_,_,_,_,m,out,inner⟩,right⟩ := parse h
  let A := lookupBase.map e
  let G := decoderGround.map e
  have live : Pf Γ (.mem (f 9) (f (site 2))) 8192 := carry e liveAssignment
  have l := Distribution.impLaw (D:=f (site 3)) A G live (MP.numMap e rootNum) root
  have r := Distribution.impLaw (D:=f (site 3)) A G live root.right right
  let Q := sat (f (site 2)) (f (site 3)) a (f 9)
  let i := Force.addContext Γ Q
  have ie := Force.comp e i
  have v := ofEquality (f:=f) ie (extra Q root.left)
    (extra Q m) (extra Q out) (extra Q inner) (get List.mem_cons_self)
  have step := Transfer.use (f:=f) run ie (paid.map i) (test.map i) (extra Q tag) (h.map i) v
  have u := ap (extra Q r) step
  have g := Recognize.close (p:=Q) (by rw [satDepth]; decide) (by rw [satDepth];decide) u
  exact pad (ap l g) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Equal
end
