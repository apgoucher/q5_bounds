import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectInput
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignVariable
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachStrip

/-! # Distinctness and cancellation for assignment tails

An input at the head has index zero. For tails the final summand is
a literal one, whose two representatives need not be the same slot.
The arithmetic cancellation takes place after identifying those slots.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (three)
open Strong (Pf K pad ap get extra carry)
open Row.MP.Witness.Reach (Base)
open Source.Forcing.Arithmetic.Test (numeralF)
open DecoderArithmetic
open private Row.Unary.Alignment.oneSame from Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignVariable
open private Line.rename_plus from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.plusDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
variable {n d : Nat} {Γ : List (HF.Formula n)} {x y z u v r s : Fin n}

theorem tailNe (A : Base Γ) (one : Pf Γ (numeralF u 1) 0) (sum : Pf Γ (plus x u r) 0)
    (zero : Pf Γ (numeralF z 0) 0) (eq : Pf Γ (.eq r z) d) : Pf Γ .bot (d+2^227) := by
  have size := Row.Recognize.numeralSize (i:=1) (by decide) u
  rw [numeralF] at one size
  refine pad (Row.Unary.Alignment.takeBoth (Q:=.bot) (d:=d+2^226)
    one (size.trans (by decide)) (of_decide_eq_true rfl) ?_) (by omega)
  intro Δ e _ succ
  have D := A.map e
  have pos := AddAdvance.selfMember D.facts.data.basis.env (a:=0) (b:=u.succ)
    succ.arithmetic
  have add := carry e sum
  rw [Line.rename_plus] at add
  have lt := Row.MP.Strict.positive D.facts pos add.arithmetic
  have inc := Order.AtRank.mem (k:=K) (by decide) D.eq
    (Order.AtRank.refl (by decide) D.eq x.succ) (carry e eq)
  have small := ap inc (lt.enlarge (show AddSeed.K ≤ K by decide) le_rfl)
  have vac := carry e zero
  rw [numeralF] at vac
  have no : Pf Δ ((HF.Formula.mem x.succ z.succ).imp .bot) 2 :=
    (vac.allE x.succ).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap no small) (by omega)

private theorem swap (A : Base Γ) (sum : Pf Γ (plus x u r) 0) :
    Pf Γ (plus u x r) (2^220) := by
  let F := A.facts
  have p : AddSeed.Pf Γ (plus x u r) 48 := sum.arithmetic
  have g := Difference.guards p
  exact (Commutative.add F.data F.compare F.left F.addInd F.ind g.1 g.2 p).enlarge
    (by decide) le_rfl

theorem tailSame (A : Base Γ) (one : Pf Γ (numeralF u 1) 0)
    (plus1 : Pf Γ (plus x u r) 0) (one' : Pf Γ (numeralF v 1) 0)
    (plus2 : Pf Γ (plus y v s) 0) (eq : Pf Γ (.eq r s) d) :
    Pf Γ (.eq x y) (d+2^227) := by
  have same : Pf Γ (.eq u v) 1800 :=
    (Row.Unary.Alignment.oneSame A.facts.data.basis.env one.arithmetic one'.arithmetic).enlarge
      (by decide) le_rfl
  have change : Order.AtRank.Agree K Γ (three u x r) (three v x s) (d+1900) := by
    have refl := pad (Order.AtRank.refl (k:=K) (by decide) A.eq x) (by omega : 2 ≤ d+1900)
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))
    · exact ⟨pad same (by omega),pad (Order.AtRank.symm (by decide) A.eq same) (by omega)⟩
    · exact ⟨refl,refl⟩
    · exact ⟨pad eq (by omega),pad (Order.AtRank.symm (by decide) A.eq eq) (by omega)⟩
  have m := Order.AtRank.congr A.eq (plus (0 : Fin 3) 1 2)
    (by rw [Unpair.plusDepth];decide) _ _ change (by omega)
  rw [Line.rename_plus,Line.rename_plus,Unpair.plusDepth] at m
  let P := plus v x s
  let Q := plus v y s
  have B := A.map (Force.comp (Force.addContext Γ P) (Force.addContext _ Q))
  have c := Row.MP.Tag.Sum.cancel (x:=v) (i:=x) (j:=y) (u:=s)
    ⟨B.facts,Row.MP.Witness.Reach.Grow.laws B⟩
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have t := (c.enlarge (show AddSeed.K ≤ K by decide) le_rfl).inlineProof (extra P (swap A plus2))
  exact pad (t.inlineProof (ap m (swap A plus1))) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
