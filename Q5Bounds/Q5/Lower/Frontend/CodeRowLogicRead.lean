import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicData

/-! # Inverting every compiled pattern by structural induction

Open the graph left to right. The right graph must be transported
through the full opening of the left, and the left parse through the
full opening of the right. Only then are the two child addresses
available together. Charge two local costs per pair and one per literal.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MatrixEval (P E)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf get extra carry pad ap)
open Trail (Fits Stage)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open Item1SchemaChallenge (sig)
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e i j : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig}
    {s : Stage B m} {f : Fin m → Fin n} {U k : Fin n}
    {p q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (Slots)
open MatrixEval (Arg)
open MatrixEval.Limited (wks)
open Unread (Reg Output)
open private Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {S : Slots B [] m} {ρ : Nat → Arg B} {X Y Z W a r : Fin n}
    {l t : Pattern} {n' : Nat} {Δ : List (HF.Formula n')} {g : Fin n → Fin n'}

private theorem decodePair (hl : Decode l) (ht : Decode t) :
    Decode (.node l t) := by
  intro n Γ B m S f ρ X Y Z W r a d A slots na eq h sm use
  let u := 2^226
  refine pad (Calc.openPairFull (s:=S) (ρ:=ρ) (z:=r) (f:=f) (a:=expr l) (b:=expr t)
    (d:=d+u+u*cost t+u*cost l) A h sm ?_) (by rw [cost]; unfold u; omega)
  intro n₁ Δ g i x y nx ny pair left right sl sr
  have ax := A.map i
  have here := (slots.map i).push (g r)
  have rx := Order.AtRank.refl (k:=Strong.K) (by decide) ax.eq x
  refine hl (d:=d+u+u*cost t) ax here nx (pad rx (by decide)) left sl ?_
  intro n₂ Θ k j b nb eb hb _
  have ay := ax.map j
  have ry := Order.AtRank.refl (k:=Strong.K) (by decide) ay.eq (k y)
  have rr : Pf Δ (Output S.bind.bind (Fin.cases x (Fin.cases (g r) (g ∘ f)))
      (wks (wks ρ)) (expr t) y) 0 := right
  refine ht (d:=d+u) ay ((here.push x).map j) (MP.numMap j ny) (pad ry (by decide))
    (Output.map rr j) (Output.size (s:=S.bind.bind) (f:=Fin.cases x (Fin.cases (g r) (g ∘ f)))
      (ρ:=wks (wks ρ)) (a:=expr t) (z:=y) sr k) ?_
  intro n₃ Λ z w c nc ec hc _
  have endMap := Force.comp i (Force.comp j w)
  have p := carry (Force.comp j w) pair
  rw [Line.rename_pair] at p
  have converted := Calc.movePair (A.map endMap) p (carry w eb) ec (carry endMap eq)
  let P := pairF (z b) c (z (k (g a)))
  have v := Force.addContext Λ P
  have iw := Force.comp w v
  have ie := Force.comp endMap v
  have moved : Read (P :: Λ) (z (k (g X))) (z (k (g Y))) (z (k (g Z))) (z (k (g W)))
      (.node l t) (z (k (g a))) := Read.pair (c:=z (k (g a))) (extra P (MP.numMap w nb)) (extra P nc)
    (get List.mem_cons_self) (hb.map iw) (hc.map (g:=id) v)
  have mn := MP.numMap endMap na
  have me : Pf Λ (.eq (z (k (g r))) (z (k (g a)))) (2^225) := carry (f:=(z ∘ k) ∘ g) endMap eq
  have bad := use ie (z (k (g a)))
    (extra P mn) (extra P me) moved (fun _ => rfl)
  exact pad (bad.inlineProof converted) (by unfold u; omega)

theorem decode (t : Pattern) (good : valid t = true) : Decode t := by
  induction t with
  | x =>
    intro n Γ B m S f ρ X Y Z W r a d A slots na eq h sm use
    change Pf Γ .bot d
    exact use (Force.sameContext Γ) X slots.nx (slots.x.read A h) .x (by simp [compound])
  | y =>
    intro n Γ B m S f ρ X Y Z W r a d A slots na eq h sm use
    change Pf Γ .bot d
    exact use (Force.sameContext Γ) Y slots.ny (slots.y.read A h) .y (by simp [compound])
  | z =>
    intro n Γ B m S f ρ X Y Z W r a d A slots na eq h sm use
    change Pf Γ .bot d
    exact use (Force.sameContext Γ) Z slots.nz (slots.z.read A h) .z (by simp [compound])
  | w =>
    intro n Γ B m S f ρ X Y Z W r a d A slots na eq h sm use
    change Pf Γ .bot d
    exact use (Force.sameContext Γ) W slots.nw (slots.w.read A h) .w (by simp [compound])
  | lit i =>
    intro n Γ B m S f ρ X Y Z W r a d A slots na eq h sm use
    have hi : i ≤ 31 := of_decide_eq_true good
    have b := Calc.openLiteral (s:=S) (f:=f) (ρ:=ρ) (x:=r) A i hi h
    have w := Calc.moveNumeral A i hi b eq
    let P := numeralF a i
    have u := use (Force.addContext Γ P) a (extra P na) (extra P eq)
      (.lit (get List.mem_cons_self)) (fun _ => rfl)
    exact pad (u.inlineProof w) (by rw [cost];omega)
  | node l t left right =>
    rw [valid,Bool.and_eq_true] at good
    exact decodePair (left good.1) (right good.2)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
