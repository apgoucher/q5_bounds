import Q5Bounds.Q5.Lower.Frontend.ForcingBearingGraph

/-! # Inserting the graph laws into the seven-witness stage construction

A free graph E has slot 7 under the seven fresh witnesses. The
conclusion instead introduces E as the last of eight witnesses.
This is a pure set proof, so transport charges the supplied stage
and clause proofs only once on any branch. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit
open SetArithmetic (rename)
open Force (K Pf get pad)
open Prepared (telescope telescopeDepth shiftSlots openBlock closeBlock)
open private Line.rename_comp Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

open private Prepared.Part Prepared.both Prepared.one
  from Q5Bounds.Q5.Lower.Frontend.CodePreparedPack
open private Order.Given Order.Given.mk Order.Given.pf Order.Given.left Order.Given.right
    Order.Given.split from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
open private Link.graph_bound from Q5Bounds.Q5.Lower.Frontend.CodeLinkData

/-- Slots in matrix order are E, κ, u, λ, a, v, b, L. -/
def rotate : Fin 8 → Fin 8 := Fin.cases 7 Fin.castSucc

def fields (P : HF.Formula 1) : HF.Formula 8 :=
  andF (Premise.stages P) <| andF Premise.chain <| andF Premise.arrows <|
    andF Premise.fixed (Premise.atIndex Premise.aboveOmega 1)

def heights (P : HF.Formula 1) := telescope 1 7 (rename rotate (fields P))

variable {P Q : HF.Formula 1}

private theorem pruneDepth {a b c d e f : HF.Formula 8}
    (h : depth (andF a (andF b (andF c (andF d (andF e f))))) ≤ 680) :
    depth (andF a (andF b (andF c (andF d e)))) ≤ 680 := by
  simp only [depth_and] at h ⊢
  omega

private theorem fieldsDepth (hp : depth P ≤ 580) : depth (fields P) ≤ 680 := by
  have h := Link.graph_bound P .bot hp (by decide)
  exact pruneDepth h

theorem heightsDepth (hp : depth P ≤ 580) : depth (heights P) ≤ 701 := by
  rw [heights,telescopeDepth,depth_rename]
  exact Nat.add_le_add_right (fieldsDepth hp) _

def facts (P Q : HF.Formula 1) : List (HF.Formula 1) :=
  [heights P, functional 0, Premise.downward, Q]

private def body (P Q : HF.Formula 1) :=
  rename rotate (fields P) :: (facts P Q).map (rename (shiftSlots 1 7))

private theorem appendGraph (hp : depth P ≤ 580) (hq : depth Q ≤ 580) :
    Pf (body P Q) (rename rotate (Premise.data P Q)) 264 := by
  have h : Pf (body P Q) (rename rotate (fields P)) 0 := get List.mem_cons_self
  have a := Order.Given.mk h
    ((depth_rename rotate (fields P)).le.trans ((fieldsDepth hp).trans (by decide)))
  unfold fields at a
  have w := Order.Given.right (Order.Given.split a)
  have y := Order.Given.right (Order.Given.split w)
  have z := Order.Given.right (Order.Given.split y)
  have s : Pf (body P Q) (rename rotate (functional 0)) 0 :=
    get (show rename (shiftSlots 1 7) (functional 0) ∈ body P Q from .tail _ (.tail _ (.head _)))
  have atE : rotate ∘ (fun _ : Fin 1 => 0) = shiftSlots 1 7 :=
    funext (Fin.cases rfl fun i => i.elim0)
  have t : Pf (body P Q) (rename rotate (Premise.atIndex Premise.downward 0)) 0 := by
    rw [Premise.atIndex,Line.rename_comp,atE]
    exact get (show rename (shiftSlots 1 7) Premise.downward ∈ body P Q from
      .tail _ (.tail _ (.tail _ (.head _))))
  have u : Pf (body P Q) (rename rotate (Premise.atIndex Q 0)) 0 := by
    rw [Premise.atIndex,Line.rename_comp,atE]
    exact get (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have lift {p : HF.Formula 8} {d : Nat} (v : Pf (body P Q) p d) (e : d ≤ 96) :=
    Prepared.one (pad v e)
  have v : Prepared.Part (body P Q) (rename rotate (Premise.data P Q)) 96 168 := by
    simp only [Premise.data,Line.rename_and]
    exact Prepared.both (lift (Order.Given.pf (Order.Given.left (Order.Given.split a))) (by decide))
      (Prepared.both (lift (Order.Given.pf (Order.Given.left (Order.Given.split w))) (by decide))
      (Prepared.both (lift (Order.Given.pf (Order.Given.left (Order.Given.split y))) (by decide))
      (Prepared.both (lift (Order.Given.pf (Order.Given.left (Order.Given.split z))) (by decide))
      (Prepared.both (lift (Order.Given.pf (Order.Given.right (Order.Given.split z))) (by decide))
      (Prepared.both (lift s (by decide)) (Prepared.both (lift t (by decide))
        (lift u (by decide))))))))
  have m := Link.graph_bound P Q hp hq
  apply v
  rw [price,depth_rename]
  unfold K
  omega

private theorem small (hp : depth P ≤ 580) (hq : depth Q ≤ 580) :
    price (Premise.sentence P Q) + 64 ≤ K := by
  have m := Link.graph_bound P Q hp hq
  change price (telescope 0 8 (Premise.data P Q)) + 64 ≤ K
  rw [price,telescopeDepth]
  unfold K
  omega

theorem assemble (hp : depth P ≤ 580) (hq : depth Q ≤ 580) :
    Pf (facts P Q) (closedAtInput (Premise.sentence P Q)) 699 := by
  have i := small hp hq
  have v := closeBlock (r:=0) (m:=8) (u:=Premise.data P Q)
    (f:=rotate) (appendGraph hp hq) ((Nat.le_add_right _ 64).trans i)
  have w : Pf (body P Q) (rename (shiftSlots 1 7)
      (closedAtInput (Premise.sentence P Q))) 360 := by
    rw [closedAtInput,Line.rename_comp,show shiftSlots 1 7 ∘ (Fin.elim0 : Fin 0 → Fin 1) =
      rotate ∘ shiftSlots 0 8 from funext fun j => j.elim0]
    exact v
  have j : Pf (facts P Q) (heights P) 0 := get (.head _)
  apply openBlock (n:=1) (m:=7) (u:=rename rotate (fields P))
    (v:=closedAtInput (Premise.sentence P Q)) j w
  · have p := heightsDepth hp
    change price (heights P) + 64 ≤ K
    rw [price]
    unfold K
    omega
  · rw [price,closedAtInput,depth_rename]
    exact i

theorem collectLaws {Δ : List (HF.Formula 1)} {cs : List Clause}
    (c : ∀ e ∈ cs, e.law ∈ Δ) (h : depth (Clause.laws cs) ≤ 580) :
    Pf Δ (Clause.laws cs) (2 + cs.length*24) := by
  induction cs with
  | nil =>
    have q : Deriv (.bot :: Δ) .bot 0 0 := .hyp (.head _)
    exact q.impI.enlarge (by decide) le_rfl
  | cons e cs ih =>
    rw [Clause.laws] at h ⊢
    have k : price (andF e.law (Clause.laws cs)) ≤ K := by
      unfold price K
      omega
    rw [depth_and] at h
    have a : Pf Δ e.law 0 := get (c e (.head _))
    have b := ih (fun x hx => c x (.tail _ hx)) (by omega)
    apply pad (a.andI b k)
    rw [List.length_cons]
    omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble
end
