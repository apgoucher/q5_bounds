import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacDelete
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagNumerals

/-! # Every applicable syntax step respects the two exclusions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf pad fit get extra carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open HistoryAgreement.Graph (Ground)
open MP (sat satDepth)
open Recognize (site)
open Propositional (law)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U D x y t z a b c σ : Fin n}
    {ps : List (HF.Formula 5)} {f : Fin 17 → Fin n} {g : Fin n → Fin m}

open Special.Alignment (row rowMap rowSize changeRow)
open MP.Tag (cancel mapPair mapLit conflict)
open MP.Tag.Shell (injective)
open Strong (ap)
variable {T e p i j l r a' b' i' j' t' r' w h v : Fin n}

open private MP.Tag.changeOutput from Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagCases
open private Special.Alignment.changePair from Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflDecode

private theorem project (C : MP.Context Γ U)
    (ap : Pf Γ (.eq a p) 0)
    (outer : Pf Γ (pairF t r a) 0) (inner : Pf Γ (pairF i j r) 0)
    (parent : Pf Γ (pairF t' r' p) 0) (data : Pf Γ (pairF x y r') 0) :
    Pf Γ (.eq i x) (2^225) ∧ Pf Γ (.eq j y) (2^225) := by
  have eq := MP.Tag.changeOutput C (pad ap (by decide)) (pad outer (by decide))
  have b := (cancel injective C eq parent).2
  have w := Special.Alignment.changePair C (pad b (by decide)) (pad inner (by decide))
  have v := cancel injective C w data
  exact ⟨pad v.1 (by decide),pad v.2 (by decide)⟩

private theorem clashIntro
    (casesBody : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ (.eq z e) 0 → Pf Δ (.eq a p) 0 → Pf Δ (.eq b p) 0 → Pf Δ .bot d) :
    Pf Γ (clash z a b e p) (d+6) := by
  let r := HF.Formula.eq z e
  let s := HF.Formula.eq a p
  let t := HF.Formula.eq b p
  have w := Force.comp (Force.addContext Γ r) (Force.comp (Force.addContext (r::Γ) s)
    (Force.addContext (s::r::Γ) t))
  have out := casesBody w (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact out.impI.impI.impI.enlarge (of_decide_eq_true rfl) (by omega)

private theorem different (C : MP.Context Γ U) (nk : k ≠ 7) (hk : k ≤ 28)
    (tag : Pf Γ (numeralF t k) 0) (outer : Pf Γ (pairF t r a) 0)
    (label : Pf Γ (numeralF t' 7) 0) (head : Pf Γ (pairF t' r' p) 0)
    (u : Pf Γ (.eq a p) 0) : Pf Γ .bot (2^224+130000) := by
  have eq := MP.Tag.changeOutput C (pad u (by decide)) (pad outer (by decide))
  have same := (cancel injective C eq head).1
  exact pad (conflict C nk hk (by decide) same (pad tag (by decide))
    (pad label (by decide))) (by decide)

theorem Block.noTag (q : Block Γ U T D e c p) (C : MP.Context Γ U)
    (nk : k ≠ 7) (hk : k ≤ 28) (tag : Pf Γ (numeralF t k) 0)
    (outer : Pf Γ (pairF t r a) 0) : Pf Γ (clash z a b e p) (2^225) := by
  obtain ⟨_,_,⟨_,_,_,_,label,head,_⟩,_⟩ := q
  refine pad (clashIntro (z:=z) (a:=a) (b:=b) (e:=e) (p:=p) (d:=2^224+130000) ?_) (by decide)
  intro Δ ext _ u _
  exact different (C.map ext) nk hk (mapLit ext tag) (mapPair ext outer)
    (mapLit ext label) (mapPair ext head) u

theorem Deleted.noTag (q : Deleted Γ e p c U T D) (C : MP.Context Γ U)
    (nk : k ≠ 7) (hk : k ≤ 28) (tag : Pf Γ (numeralF t k) 0)
    (outer : Pf Γ (pairF t r a) 0) : Pf Γ (deleted z a b e p c) (2^225+24) := by
  exact pad ((q.root.noTag (z:=z) (b:=b) C nk hk tag outer).andI (q.other.noTag (z:=z) (b:=b) C nk hk tag outer)
    (of_decide_eq_true rfl)) (by decide)

private theorem impossible (q : Block Γ U T D e c w) (C : MP.Context Γ U)
    (outer : Pf Γ (pairF t r a) 0) (inner : Pf Γ (pairF i j r) 0)
    (outer' : Pf Γ (pairF t' r' b) 0) (inner' : Pf Γ (pairF i' j' r') 0)
    (left : Pf Γ (row false true U T D e z i i') d)
    (right : Pf Γ (row false true U T D e z j j') d)
    (okL : Pf Γ (deleted z i i' e p c) d) (okR : Pf Γ (deleted z j j' e p c) d)
    (ze : Pf Γ (.eq z e) 0) (aw : Pf Γ (.eq a w) 0) (bw : Pf Γ (.eq b w) 0) :
    Pf Γ .bot (max d (2^225)+4000) := by
  obtain ⟨_,_,⟨_,_,_,_,_,head,children⟩,no⟩ := q
  have l := project C aw outer inner head children
  have r := project C bw outer' inner' head children
  rcases no with no|no
  · exact no.reject C ze l.1 r.1 left okL
  · exact no.reject C ze l.2 r.2 right okR

theorem Block.binary (q : Block Γ U T D e c w) (C : MP.Context Γ U)
    (outer : Pf Γ (pairF t r a) 0) (inner : Pf Γ (pairF i j r) 0)
    (outer' : Pf Γ (pairF t' r' b) 0) (inner' : Pf Γ (pairF i' j' r') 0)
    (left : Pf Γ (row false true U T D e z i i') d)
    (right : Pf Γ (row false true U T D e z j j') d)
    (okL : Pf Γ (deleted z i i' e p c) d) (okR : Pf Γ (deleted z j j' e p c) d) :
    Pf Γ (clash z a b e w) (max d (2^225)+4010) := by
  refine pad (clashIntro (z:=z) (a:=a) (b:=b) (e:=e) (p:=w) (d:=max d (2^225)+4000) ?_) (by omega)
  intro Δ ext ze aw bw
  have l := carry ext left
  have r := carry ext right
  rw [rowMap] at l r
  exact impossible (q.map ext) (C.map ext) (mapPair ext outer) (mapPair ext inner)
    (mapPair ext outer') (mapPair ext inner') l r (p:=p) (carry ext okL) (carry ext okR)
    ze aw bw

theorem Deleted.binary (q : Deleted Γ e p c U T D) (C : MP.Context Γ U)
    (outer : Pf Γ (pairF t r a) 0) (inner : Pf Γ (pairF i j r) 0)
    (outer' : Pf Γ (pairF t' r' b) 0) (inner' : Pf Γ (pairF i' j' r') 0)
    (left : Pf Γ (row false true U T D e z i i') d)
    (right : Pf Γ (row false true U T D e z j j') d)
    (okL : Pf Γ (deleted z i i' e p c) d) (okR : Pf Γ (deleted z j j' e p c) d) :
    Pf Γ (deleted z a b e p c) (max d (2^225)+4100) := by
  have l := q.root.binary C outer inner outer' inner' left right okL okR
  have r := q.other.binary C outer inner outer' inner' left right okL okR
  exact pad (l.andI r (of_decide_eq_true rfl)) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
end
