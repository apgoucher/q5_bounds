import Q5Bounds.Q5.Lower.Frontend.CodeCheckSuccessorSecond
import Q5Bounds.Q5.Lower.Frontend.CodeCheckSuccessorExtension
import Q5Bounds.Q5.Lower.Frontend.CodeCheckTag

/-! # The successor of a checked input

An output extended by one tag of the old check contains every tag of
that check by uniqueness of tags. The two row rules now apply in the
larger graph. No uniqueness of the old graph or of checks is required.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K ap get pad carry comp)
open Order.Compose (Hit Goal done sub)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {g h p t a b x y z : Fin n}

open Atoms.Equation (Unions)
variable {q : Fin n}

theorem contributesAdjoined (s : GroundNaturals Γ) (tp : Pf Γ (tag y p) d)
    (ay : Pf Γ (adjoin y p z) d) : Pf Γ (contributes y z) (d+8300) := by
  have i := Order.added (tag y.succ 0) Γ
  have r := s.map i
  have p' := carry i tp
  rw [tagMap] at p'
  have u := tagUnique (t:=0) r (get List.mem_cons_self) p'
  have w := newMember r.eq (mapAdjoin i ay)
  have l := ap (r.eq.mem (r.eq.symm u) (r.eq.refl z.succ)) w
  have g : Goal Γ (contributes y z) (max (max (d+8192+5) 2+10) (d+27)+1+2+4) :=
    (done l).imp.all
  exact pad (g ((contributesDepth ..).trans (by decide))) (by omega)

theorem successorRows (s : GroundNaturals Γ) (old : Pf Γ (good g) d)
    (ent : Pf Γ (entry g x y) d) (ax : Pf Γ (adjoin x x a) d)
    (tp : Pf Γ (tag y p) d) (ay : Pf Γ (adjoin y p z) d) (ag : Pf Γ (adjoin g q h) d) :
    Pf Γ (rows h a z) (d+16384) := by
  have u := subsetOfAdjoin ag
  have o := rowsMono u (rowsAt old ent)
  have r := entryMono u ent
  have c := contributesAdjoined s tp ay
  exact pad (growRows (d:=d+8300) s.eq (pad o (by omega)) (pad r (by omega))
    (pad ax (by omega)) (pad tp (by omega)) (pad ay (by omega)) c) (by omega)

private theorem successorInGraph (s : GroundNaturals Γ) (pair : Order.pairLaw n ∈ Γ)
    (union : Unions Γ) (old : Pf Γ (good g) d) (ent : Pf Γ (entry g x y) d)
    (ax : Pf Γ (adjoin x x a) d) (tp : Pf Γ (tag y p) d) (ay : Pf Γ (adjoin y p z) d) :
    Pf Γ (Force.checkAt z a) (d+21000) := by
  refine pad (checkByExtension (e:=d+16384) s.eq pair union a z old ?_) (by omega)
  intro m Δ f i q h ag
  have u := carry i old
  have v := carry i ent
  have w := carry i tp
  rw [goodMap] at u
  rw [entryEq] at v
  rw [tagMap] at w
  exact successorRows (s.map i) u v (mapAdjoin i ax) w (mapAdjoin i ay) (pad ag (by omega))

/-- A check of x and a tag of its value determine a check of x ∪ {x}. -/
theorem successorCheck (s : GroundNaturals Γ) (pair : Order.pairLaw n ∈ Γ)
    (union : Unions Γ) (ck : Pf Γ (Force.checkAt y x) d) (ax : Pf Γ (adjoin x x a) d)
    (tp : Pf Γ (tag y p) d) (ay : Pf Γ (adjoin y p z) d) :
    Pf Γ (Force.checkAt z a) (d+24000) := by
  have o := Hit.mk ck (checkDepth ..)
  rw [checkEq] at o
  let P := andF (good 0) (entry 0 x.succ y.succ)
  have i := Order.added P Γ
  have w := carry i tp
  rw [tagMap] at w
  have t := successorInGraph (g:=0) (d:=d+24) (s.map i) (i _ pair) (union.map i)
    (pad o.opened.left.pf (by omega)) (pad o.opened.right.pf (by omega))
    (pad (mapAdjoin i ax) (by omega)) (pad w (by omega)) (pad (mapAdjoin i ay) (by omega))
  apply pad (d:=max d (d+24+21000)+48) _ (by omega)
  refine o.elim (e:=d+24+21000) ?_ (checkDepth ..)
  rw [renCheck]
  exact done t

end Q5Bounds.Frontend.SetProof.Decide.Graph
end
