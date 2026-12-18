import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionListedFormula
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionListedSlices

/-! # Exact description of each critical listing by its stage name set -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth)
open Order.Compose (done Hit Goal)
open Force (Pf T named get pad ap carry comp)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S x y z : Fin n}

namespace Cross.Listed
open SetArithmetic (three)
open Order.Compose (iffF)
open CheckSeparation (takeTest takeBound tagged carryDescription)
open Greatest.Permutation.Diagonal (components)
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
variable {C θ N U t J : Fin n}
local notation "opair" => VonNeumannArithmetic.ordered

theorem numbersAt (e : Force.extend α (expanded (target (site Ω))) Γ) : GroundNaturals Γ :=
  (setupGround (earlyTheory Ω)).map (comp (Select.headExtension (setupTheory (earlyTheory Ω))) e)

private theorem normalize (k : GroundNaturals Γ) (hz : Pf Γ (empty z) 0)
    (h : Pf Γ (Graph.tag x t) 24) : Pf Γ (opair x z t) 800 := by
  have a : Hit Γ (Graph.tag x t) 24 := ⟨h,of_decide_eq_true rfl⟩
  have i := Union.opening a
  have E := k.map i
  have e := E.sameZero (a:=0) (b:=z.succ) a.opened.left.pf (pad (carry i hz) (by decide))
  have j : ∀ r, Pf _ (.eq (three x.succ 0 t.succ r) (three x.succ z.succ t.succ r)) 340 :=
    Fin.cases (pad (E.eq.refl x.succ) (by decide))
      (Fin.cases e (Fin.cases (pad (E.eq.refl t.succ) (by decide)) (fun r => r.elim0)))
  have q := E.eq.substitute (opair (0 : Fin 3) 1 2) (of_decide_eq_true rfl)
    (three x.succ 0 t.succ) (three x.succ z.succ t.succ) j
  rw [Graph.orderedEq,Graph.orderedEq] at q
  have w := ap q a.opened.right.pf
  exact pad (a.elim (p:=opair x z t) (done w) (of_decide_eq_true rfl)) (by decide)

private theorem toLabels (k : GroundNaturals Γ) (hz : Pf Γ (empty z) 0)
    (a : Slice Γ α W M θ L C N) (law : Pf Γ (Law (targetSite α) L U) 0)
    (m : Pf Γ (.mem t U) 0) : Pf Γ (labels N z t) T := by
  have r : Pf Γ (tagged (α 16) t) 51 := takeTest law m
  have p : Hit Γ (tagged (α 16) t) 51 := ⟨r,of_decide_eq_true rfl⟩
  have i := Union.opening p
  have o := normalize (x:=0) (t:=t.succ) (z:=z.succ) (k.map i) (carry i hz) p.opened.right.pf
  have v := (components (a.data.low.map i) (carry i (takeBound law m)) o).1
  have old : Inside _ (targetSite (Fin.succ ∘ α)) L.succ 0 (2^110) :=
    ⟨pad v (by decide),pad p.opened.left.pf (by decide)⟩
  have b := a.map i
  have x := Early.restrictName b.data b.carrier b.namesAt old
  refine pad (p.elim (p:=labels N z t) (e:=2^116) ?_ (of_decide_eq_true rfl)) (by decide)
  exact (Goal.witness (P:=andF (.mem 0 N.succ.succ) (opair 0 z.succ.succ t.succ.succ))
    0 ((done x).leftRight (done o))).raise (by decide)

private theorem fromName (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Slice Γ α W M θ L C N) (law : Pf Γ (Law (targetSite α) L U) 0)
    (m : Pf Γ (.mem x N) 24) : Pf Γ (Graph.contributes x U) (7*T) := by
  let P := HF.Formula.mem x L
  let Q := named (targetSite α) x
  have i := Force.addContext Γ P
  have j := Force.addContext (P :: Γ) Q
  have r := comp i j
  have v := Listing.contributes (U:=U) (y:=x) (a.data.map r) (carryDescription r law)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have l := Listed.inside a m
  have q := Listed.live e a (pad m (by decide))
  exact pad ((v.inlineProof (Order.extra P q)).inlineProof l) (by decide)

private theorem fromLabels (e : Force.extend α (expanded (target (site Ω))) Γ)
    (hz : Pf Γ (empty z) 0) (a : Slice Γ α W M θ L C N)
    (law : Pf Γ (Law (targetSite α) L U) 0)
    (m : Pf Γ (labels N z t) 0) : Pf Γ (.mem t U) (8*T) := by
  have p : Hit Γ (labels N z t) 0 := ⟨m,of_decide_eq_true rfl⟩
  have i := Union.opening p
  have h := fromName (U:=U.succ) (x:=0) (comp e i) (a.map i)
    (carryDescription i law) p.opened.left.pf
  have k := Hit.mk h (show depth (Graph.contributes 0 U.succ) ≤ 430 from of_decide_eq_true rfl)
  have r := Graph.tagIntro (c:=z.succ) (y:=0) (t:=t.succ) (carry i hz) p.opened.right.pf
  have q := (k.atSlot t.succ).ap r
  exact pad (p.elim (p:=.mem t U) (done q.pf) (of_decide_eq_true rfl)) (by decide)

theorem described (e : Force.extend α (expanded (target (site Ω))) Γ)
    (hz : Pf Γ (empty z) 0) (a : Slice Γ α W M θ L C N)
    (law : Pf Γ (Law (targetSite α) L U) 0) : Pf Γ (describes U N z) (9*T) := by
  have i := Order.added (HF.Formula.mem 0 U.succ) Γ
  have j := Order.added (labels N.succ z.succ 0) Γ
  have p := toLabels (U:=U.succ) (z:=z.succ) (t:=0) ((numbersAt e).map i)
    (carry i hz) (a.map i) (carryDescription i law) (get List.mem_cons_self)
  have q := fromLabels (U:=U.succ) (z:=z.succ) (t:=0) (comp e j)
    (carry j hz) (a.map j) (carryDescription j law) (get List.mem_cons_self)
  have out : Goal Γ (describes U N z) (9*T) :=
    ((done p).imp.leftRight (done q).imp).all.raise (by decide)
  exact out (of_decide_eq_true rfl)

theorem identical (k : GroundNaturals Γ) (l : Pf Γ (describes J N z) (18*T))
    (r : Pf Γ (describes U N z) (18*T)) : Pf Γ (.eq J U) (19*T) := by
  have u := (Hit.mk l (show depth (describes J N z) ≤ 430 from of_decide_eq_true rfl)).fresh
  have v := (Hit.mk r (show depth (describes U N z) ≤ 430 from of_decide_eq_true rfl)).fresh
  have p := ap (Order.extra _ v.right.pf) u.left.start.pf
  have q := ap (Order.extra _ u.right.pf) v.left.start.pf
  have out : Goal Γ (.all (iffF (.mem 0 J.succ) (.mem 0 U.succ))) (18*T+80) :=
    ((done p).imp.leftRight (done q).imp).all.raise (by decide)
  have ext := CheckUnique.extAt (get (d:=0) k.ext) J U
  exact pad (ap ext (out (of_decide_eq_true rfl))) (by decide)

end Cross.Listed
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
