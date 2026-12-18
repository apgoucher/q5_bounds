import Q5Bounds.Q5.Lower.Frontend.CodeCheckSeparationTotal
import Q5Bounds.Q5.Lower.Frontend.CodeCheckSuccessorFirst

/-! # Each member of the family is explained by the separated graph

Open the two filters in order. The tag filter gives a member of S
and the value filter gives a number checked by that member. Both
witnesses may now be reused in the first rule of the check graph.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.Family
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K ap get pad carry comp checkAt)
open Order.Compose (Hit Goal done)
open CheckSeparation
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
attribute [local irreducible] checkAt

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {κ L W S G M U x y p : Fin n}

/-- Inserting a bounded check in the separated graph, under extensions. -/
def Lookup (Γ : List (HF.Formula n)) (G W L : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x y, Pf Δ (.mem x (f W)) 512 → Pf Δ (.mem y (f L)) 512 → Pf Δ (checkAt y x) 512 →
      Pf Δ (entry (f G) x y) (2^221)

theorem Lookup.map (insert : Lookup Γ G W L) (i : Force.extend f Γ Δ) :
    Lookup Δ (f G) (f W) (f L) := fun j => insert (comp i j)

private theorem reasonSmall (G W p : Fin n) : depth (Graph.reason G W p) ≤ 430 := by
  have h := depth_rename (SetArithmetic.three G W p) (Graph.reason 0 1 2)
  rw [Graph.reasonMap] at h
  exact h.le.trans (by decide +kernel)

private theorem reasonFromValue (insert : Lookup Γ G W L)
    (values : Pf Γ (describe .values L W W S) 0)
    (m : Pf Γ (.mem y S) 24) (t : Pf Γ (Graph.tag y p) 24) :
    Pf Γ (Graph.reason G W p) (2^221+120) := by
  let P := andF (HF.Formula.mem 0 W.succ) (checkAt y.succ 0)
  have u : Hit Γ (ex P) 51 := ⟨takeTest values m,(valueDepth W y).le.trans (by decide)⟩
  have i := Order.added P Γ
  have ent := insert i 0 y.succ (pad u.opened.left.pf (by decide))
    (pad (carry i (takeBound values m)) (by decide)) (pad u.opened.right.pf (by decide))
  have a := carry i t
  rw [Graph.tagMap] at a
  have r := Graph.reasonIntro (a:=W.succ) u.opened.left.pf ent a
  apply pad (d:=max 51 (max 24 (max (2^221) 24+36)+36)+48) _ (by decide)
  refine u.elim (e:=max 24 (max (2^221) 24+36)+36) ?_ (reasonSmall ..)
  rw [Graph.reasonMap]
  exact done r

theorem reasonFromTag (insert : Lookup Γ G W L)
    (values : Pf Γ (describe .values L W W S) 0)
    (tags : Pf Γ (describe .tags L S S U) 0) (m : Pf Γ (.mem p U) 0) :
    Pf Γ (Graph.reason G W p) (2^221+168) := by
  let P := andF (HF.Formula.mem 0 S.succ) (Graph.tag 0 p.succ)
  have u : Hit Γ (ex P) 51 := ⟨takeTest tags m,(taggedDepth S p).le.trans (by decide)⟩
  have i := Order.added P Γ
  have r := reasonFromValue (y:=0) (p:=p.succ) (insert.map i) (carryDescription i values)
    u.opened.left.pf u.opened.right.pf
  apply pad (d:=max 51 (2^221+120)+48) _ (by decide)
  refine u.elim (e:=2^221+120) ?_ (reasonSmall ..)
  rw [Graph.reasonMap]
  exact done r

theorem familyFirst (insert : Lookup Γ G W L)
    (values : Pf Γ (describe .values L W W S) 0)
    (tags : Pf Γ (describe .tags L S S U) 0) :
    Goal Γ (Graph.firstRow G W U) (2^221+174) := by
  have i := Order.added (.mem 0 U.succ) Γ
  have r := reasonFromTag (p:=0) (insert.map i) (carryDescription i values)
    (carryDescription i tags) (get List.mem_cons_self)
  exact (done r).imp.all

end Q5Bounds.Frontend.SetProof.Decide.Family
end
