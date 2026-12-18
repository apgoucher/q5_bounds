import Q5Bounds.Q5.Lower.Frontend.CodeFamilyCheckFirst
import Q5Bounds.Q5.Lower.Frontend.CodeCheckSuccessorSecond
import Q5Bounds.Q5.Lower.Frontend.CodeCheckRankTag
import Q5Bounds.Q5.Lower.Frontend.CodeDecideDecoder

/-! # Every member of W supplies a value and all its tags

Coverage supplies a bounded check y of x. Insert that check into the
graph and the value filter. For each tag of y, the three intermediate
levels place the tag in L, so it belongs to the tag filter as well.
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

theorem filterValue (values : Pf Γ (describe .values L W W S) 0)
    (xw : Pf Γ (.mem x W) 0) (yl : Pf Γ (.mem y L) 24) (ck : Pf Γ (checkAt y x) 24) :
    Pf Γ (.mem y S) 85 := by
  have c : Goal Γ (childAt y W) (max 0 24+36) := by
    refine Goal.witness x ?_
    rw [Line.rename_and,renCheck]
    exact (done xw).leftRight (done ck)
  exact CheckSeparation.put values yl (c ((valueDepth W y).le.trans (by decide)))

theorem filterTag (lo : CheckRank.Frame Γ κ L) (tags : Pf Γ (describe .tags L S S U) 0)
    (yl : Pf Γ (.mem y L) 24) (ys : Pf Γ (.mem y S) 85)
    (t : Pf Γ (Graph.tag y p) 24) : Pf Γ (.mem p U) (2^120+217) := by
  have c : Goal Γ (tagged S p) (max 85 24+36) := by
    refine Goal.witness y ?_
    rw [Line.rename_and,Graph.tagMap]
    exact (done ys).leftRight (done t)
  have b := lo.close (z:=p) yl t (Or.inl rfl)
  exact pad (CheckSeparation.put tags b (c ((taggedDepth S p).le.trans (by decide)))) (by decide)

theorem allTags (lo : CheckRank.Frame Γ κ L) (tags : Pf Γ (describe .tags L S S U) 0)
    (yl : Pf Γ (.mem y L) 24) (ys : Pf Γ (.mem y S) 85) :
    Pf Γ (Graph.contributes y U) (2^120+223) := by
  have i := Order.added (Graph.tag y.succ 0) Γ
  have a := filterTag (y:=y.succ) (p:=0) (lo.map i) (carryDescription i tags)
    (carry i yl) (carry i ys) (get List.mem_cons_self)
  exact (done a).imp.all ((Graph.contributesDepth ..).trans (by decide))

private theorem supply (insert : Lookup Γ G W L) (lo : CheckRank.Frame Γ κ L)
    (values : Pf Γ (describe .values L W W S) 0) (tags : Pf Γ (describe .tags L S S U) 0)
    (xw : Pf Γ (.mem x W) 0) (yl : Pf Γ (.mem y L) 24) (ck : Pf Γ (checkAt y x) 24) :
    Pf Γ (Graph.provided G x U) (2^221+36) := by
  have ys := filterValue values xw yl ck
  have u := allTags lo tags yl ys
  have i : Force.extend id Γ Γ := Atoms.EqLogic.keep (fun _ h => h)
  have ent := insert i x y (pad xw (by decide)) (pad yl (by decide)) (pad ck (by decide))
  exact pad (Graph.providedIntro ent u) (by decide)

theorem provideFromCoverage (insert : Lookup Γ G W L) (lo : CheckRank.Frame Γ κ L)
    (nums : Pf Γ (numbers W) 48) (cov : Pf Γ (covered W L) (2^243+2^225))
    (values : Pf Γ (describe .values L W W S) 0) (tags : Pf Γ (describe .tags L S S U) 0)
    (xw : Pf Γ (.mem x W) 0) : Pf Γ (Graph.provided G x U) (2^243+2^225+128) := by
  have num := ap (testNumber nums x).1 xw
  have a := checkInLevel (applyCoverage cov (pad num (by decide)))
  let P := andF (HF.Formula.mem 0 L.succ) (checkAt 0 x.succ)
  have r : Hit Γ (ex P) (2^243+2^225+51) := by
    refine ⟨pad a (by decide),?_⟩
    simp only [P,depth_ex,depth_and,depth,checkHeight]
    decide
  have i := Order.added P Γ
  have b := supply (x:=x.succ) (y:=0) (insert.map i) (lo.map i)
    (carryDescription i values) (carryDescription i tags) (carry i xw)
    r.opened.left.pf r.opened.right.pf
  apply pad (d:=max (2^243+2^225+51) (2^221+36)+48) _ (by decide)
  refine r.elim (e:=2^221+36) ?_ (Graph.providedSmall ..)
  rw [Graph.providedMap]
  exact done b

theorem familySecond (insert : Lookup Γ G W L) (lo : CheckRank.Frame Γ κ L)
    (nums : Pf Γ (numbers W) 48) (cov : Pf Γ (covered W L) (2^243+2^225))
    (values : Pf Γ (describe .values L W W S) 0) (tags : Pf Γ (describe .tags L S S U) 0) :
    Goal Γ (Graph.secondRow G W U) (2^243+2^225+134) := by
  have i := Order.added (.mem 0 W.succ) Γ
  have v := carry i cov
  rw [renCovered] at v
  have r := provideFromCoverage (x:=0) (insert.map i) (lo.map i)
    (carryNumbers i nums) v (carryDescription i values) (carryDescription i tags)
    (get List.mem_cons_self)
  exact (done r).imp.all

theorem familyRows (insert : Lookup Γ G W L) (lo : CheckRank.Frame Γ κ L)
    (nums : Pf Γ (numbers W) 48) (cov : Pf Γ (covered W L) (2^243+2^225))
    (values : Pf Γ (describe .values L W W S) 0) (tags : Pf Γ (describe .tags L S S U) 0) :
    Pf Γ (Graph.rows G W U) (2^243+2^225+158) := by
  have l := familyFirst insert values tags
  have r := familySecond insert lo nums cov values tags
  exact pad (l.leftRight r (Graph.rowsDepth ..)) (by decide)

end Q5Bounds.Frontend.SetProof.Decide.Family
end
