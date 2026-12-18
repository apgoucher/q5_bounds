import Q5Bounds.Q5.Lower.Frontend.CodeCheckRankLevels
import Q5Bounds.Q5.Lower.Frontend.CodeCheckAdjoinBase
import Q5Bounds.Q5.Lower.Frontend.CodeCheckAgreeRows

/-! # The ordered tag and the adjunction inside an intermediate level -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.CheckRank
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (regularF inLevelF dep_in)
open Q5Bounds.Theory (ordinalFormula)
open Force (Pf K N ap get pad carry comp)
open Q5Bounds.Frontend.SetProof.Order Q5Bounds.Frontend.SetProof.Order.Compose
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {κ L b r s h t x y z u v : Fin n}

theorem tagAt (lo : Rank.Layer Γ r) (md : Rank.Layer Γ s) (hi : Rank.Layer Γ h)
    (f : Pf Γ (.mem b r) 24) (g : Pf Γ (.mem r s) 24) (j : Pf Γ (.mem s h) 24)
    (low : Pf Γ (bounded y b) 24) (p : Pf Γ (Graph.tag y t) 24) :
    Pf Γ (inLevelF y r) (2^100+256) ∧ Pf Γ (inLevelF t h) (2^100+1704) := by
  let P := andF (empty (0 : Fin (n+1))) (ordered y.succ 0 t.succ)
  have tag : Hit Γ (ex P) 24 := ⟨p,of_decide_eq_true rfl⟩
  have v : Pf Γ (inLevelF y r) (2^100+256) :=
    fromLower lo.ground lo.ordinal lo.existsLevel (lowerOfBound f low)
  have i := added P Γ
  have e := emptyBound tag.opened.left.pf b.succ
  have u := lo.map i
  have z : Pf (P :: Γ.map (rename Fin.succ)) (inLevelF 0 r.succ) (2^100+256) :=
    fromLower u.ground u.ordinal u.existsLevel (lowerOfBound (carry i f) e)
  have a := Rank.pairRank u (md.map i) (hi.map i) (carry i g) (carry i j)
    (tag.opened.right.pad (by decide)) (Rank.carryIn i v) z
  refine ⟨v,?_⟩
  refine tag.elim (e:=2^100+1656) ?_ (small (dep_in ..))
  rw [renIn]
  exact done a

theorem move (E : EqEnv Γ) (p : Pf Γ (inLevelF t h) d) :
    Pf (HF.Formula.eq x t :: Γ) (inLevelF x h) (max d 6000+1) := by
  let A := HF.Formula.eq x t
  have k := E.push A
  have q : Pf (A :: Γ) A 0 := get List.mem_cons_self
  have b : ∀ i, Pf (A :: Γ) (.eq (two t h i) (two x h i)) 5 :=
    Fin.cases (k.symm q) (Fin.cases (pad (k.refl h) (by decide)) (fun i => i.elim0))
  have r := small (dep_in (0 : Fin 2) 1)
  have u := k.substitute (inLevelF (0 : Fin 2) 1) (r.trans (by decide))
    (two t h) (two x h) b
  rw [renIn,renIn] at u
  exact pad (ap u (extra A p)) (by omega)

theorem adjoinBound (hi : Rank.Layer Γ h) (p : Pf Γ (inLevelF t h) d)
    (u : Pf Γ (inLevelF y h) e) (j : Pf Γ (Graph.adjoin y t z) 24) :
    Pf Γ (bounded z h) (max (max d e) (2^100)+1300) := by
  let a := HF.Formula.mem 0 z.succ
  have i := added a Γ
  have hi' := hi.map i
  have q := Graph.mapAdjoin i j
  have m : Pf (a :: Γ.map (rename Fin.succ)) a 0 := get List.mem_cons_self
  have split := (Graph.atAdjoin q 0).left.ap m
  let l := HF.Formula.mem 0 y.succ
  have s := NameChild.down (hi'.ground.push l) (extra l hi'.ordinal)
    (extra l (Rank.carryIn i u)) (y:=0) (get (d:=0) List.mem_cons_self)
  have v := move (x:=0) hi'.ground.equality (Rank.carryIn i p)
  have k := Graph.casesOr split (small (dep_in ..)) s v
  exact pad ((done k).imp.all (small (boundedDepth ..))) (by omega)

/-- In the family construction the tag itself is collected. In the
    successor construction it is adjoined to the old name. -/
def Target (Γ : List (HF.Formula n)) (y t z : Fin n) : Prop :=
  z = t ∨ Pf Γ (Graph.adjoin y t z) 24

theorem Target.map (q : Target Γ y t z) (i : Force.extend f Γ Δ) :
    Target Δ (f y) (f t) (f z) :=
  q.imp (congrArg f) (Graph.mapAdjoin i)

theorem finish (a : Frame Γ κ L) (steps : Rank.Steps Γ b h 3)
    (i : Pf Γ (.mem h κ) 24) (low : Pf Γ (bounded y b) 24)
    (p : Pf Γ (Graph.tag y t) 24) (q : Target Γ y t z) :
    Pf Γ (.mem z L) (2^120) := by
  cases steps with
  | next two j hi =>
    cases two with
    | next one g md =>
      cases one with
      | next zero f lo =>
        cases zero
        obtain ⟨u,v⟩ := tagAt lo md hi f g j low p
        rcases q with rfl | aj
        · have l := liftBound (ordOfReg a.reg) i (lowerOfIn hi.unif v)
          exact pad (ap (a.values.character _).right.pf l) (by decide)
        · have s := mono md.ground md.ordinal md.existsLevel g u
          have r := mono hi.ground hi.ordinal hi.existsLevel j s
          exact pad (a.into i (adjoinBound hi v r aj)) (by decide)

theorem Frame.close (a : Frame Γ κ L) (mem : Pf Γ (.mem y L) 24)
    (p : Pf Γ (Graph.tag y t) 24) (q : Target Γ y t z) :
    Pf Γ (.mem z L) (2^120+192) := by
  let P := andF (.mem 0 κ.succ) (bounded y.succ 0)
  have hit := a.bound mem
  have i := added P Γ
  apply pad (d:=max (2^100+57) (2^120+48*3)+48) _ (by decide)
  refine hit.elim (p:=HF.Formula.mem z L) (e:=2^120+48*3) ?_ (of_decide_eq_true rfl)
  apply done
  apply (a.map i).room Rank.Steps.nil hit.opened.left.pf z.succ 3
  intro m Δ f j k r steps h
  have b := carry j hit.opened.right.pf
  rw [renBounded] at b
  have c := carry (comp i j) p
  rw [Graph.tagMap] at c
  exact finish k steps h b c (q.map (comp i j))

end Q5Bounds.Frontend.SetProof.Decide.CheckRank
end
