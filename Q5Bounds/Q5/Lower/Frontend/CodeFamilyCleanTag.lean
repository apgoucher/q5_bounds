import Q5Bounds.Q5.Lower.Frontend.CodeFamilyBase
import Q5Bounds.Q5.Lower.Frontend.CodeSetSupply

/-! # The two clauses of cleanliness for a tagged pair

Every pair t in a member z of the enlarged family will be shown to
be a tag of a member u of the value set. For z in the old family this
will follow by reading the first row of the check graph. For z equal
to the new member U the tag filter gives the same fact directly.

Here assume this tag description for t. Given t = ⟨y,c⟩, open the
description and obtain t = ⟨u,e⟩ for an empty e. Pair injectivity
gives u = y and e = c. Thus y is in S. If c were the singleton of d
then d would belong to e, a contradiction. This proves the second
clause for every carrier C. Both coordinate comparisons cost 496
under the two pair hypotheses, and the remaining proof plus the
two witness eliminations fits height 1024 above the tag description.
 -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.Family
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K checkAt pad get ap carry comp)
open Order.Compose (Hit Goal done)
open CheckSeparation
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {a b c C g p t u v x y z L W U S₀ S : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}

/-- The conclusion required of an entry with coordinates y and c. -/
def entryClauses (C S y c : Fin n) :=
  andF (HF.Formula.mem y S) (.all (.imp (doubleton 0 0 c.succ) (.mem 0 C.succ)))

private theorem carrierClause (E : Order.EqEnv Γ) (C : Fin n)
    (h : Pf Γ (empty a) 24) (eq : Pf Γ (.eq a c) 496) :
    Pf Γ (.all (.imp (doubleton 0 0 c.succ) (.mem 0 C.succ))) 600 := by
  let P := doubleton 0 0 c.succ
  let Δ := P :: Γ.map (rename Fin.succ)
  have i := Order.added P Γ
  have F := E.map i
  have e : Pf Δ (.eq a.succ c.succ) 496 := carry i eq
  have m : Pf Δ (.mem 0 c.succ) 80 := F.leftMem (get List.mem_cons_self)
  have r := ap (F.mem (F.refl 0) (F.symm e)) m
  have no : Pf Δ (.imp (.mem 0 a.succ) .bot) 26 :=
    Order.extra P (h.fresh.enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl)
  have bad := ap no r
  exact (Order.extra ((HF.Formula.mem 0 C.succ).imp .bot) bad).impI.classical.impI.allI.enlarge
    (of_decide_eq_true rfl) (by decide)

private theorem compareAtPair (E : Order.EqEnv Γ) (C : Fin n)
    (m : Pf Γ (.mem u S) 51) (h : Pf Γ (empty a) 24)
    (l : Pf Γ (ordered u a t) 24) (r : Pf Γ (ordered y c t) 24) :
    Pf Γ (entryClauses C S y c) 672 := by
  let P := ordered u a t
  let Q := ordered y c t
  have F := (E.push P).push Q
  obtain ⟨uy,ac⟩ := F.injective (x:=u) (y:=a) (u:=y) (v:=c) (w:=t)
    (.tail _ List.mem_cons_self) List.mem_cons_self
  have old := ap (F.mem uy (F.refl S)) (Order.extra Q (Order.extra P m))
  have cond := carrierClause F C (Order.extra Q (Order.extra P h)) ac
  have both := old.andI cond (of_decide_eq_true rfl)
  exact (both.inlineProof (Order.extra P r)).inlineProof l

private theorem readTag (E : Order.EqEnv Γ) (C : Fin n)
    (m : Pf Γ (.mem u S) 51) (tag : Pf Γ (Graph.tag u t) 24)
    (r : Pf Γ (ordered y c t) 24) : Pf Γ (entryClauses C S y c) 720 := by
  let P := andF (empty 0) (ordered u.succ 0 t.succ)
  have i := Order.added P Γ
  have q := Hit.mk tag ((tagHeight ..).le.trans (by decide))
  have o := carry i r
  rw [Graph.orderedEq] at o
  have p := compareAtPair (E.map i) C.succ (carry i m) q.opened.left.pf q.opened.right.pf o
  exact q.elim (e:=672) (done p) (of_decide_eq_true rfl)

theorem cleanOfTagged (E : Order.EqEnv Γ) (C : Fin n)
    (aj : Pf Γ (Graph.adjoin S₀ U S) 0) (tag : Pf Γ (tagged S₀ t) d)
    (r : Pf Γ (ordered y c t) 24) :
    Pf Γ (entryClauses C S y c) (max d 720 + 48) := by
  let P := andF (HF.Formula.mem 0 S₀.succ) (Graph.tag 0 t.succ)
  have i := Order.added P Γ
  have q := Hit.mk tag ((taggedDepth ..).le.trans (by decide))
  have o := carry i r
  rw [Graph.orderedEq] at o
  have m := Graph.oldMember (Graph.mapAdjoin i aj) q.opened.left.pf
  have p := readTag (E.map i) C.succ m q.opened.right.pf o
  exact q.elim (e:=720) (done p) (of_decide_eq_true rfl)

end Q5Bounds.Frontend.SetProof.Decide.Family
end
