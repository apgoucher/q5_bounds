import Q5Bounds.Q5.Lower.Frontend.CodeArithmeticAddRowBase

/-! # Addition iterations agree at the next row

Open both step witnesses. Their old entries agree by hypothesis, and
transport along that equality identifies the two new successor values.
Use the prescribed successor of the index for both new keys. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Iteration
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename two)
open GraphKit (depth depth_rename depth_and)
open GroundMatrix.Terms.Addition (cap)
open AddSeed
open AddAdvance (Agree succDepth)
open Search.Reflection.NumberLaws.Pure (Basis)
open private Search.Reflection.NumberLaws.Pure.succEq
  from Q5Bounds.Q5.Lower.Frontend.CodeSearchFixedPure
variable {n d : Nat} {Γ : List (HF.Formula n)} {g h i j k u v a b c t : Fin n}

open AddAdvance (node nodeDepth)
open MulAdvance (scope liftSlot carry openThree witness)

private theorem sameValue (E : Basis Γ) (e : Pf Γ (.eq a c) 518)
    (s : Pf Γ (successor a b) 72) (r : Pf Γ (successor c t) 72) :
    Pf Γ (.eq b t) 720 := by
  have m : Agree Γ (two a b) (two c b) 523 := by
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)
    · exact ⟨pad e (by decide),Order.AtRank.symm (by decide) E.eq e⟩
    · exact ⟨pad (Order.AtRank.refl (k:=K) (by decide) E.eq b) (by decide),pad (Order.AtRank.refl (k:=K) (by decide) E.eq b) (by decide)⟩
  have p := congrFull E (successor (0 : Fin 2) 1) (by rw [succDepth]; decide) _ _ m (by decide)
  rw [succDepth] at p
  have q : Pf Γ ((successor a b).imp (successor c b)) 671 := p
  have u : Pf (successor c t :: successor c b :: Γ) (.eq b t) 340 :=
    Search.Reflection.NumberLaws.Pure.succEq ((E.push _).push _) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact ((ap q s).cut ((extra (successor c b) r).cut u)).enlarge
    (of_decide_eq_true rfl) (by decide)

private theorem splitRow (E : Basis Γ) (s : Pf Γ (successor i j) 0)
    (w : Pf Γ (node g i a k b) 0) :
    Pf Γ (entry g i a) 24 ∧ Pf Γ (successor a b) 72 ∧ Pf Γ (entry g j b) 720 := by
  have z : price (node g i a k b) ≤ K := by rw [price,nodeDepth]; decide
  have m := w.right z
  have hm : price (andF (successor i k) (andF (successor a b) (entry g k b))) ≤ K :=
    by simp only [price,depth_and,succDepth,entryDepth]; decide
  have u := m.right hm
  have hu : price (andF (successor a b) (entry g k b)) ≤ K :=
    by rw [price,depth_and,succDepth,entryDepth]; decide
  exact ⟨w.left z,u.left hu,nextEntry E s (m.left hm) (u.right hu)⟩

private theorem compareNodes {w : Fin n}
    (E : Basis Γ) (fg : Pf Γ (functional g) 120) (fh : Pf Γ (functional h) 120)
    (s : Pf Γ (successor i j) 0) (prev : Pf Γ (compareAt g h i) 512)
    (l : Pf Γ (node g i a k b) 0) (r : Pf Γ (node h i c w t) 0) :
    Pf Γ (compareAt g h j) 752 := by
  obtain ⟨u,x,y⟩ := splitRow E s l
  obtain ⟨v,z,m⟩ := splitRow E s r
  exact compareEntries E fg fh y m (sameValue E (atPrevious prev u v) x z)

private def addBody (g i : Fin n) := node (liftSlot g) (liftSlot i) 2 1 0

private theorem compareRight (E : Basis Γ) (fg : Pf Γ (functional g) 120)
    (fh : Pf Γ (functional h) 120) (s : Pf Γ (successor i j) 0)
    (prev : Pf Γ (compareAt g h i) 512)
    (l : Pf Γ (node g i a k b) 0) (r : Pf Γ (AddAdvance.one h i) 520) :
    Pf Γ (compareAt g h j) 896 := by
  let V := addBody h i
  have B : Basis (scope Γ V) := ((E.fresh.push (ex (ex V))).fresh.push (ex V)).fresh.push V
  have q : Pf (scope Γ V) (compareAt (liftSlot g) (liftSlot h) (liftSlot j)) 752 :=
    compareNodes (g:=liftSlot g) (h:=liftSlot h) (i:=liftSlot i) (j:=liftSlot j)
      (a:=liftSlot a) (k:=liftSlot k) (b:=liftSlot b) (c:=2) (w:=1) (t:=0)
      B (carry fg V) (carry fh V) (carry s V) (carry prev V)
      (carry l V) (witness Γ V)
  exact openThree (u:=V) (p:=compareAt g h j) (e:=752) r q
    ((nodeDepth ..).le.trans (by decide)) (of_decide_eq_true rfl)

theorem addRow (E : Basis Γ) (fg : Pf Γ (functional g) 120)
    (fh : Pf Γ (functional h) 120) (s : Pf Γ (successor i j) 0)
    (prev : Pf Γ (compareAt g h i) 512)
    (l : Pf Γ (AddAdvance.one g i) 520) (r : Pf Γ (AddAdvance.one h i) 520) :
    Pf Γ (compareAt g h j) 7900 := by
  let U := addBody g i
  have B : Basis (scope Γ U) := ((E.fresh.push (ex (ex U))).fresh.push (ex U)).fresh.push U
  have q : Pf (scope Γ U) (compareAt (liftSlot g) (liftSlot h) (liftSlot j)) 896 :=
    compareRight (g:=liftSlot g) (h:=liftSlot h) (i:=liftSlot i) (j:=liftSlot j)
      (a:=2) (k:=1) (b:=0) B (carry fg U) (carry fh U) (carry s U) (carry prev U)
      (witness Γ U) (carry r U)
  exact pad (openThree (u:=U) (p:=compareAt g h j) (e:=896) l q
    ((nodeDepth ..).le.trans (by decide)) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Iteration
end
