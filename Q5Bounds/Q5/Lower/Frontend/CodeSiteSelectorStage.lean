import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStage
import Q5Bounds.Q5.Lower.Frontend.CodeSiteBoundedSelector

/-! # Two membership inductions for the low selector

A coordinate above the bound on a name is chosen before any condition.
After a condition has arrived, another induction selects a minimal
member of the table of possible hits. Neither step needs to form a
new set of candidates. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (regularF coordinateF dep_coord)
open Order.Compose (Hit Goal done level regDepth ordOfReg trans small renReg renCoord)
open Force (Pf get ap pad carry comp)
open Decide
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Union.above Union.offer Union.opening
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
open Line.Ground (inductionF progressiveF beforeF)
open GroundRules (Ready Rule)
open Q5Bounds.Theory (ordinalFormula)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {κ β x y i D : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
    {α : Fin 19 → Fin n}

private def avoid (κ β x : Fin n) :=
  HF.Formula.imp (.mem x κ) (.imp (.mem β x) (.imp (regularF x) .bot))

private def prior (κ β x : Fin n) :=
  HF.Formula.all (.imp (.mem 0 x.succ) (avoid κ.succ β.succ 0))

private def stepSelector (κ β : Fin n) :=
  HF.Formula.all (.imp (prior κ.succ β.succ 0) (avoid κ.succ β.succ 0))

private theorem avoidSize (κ β x : Fin n) : depth (avoid κ β x) ≤ 203 := by
  have t := Order.regularDepth
  simp only [avoid,regularF,depth,depth_rename]
  omega

private theorem priorSize (κ β x : Fin n) : depth (prior κ β x) ≤ 205 := by
  have t := avoidSize κ.succ β.succ 0
  simp only [prior,depth]
  omega

private theorem renAvoid : rename f (avoid κ β x) = avoid (f κ) (f β) (f x) := by
  simp only [avoid,rename,renReg]

private theorem renPrior : rename f (prior κ β x) = prior (f κ) (f β) (f x) := by
  simp only [prior,rename,renAvoid]
  rfl

private def test := avoid (1 : Fin 3) 2 0

def coordinateRule : Rule :=
  Rule.induct test (by decide) ((avoidSize ..).trans (by decide))

/-- If every earlier regular has been excluded, a regular witness
cannot be a limit of regulars. -/
private theorem atCoordinate (o : Pf Γ (ordinalFormula κ) 48)
    (r : Pf Γ (regularF x) 0) (lo : Pf Γ (.mem β x) 0)
    (hi : Pf Γ (.mem x κ) 0) (hs : Pf Γ (prior κ β x) 0) :
    Pf Γ (coordinateF x) 200 := by
  let L := Head.limitAt x
  have a := Union.above (Γ:=L :: Γ) (κ:=x) (β:=β)
    (get List.mem_cons_self) (pad (Order.extra L lo) (by decide))
  have j := Union.opening a
  have h := carry j (Order.extra L hs)
  rw [renPrior] at h
  have ih := (Hit.mk h (small (priorSize ..))).atSlot 0
  rw [rename,rename,renAvoid] at ih
  have v := a.opened.right
  have lower : Pf _ (.mem 0 κ.succ) 78 :=
    trans (s:=κ.succ) (t:=x.succ) (carry j (Order.extra L o))
      (carry j (Order.extra L hi)) v.left.pf
  have b := (((ih.ap v.left.pf).ap lower).ap a.opened.left.pf).ap v.right.pf
  have no := a.elim (p:=.bot) (done b.pf) (of_decide_eq_true rfl)
  rw [coordinateF,Line.rename_and,rename,rename]
  refine pad (((done r).leftRight (done no).imp) ?_) (by decide)
  have s := dep_coord x
  rw [coordinateF,Line.rename_and,rename,rename] at s
  exact small s

/-- The given bound and all slots in the current environment are
transported together to the scope containing the new coordinate. -/
theorem withCoordinate (law : Ready Γ [coordinateRule])
    (o : Pf Γ (ordinalFormula κ) 48) (l : Pf Γ (Head.limitAt κ) 0)
    (b : Pf Γ (.mem β κ) 24)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ i, Pf Δ (.mem (f β) i) 0 → Pf Δ (.mem i (f κ)) 0 →
      Pf Δ (coordinateF i) 0 → Pf Δ .bot d) : Pf Γ .bot (d+512) := by
  have ind := law.induct (P:=test) (a:=by decide)
    (s:=(avoidSize ..).trans (by decide)) List.mem_cons_self (two κ β)
  simp only [inductionF,progressiveF,beforeF,test,rename,renAvoid] at ind
  have t : Pf Γ ((stepSelector κ β).imp (.all (avoid κ.succ β.succ 0))) 4 := ind
  let Ξ := regularF (0 : Fin (n+1)) :: HF.Formula.mem β.succ 0 ::
    HF.Formula.mem 0 κ.succ :: prior κ.succ β.succ 0 :: Γ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ Ξ :=
    fun _ h => .tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem h))))
  have c := atCoordinate (κ:=κ.succ) (x:=0) (β:=β.succ) (Γ:=Ξ) (carry j o)
    (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
    (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have k := Force.addContext Ξ (coordinateF 0)
  have z := go (comp j k) 0 (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) (get List.mem_cons_self)
  have a : Goal Γ (stepSelector κ β) (200+d+12) := (done (z.inlineProof c)).imp.imp.imp.imp.all
  have s := priorSize κ.succ β.succ 0
  have h := avoidSize κ.succ β.succ 0
  have u := ap t (a (by simp only [stepSelector,depth]; omega))
  have p := Union.above l b
  have e := Union.opening p
  have w := (Hit.mk u (by rw [depth]; omega)).map e
  rw [rename,renAvoid] at w
  have v := w.atSlot 0
  rw [renAvoid] at v
  have bad := ((v.ap p.opened.right.left.pf).ap p.opened.left.pf).ap p.opened.right.right.pf
  exact pad (p.elim (p:=.bot) (done bad.pf) (of_decide_eq_true rfl)) (by omega)

def firstRule : Rule :=
  Rule.induct ((HF.Formula.mem 0 1).imp (.bot : HF.Formula 2)) (by decide) (by decide)

def earlier (i D : Fin n) :=
  HF.Formula.all (.imp (.mem 0 i.succ) (.imp (.mem 0 D.succ) .bot))

theorem withFirst (law : Ready Γ [firstRule]) (hit : Pf Γ (.mem i D) h)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ j, Pf Δ (.mem j (f D)) 0 → Pf Δ (earlier j (f D)) 0 →
      Pf Δ .bot d) : Pf Γ .bot (max h d+32) := by
  let Ξ := HF.Formula.mem 0 D.succ :: earlier 0 D.succ :: Γ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ Ξ :=
    fun _ h => .tail _ (.tail _ (List.mem_map_of_mem h))
  have z := go j 0 (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
  let P := HF.Formula.all (.imp (earlier 0 D.succ) (.imp (.mem 0 D.succ) .bot))
  have a : Goal Γ P (d+8) := (done z).imp.imp.all
  have t : Pf Γ (P.imp (.all (.imp (.mem 0 D.succ) .bot))) 2 :=
    law.induct (P:=((HF.Formula.mem 0 1).imp (.bot : HF.Formula 2)))
      (a:=by decide) (s:=by decide) List.mem_cons_self (fun _ => D)
  have allNo := ap t (a (of_decide_eq_true rfl))
  have no := (Hit.mk allNo (of_decide_eq_true rfl)).atSlot i
  exact pad (ap no.pf hit) (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
end
