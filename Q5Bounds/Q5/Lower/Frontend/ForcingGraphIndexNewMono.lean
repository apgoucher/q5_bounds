import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewBase

/-! # Retaining all child witnesses under inclusion of recursion graphs -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.Compute
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex computation)
open Force (Pf K pad get ap carry comp)
open SetArithmetic (rename two three)
open Order.Compose (Hit Goal done sub small iffF)
open Decide.Graph (orderedEq entryEq ordDepth entDepth entryMono carrySub entryIntro
  adjoin mapAdjoin atAdjoin subsetOfAdjoin changePair casesOr adjoinExists adjoinEntry)
open Atoms.Equation (join joinIntro Unions openOne forEach allIn)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S C U B g h p x a b t y z v u : Fin n}
    {k : Operation}

open private Decide.Graph.sameWitness Decide.Graph.transferOutput
  from Q5Bounds.Q5.Lower.Frontend.CodeCheckAdjoinMono

theorem rowsAt (o : Pf Γ (good k g) d) (e' : Pf Γ (entry g a z) e) :
    Pf Γ (rows k g a z) (max (d+4) e+1) := by
  have v := (Hit.mk o (small (goodDepth ..))).atSlot a
  rw [rename,rename,entryEq,rowsMap] at v
  have l := v.atSlot z
  rw [rename,entryEq,rowsMap] at l
  exact ap l.pf e'

theorem reasonMono (u : Pf Γ (sub g h) d) (r : Hit Γ (reason k g a t) e) :
    Goal Γ (reason k h a t) (max d e+340) := by
  apply Goal.raise (Decide.Graph.sameWitness (e:=max d 24+252) r ?_) (by omega)
  intro Δ i l
  have v := Decide.Graph.transferOutput (b:=0) (carrySub i u) l.right
  exact Goal.raise ((done l.left.pf).leftRight v) (by omega)

theorem rowsMono (u : Pf Γ (sub g h) d) (r : Pf Γ (rows k g a z) e) :
    Pf Γ (rows k h a z) (max d e+420) := by
  have old := Hit.mk r (small (rowsDepth ..))
  have one : Goal Γ (firstRow k h a z) (max d e+380) := by
    have l := old.left.fresh.start
    have m := reasonMono (a:=a.succ) (t:=0) (carrySub (Order.added (.mem 0 z.succ) Γ) u) l
    exact Goal.raise m.imp.all (by omega)
  have two : Goal Γ (secondRow k h a z) (max d e+380) := by
    have l := old.right.fresh.start
    have m := Decide.Graph.transferOutput (b:=0) (carrySub (Order.added (.mem 0 a.succ) Γ) u) l
    exact Goal.raise m.imp.all (by omega)
  exact pad (one.leftRight two (small (rowsDepth ..))) (by omega)

theorem relabelRows (E : Order.EqEnv Γ)
    (l : Pf Γ (ordered a z p) d) (s : Pf Γ (ordered x y p) e)
    (r : Pf Γ (rows k h a z) j) :
    Pf Γ (rows k h x y) (max d (max e j)+1200) := by
  let D := ordered x y p :: ordered a z p :: Γ
  have E' : Order.EqEnv D := (E.push (ordered a z p)).push (ordered x y p)
  obtain ⟨ax,zy⟩ := E'.injective (x:=a) (y:=z) (u:=x) (v:=y) (w:=p)
    (.tail _ List.mem_cons_self) List.mem_cons_self
  have equate : ∀ i, Pf D (.eq (three h a z i) (three h x y i)) 496 :=
    Fin.cases (pad (E'.refl h) (by decide))
      (Fin.cases ax (Fin.cases zy (fun i => i.elim0)))
  have cost : depth (rows k (0 : Fin 3) 1 2) ≤ 44 := rowsDepth ..
  have u := E'.substitute (rows k (0 : Fin 3) 1 2) (cost.trans (by decide))
    (three h a z) (three h x y) equate
  rw [rowsMap,rowsMap] at u
  have u' : Pf D ((rows k h a z).imp (rows k h x y)) 1093 :=
    pad u (Nat.add_le_add_left (Nat.mul_le_mul_left 12 cost) (496+69))
  apply (((u'.impI.impI.mp l).mp s).mp r).enlarge _ (by omega)
  have a' := ordDepth a z p
  have b' := ordDepth x y p
  have c' := rowsDepth k h a z
  have d' := rowsDepth k h x y
  simp only [depth,price,K]; omega

private theorem atPair (E : Order.EqEnv Γ) (old : Pf Γ (good k g) d)
    (aj : Pf Γ (adjoin g p h) d) (ord : Pf Γ (ordered a z p) d)
    (row : Pf Γ (rows k h a z) d) (s : Pf Γ (ordered x y t) 24)
    (m : Pf Γ (.mem t h) 24) :
    Pf Γ (rows k h x y) (d+2000) := by
  have split := (atAdjoin aj t).left.ap m
  have left : Pf (HF.Formula.mem t g :: Γ) (rows k h x y) (d+600) := by
    let b := HF.Formula.mem t g
    have fresh : Pf (b :: Γ) b 0 := get List.mem_cons_self
    have ent := entryIntro (Order.extra b s) fresh
    have w := rowsAt (Order.extra b old) ent
    exact pad (rowsMono (Order.extra b (subsetOfAdjoin aj)) w) (by omega)
  have right : Pf (HF.Formula.eq t p :: Γ) (rows k h x y) (d+1600) := by
    let b := HF.Formula.eq t p
    have fresh : Pf (b :: Γ) b 0 := get List.mem_cons_self
    have w := changePair (E.push b) (Order.extra b s) fresh
    exact pad (relabelRows (E.push b) (Order.extra b ord) w (Order.extra b row)) (by omega)
  exact pad (casesOr split (small (rowsDepth ..)) left right) (by omega)

theorem adjoinRows (E : Order.EqEnv Γ) (old : Pf Γ (good k g) d)
    (aj : Pf Γ (adjoin g p h) d) (ord : Pf Γ (ordered a z p) d)
    (row : Pf Γ (rows k h a z) d) (e' : Pf Γ (entry h x y) 0) :
    Pf Γ (rows k h x y) (d+2048) := by
  let P := andF (ordered x.succ y.succ 0) (.mem 0 h.succ)
  have i := Order.added P Γ
  have ent := Hit.mk e' ((entDepth ..).trans (by decide))
  have older := carry i old
  have l := carry i ord
  have r := carry i row
  rw [goodMap] at older
  rw [orderedEq] at l
  rw [rowsMap] at r
  have v := atPair (E.map i) older (mapAdjoin i aj) l r ent.opened.left.pf ent.opened.right.pf
  apply pad (d:=max 0 (d+2000)+48) _ (by omega)
  refine ent.elim (e:=d+2000) ?_ (small (rowsDepth ..))
  rw [rowsMap]
  exact done v

/-- Abstract the two coordinates of an arbitrary graph entry. -/
theorem goodOf (k : Operation) (g : Fin n)
    (rowsAtEntry : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ x y, Pf Δ (entry (f g) x y) 0 → Pf Δ (rows k (f g) x y) d) :
    Pf Γ (good k g) (d+10) := by
  let P := entry g.succ.succ 1 0
  have i : Force.extend (Fin.succ ∘ Fin.succ) Γ
      (P :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)) :=
    fun _ h => by
      rw [← Line.rename_comp]
      exact .tail _ (List.mem_map_of_mem (List.mem_map_of_mem h))
  have v := rowsAtEntry i 1 0 (get List.mem_cons_self)
  have b := small (goodDepth k g)
  rw [good] at b ⊢
  exact (done v).imp.all.all b

/-- Old entries keep their witnesses. The two equations for the new
entry are the only additional row assumptions. -/
theorem adjoinGood (E : Order.EqEnv Γ) (old : Pf Γ (good k g) d)
    (aj : Pf Γ (adjoin g p h) d) (ord : Pf Γ (ordered a z p) d)
    (row : Pf Γ (rows k h a z) d) : Pf Γ (good k h) (d+4096) := by
  apply pad (goodOf (d:=d+2048) k h ?_) (by omega)
  intro m Δ f i x y r
  have older := carry i old
  have l := carry i ord
  have t := carry i row
  rw [goodMap] at older
  rw [orderedEq] at l
  rw [rowsMap] at t
  exact adjoinRows (E.map i) older (mapAdjoin i aj) l t r

end Q5Bounds.Frontend.SetProof.Hierarchy.Compute
end
