import Q5Bounds.Q5.Lower.Frontend.CodeCheckSuccessorFirst

/-! # The second rule for an extended check row

Each old input retains its previous value and the inclusion of all its
tags. The one new input uses a separate proof that its value contributes
all tags to the enlarged output.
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

variable {q u v : Fin n}
open private sameWitness from Q5Bounds.Q5.Lower.Frontend.CodeCheckAdjoinMono

def provided (h b z : Fin n) := ex (andF (entry h.succ b.succ 0) (contributes 0 z.succ))

theorem providedMap (f : Fin n → Fin m) (h b z : Fin n) :
    rename f (provided h b z) = provided (f h) (f b) (f z) := rfl

theorem providedSmall (h b z : Fin n) : depth (provided h b z) ≤ 430 := by
  have l := entDepth h.succ b.succ 0
  have r := contributesDepth 0 z.succ
  rw [provided,depth_ex,depth_and]
  omega

theorem providedIntro (v : Pf Γ (entry h b y) d) (w : Pf Γ (contributes y z) e) :
    Pf Γ (provided h b z) (max d e+36) := by
  have u : Goal Γ (provided h b z) (max d e+36) := by
    refine Goal.witness y ?_
    rw [Line.rename_and,entryEq,contributesMap]
    exact (done v).leftRight (done w)
  exact u (providedSmall ..)

private theorem includeContributions (ay : Pf Γ (adjoin y p z) d)
    (w : Hit Γ (contributes u y) e) : Goal Γ (contributes u z) (max d e+40) := by
  have i := Order.added (tag u.succ 0) Γ
  have r := oldMember (t:=0) (mapAdjoin i ay) w.fresh.start.pf
  exact Goal.raise (done r).imp.all (by omega)

private theorem includeProvided (ay : Pf Γ (adjoin y p z) d)
    (r : Hit Γ (provided h b y) e) : Pf Γ (provided h b z) (max d e+160) := by
  have v : Goal Γ (provided h b z) (max d e+160) := by
    apply Goal.raise (sameWitness (e:=max d 24+64) r ?_) (by omega)
    intro Δ i l
    have t' := includeContributions (u:=0) (mapAdjoin i ay) l.right
    exact Goal.raise ((done l.left.pf).leftRight t') (by omega)
  exact v (providedSmall ..)

private theorem replaceInput (E : Order.EqEnv Γ)
    (eq : Pf Γ (.eq b x) 0) (v : Pf Γ (entry h x y) d) : Pf Γ (entry h b y) (d+512) := by
  have k : ∀ i, Pf Γ (.eq (three h x y i) (three h b y i)) 5 :=
    Fin.cases (pad (E.refl h) (by decide)) (Fin.cases (E.symm eq)
      (Fin.cases (pad (E.refl y) (by decide)) (fun i => i.elim0)))
  have s := E.substitute (entry (0 : Fin 3) 1 2) (by decide +kernel) (three h x y) (three h b y) k
  rw [entryEq,entryEq] at s
  have w : Pf Γ ((entry h x y).imp (entry h b y)) 500 := pad s (by decide +kernel)
  exact pad (ap w v) (by omega)

private theorem secondCase (E : Order.EqEnv Γ) (o : Pf Γ (rows h x y) d)
    (ent : Pf Γ (entry h x y) d) (ax : Pf Γ (adjoin x x a) d)
    (ay : Pf Γ (adjoin y p z) d) (con : Pf Γ (contributes y z) d)
    (m : Pf Γ (.mem b a) 0) : Pf Γ (provided h b z) (d+760) := by
  have split := (atAdjoin ax b).left.ap m
  have l : Pf (.mem b x :: Γ) (provided h b z) (d+200) := by
    have w : Hit Γ ((HF.Formula.mem b x).imp (provided h b y)) (d+26) :=
      (Hit.mk o (rowsDepth ..)).right.atSlot b
    exact pad (includeProvided (Order.extra _ ay) w.start) (by omega)
  have r : Pf (.eq b x :: Γ) (provided h b z) (d+640) := by
    let k := HF.Formula.eq b x
    have w := replaceInput (b:=b) (E.push k) (get List.mem_cons_self) (Order.extra k ent)
    exact pad (providedIntro w (Order.extra k con)) (by omega)
  exact pad (casesOr split (providedSmall ..) l r) (by omega)

theorem successorSecond (E : Order.EqEnv Γ) (o : Pf Γ (rows h x y) d)
    (ent : Pf Γ (entry h x y) d) (ax : Pf Γ (adjoin x x a) d)
    (ay : Pf Γ (adjoin y p z) d) (con : Pf Γ (contributes y z) d) :
    Goal Γ (secondRow h a z) (d+766) := by
  have j := Order.added (.mem 0 a.succ) Γ
  have l := carry j o
  have r := carry j ent
  have w := carry j con
  rw [rowsMap] at l
  rw [entryEq] at r
  rw [contributesMap] at w
  have u := secondCase (b:=0) (E.map j) l r (mapAdjoin j ax) (mapAdjoin j ay) w
    (get List.mem_cons_self)
  exact (done u).imp.all

theorem growRows (E : Order.EqEnv Γ) (o : Pf Γ (rows h x y) d)
    (ent : Pf Γ (entry h x y) d) (ax : Pf Γ (adjoin x x a) d)
    (tp : Pf Γ (tag y p) d) (ay : Pf Γ (adjoin y p z) d)
    (con : Pf Γ (contributes y z) d) : Pf Γ (rows h a z) (d+790) := by
  exact pad ((successorFirst E o ent ax tp ay).leftRight
    (successorSecond E o ent ax ay con) (rowsDepth ..)) (by omega)

end Q5Bounds.Frontend.SetProof.Decide.Graph
end
