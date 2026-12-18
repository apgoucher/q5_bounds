import Q5Bounds.Q5.Lower.Frontend.CodeCheckAdjoin
import Q5Bounds.Q5.Lower.Frontend.CodeCheckAgreeRows

/-! # The first rule for an extended check row

Keep the previous explanation of each old output. For the new output,
the old input and its checked value witness the two existential quantifiers.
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

theorem valueMap (f : Fin n → Fin m) (g b t : Fin n) :
    rename f (value g b t) = value (f g) (f b) (f t) := rfl

private theorem reasonSmall (g a t : Fin n) : depth (reason g a t) ≤ 430 := by
  have e := depth_rename (three g a t) (reason 0 1 2)
  rw [reasonMap] at e
  exact e.le.trans (by decide +kernel)

theorem reasonIntro (m : Pf Γ (.mem x a) d) (r : Pf Γ (entry h x y) e)
    (w : Pf Γ (tag y t) j) : Pf Γ (reason h a t) (max d (max e j+36)+36) := by
  have u : Goal Γ (value h x t) (max e j+36) := by
    refine Goal.witness y ?_
    rw [Line.rename_and,entryEq,tagMap]
    exact (done r).leftRight (done w)
  have k : Goal Γ (reason h a t) (max d (max e j+36)+36) := by
    refine Goal.witness x ?_
    rw [Line.rename_and,valueMap]
    exact (done m).leftRight u
  exact k (reasonSmall ..)

private theorem replaceTagCode (E : Order.EqEnv Γ)
    (eq : Pf Γ (.eq t p) 0) (v : Pf Γ (tag y p) d) : Pf Γ (tag y t) (d+512) := by
  have k : ∀ i, Pf Γ (.eq (two y p i) (two y t i)) 5 :=
    Fin.cases (pad (E.refl y) (by decide)) (Fin.cases (E.symm eq) (fun i => i.elim0))
  have s := E.substitute (tag (0 : Fin 2) 1) (by decide +kernel) (two y p) (two y t) k
  rw [tagMap,tagMap] at s
  have w : Pf Γ ((tag y p).imp (tag y t)) 500 := pad s (by decide +kernel)
  exact pad (ap w v) (by omega)

private theorem includeReason (u : Pf Γ (adjoin x x a) d)
    (r : Hit Γ (reason h x t) e) : Pf Γ (reason h a t) (max d e+160) := by
  have v : Goal Γ (reason h a t) (max d e+160) := by
    apply Goal.raise (sameWitness (e:=max d 24+51) r ?_) (by omega)
    intro Δ i l
    have t' := oldMember (t:=0) (mapAdjoin i u) l.left.pf
    exact Goal.raise ((done t').leftRight (done l.right.pf)) (by omega)
  exact v (reasonSmall ..)

private theorem firstCase (E : Order.EqEnv Γ) (o : Pf Γ (rows h x y) d)
    (ent : Pf Γ (entry h x y) d) (ax : Pf Γ (adjoin x x a) d)
    (tp : Pf Γ (tag y p) d) (ay : Pf Γ (adjoin y p z) d)
    (m : Pf Γ (.mem t z) 0) : Pf Γ (reason h a t) (d+760) := by
  have split := (atAdjoin ay t).left.ap m
  have l : Pf (.mem t y :: Γ) (reason h a t) (d+200) := by
    have b := (Hit.mk o (rowsDepth ..)).left.atSlot t
    rw [rename,rename,reasonMap] at b
    exact pad (includeReason (Order.extra _ ax) b.start) (by omega)
  have r : Pf (.eq t p :: Γ) (reason h a t) (d+640) := by
    let b := HF.Formula.eq t p
    have w := replaceTagCode (t:=t) (E.push b) (get List.mem_cons_self) (Order.extra b tp)
    exact pad (reasonIntro (Order.extra b (newMember E ax)) (Order.extra b ent) w) (by omega)
  exact pad (casesOr split (reasonSmall ..) l r) (by omega)

theorem successorFirst (E : Order.EqEnv Γ) (o : Pf Γ (rows h x y) d)
    (ent : Pf Γ (entry h x y) d) (ax : Pf Γ (adjoin x x a) d)
    (tp : Pf Γ (tag y p) d) (ay : Pf Γ (adjoin y p z) d) :
    Goal Γ (firstRow h a z) (d+766) := by
  have i := Order.added (.mem 0 z.succ) Γ
  have l := carry i o
  have r := carry i ent
  have w := carry i tp
  rw [rowsMap] at l
  rw [entryEq] at r
  rw [tagMap] at w
  have b := firstCase (t:=0) (E.map i) l r (mapAdjoin i ax) w (mapAdjoin i ay)
    (get List.mem_cons_self)
  exact (done b).imp.all

end Q5Bounds.Frontend.SetProof.Decide.Graph
end
