import Q5Bounds.Q5.Lower.Frontend.CodeCheckAdjoinBase

/-! # Decoding the new pair in a check graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K ap get pad carry comp)
open Order.Compose (Hit Goal done sub)
open private Line.rename_comp Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {g h p t a b x y z : Fin n}

theorem relabelRows (E : Order.EqEnv Γ)
    (l : Pf Γ (ordered a z p) d) (s : Pf Γ (ordered x y p) e)
    (r : Pf Γ (rows h a z) j) :
    Pf Γ (rows h x y) (max d (max e j)+1200) := by
  let D := ordered x y p :: ordered a z p :: Γ
  have E' : Order.EqEnv D := (E.push (ordered a z p)).push (ordered x y p)
  obtain ⟨ax,zy⟩ := E'.injective (x:=a) (y:=z) (u:=x) (v:=y) (w:=p)
    (.tail _ List.mem_cons_self) List.mem_cons_self
  have k : ∀ i, Pf D (.eq (three h a z i) (three h x y i)) 496 :=
    Fin.cases (pad (E'.refl h) (by decide))
      (Fin.cases ax (Fin.cases zy (fun i => i.elim0)))
  have cost : depth (rows (0 : Fin 3) 1 2) ≤ 44 := by decide +kernel
  have u := E'.substitute (rows (0 : Fin 3) 1 2) (cost.trans (by decide))
    (three h a z) (three h x y) k
  rw [rowsMap,rowsMap] at u
  have u' : Pf D ((rows h a z).imp (rows h x y)) 1093 :=
    pad u (Nat.add_le_add_left (Nat.mul_le_mul_left 12 cost) (496+69))
  apply (((u'.impI.impI.mp l).mp s).mp r).enlarge _ (by omega)
  have a' := ordDepth a z p
  have b' := ordDepth x y p
  have c' := rowsDepth h a z
  have d' := rowsDepth h x y
  simp only [depth,price,K]; omega

theorem changePair (E : Order.EqEnv Γ)
    (s : Pf Γ (ordered x y t) 24) (eq : Pf Γ (.eq t p) 0) :
    Pf Γ (ordered x y p) 400 := by
  have k : ∀ i, Pf Γ (.eq (three x y t i) (three x y p i)) 2 :=
    Fin.cases (E.refl x) (Fin.cases (E.refl y)
      (Fin.cases (pad eq (by decide)) (fun i => i.elim0)))
  have u := E.substitute (ordered (0 : Fin 3) 1 2) (by decide +kernel)
    (three x y t) (three x y p) k
  rw [orderedEq,orderedEq] at u
  exact pad (ap u s) (by decide +kernel)

private theorem atPair (E : Order.EqEnv Γ) (old : Pf Γ (good g) d)
    (aj : Pf Γ (adjoin g p h) d) (ord : Pf Γ (ordered a z p) d)
    (row : Pf Γ (rows h a z) d) (s : Pf Γ (ordered x y t) 24)
    (m : Pf Γ (.mem t h) 24) :
    Pf Γ (rows h x y) (d+2000) := by
  have split := (atAdjoin aj t).left.ap m
  have left : Pf (HF.Formula.mem t g :: Γ) (rows h x y) (d+600) := by
    let b := HF.Formula.mem t g
    have fresh : Pf (b :: Γ) b 0 := get List.mem_cons_self
    have ent := entryIntro (Order.extra b s) fresh
    have w := rowsAt (Order.extra b old) ent
    exact pad (rowsMono (Order.extra b (subsetOfAdjoin aj)) w) (by omega)
  have right : Pf (HF.Formula.eq t p :: Γ) (rows h x y) (d+1600) := by
    let b := HF.Formula.eq t p
    have fresh : Pf (b :: Γ) b 0 := get List.mem_cons_self
    have w := changePair (E.push b) (Order.extra b s) fresh
    exact pad (relabelRows (E.push b) (Order.extra b ord) w (Order.extra b row)) (by omega)
  exact pad (casesOr split (rowsDepth ..) left right) (by omega)

theorem adjoinRows (E : Order.EqEnv Γ) (old : Pf Γ (good g) d)
    (aj : Pf Γ (adjoin g p h) d) (ord : Pf Γ (ordered a z p) d)
    (row : Pf Γ (rows h a z) d) (e' : Pf Γ (entry h x y) 0) :
    Pf Γ (rows h x y) (d+2048) := by
  let P := andF (ordered x.succ y.succ 0) (.mem 0 h.succ)
  have i := Order.added P Γ
  have ent := Hit.mk e' ((entDepth ..).trans (by decide))
  have k := carry i old
  have l := carry i ord
  have r := carry i row
  rw [goodMap] at k
  rw [orderedEq] at l
  rw [rowsMap] at r
  have v := atPair (E.map i) k (mapAdjoin i aj) l r ent.opened.left.pf ent.opened.right.pf
  apply pad (d:=max 0 (d+2000)+48) _ (by omega)
  refine ent.elim (e:=d+2000) ?_ (rowsDepth ..)
  rw [rowsMap]
  exact done v

/-- Abstract the two coordinates of an arbitrary graph entry. -/
theorem goodOf (g : Fin n)
    (rowsAtEntry : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ x y, Pf Δ (entry (f g) x y) 0 → Pf Δ (rows (f g) x y) d) :
    Pf Γ (good g) (d+10) := by
  let P := entry g.succ.succ 1 0
  have i : Force.extend (Fin.succ ∘ Fin.succ) Γ
      (P :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)) :=
    fun _ h => by
      rw [← Line.rename_comp]
      exact .tail _ (List.mem_map_of_mem (List.mem_map_of_mem h))
  have v := rowsAtEntry i 1 0 (get List.mem_cons_self)
  have b := goodDepth g
  rw [goodEq] at b ⊢
  exact (done v).imp.all.all b

/-- Old entries keep their witnesses. The two equations for the new
entry are the only additional row assumptions. -/
theorem adjoinGood (E : Order.EqEnv Γ) (old : Pf Γ (good g) d)
    (aj : Pf Γ (adjoin g p h) d) (ord : Pf Γ (ordered a z p) d)
    (row : Pf Γ (rows h a z) d) : Pf Γ (good h) (d+4096) := by
  apply pad (goodOf (d:=d+2048) h ?_) (by omega)
  intro m Δ f i x y r
  have k := carry i old
  have l := carry i ord
  have t := carry i row
  rw [goodMap] at k
  rw [orderedEq] at l
  rw [rowsMap] at t
  exact adjoinRows (E.map i) k (mapAdjoin i aj) l t r

theorem checkOfGood (k : Pf Γ (good h) d) (m : Pf Γ (entry h a z) e) :
    Pf Γ (Force.checkAt z a) (max d e + 36) := by
  have b := checkDepth z a
  rw [checkEq] at b ⊢
  refine Goal.witness h ?_ b
  rw [Line.rename_and,goodMap,entryEq]
  exact (done k).leftRight (done m)

theorem adjoinCheck (E : Order.EqEnv Γ) (old : Pf Γ (good g) d)
    (aj : Pf Γ (adjoin g p h) d) (ord : Pf Γ (ordered a z p) d)
    (row : Pf Γ (rows h a z) d) : Pf Γ (Force.checkAt z a) (d+4132) := by
  exact pad (checkOfGood (adjoinGood E old aj ord row) (adjoinEntry E aj ord)) (by omega)

end Q5Bounds.Frontend.SetProof.Decide.Graph
end
