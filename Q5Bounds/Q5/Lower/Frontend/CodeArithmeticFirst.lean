import Q5Bounds.Q5.Lower.Frontend.CodeArithmeticAgreement
import Q5Bounds.Q5.Lower.Frontend.CodeAddAdvanceSubst
import Q5Bounds.Q5.Lower.Frontend.CodeSearchFixedPure

/-! # Agreement at the empty index

Move each record's initial entry to an arbitrary empty index by
extensionality. The two initial values both equal the first operand
for addition and are both empty for multiplication. Functionality
then compares all entries at this index, independently in each graph.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Iteration
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open GroundMatrix.Terms.Addition (cap)
open AddSeed
open AddAdvance (Agree)
open Search.Reflection.NumberLaws.Pure (Basis)
open private Search.Reflection.NumberLaws.Pure.emptyEq
  from Q5Bounds.Q5.Lower.Frontend.CodeSearchFixedPure
variable {n d e : Nat} {Γ : List (HF.Formula n)} {g h i j u v x : Fin n}

private theorem atKey (f : Pf Γ (functional g) 120) (i u v : Fin n) :
    Pf Γ ((entry g i u).imp ((entry g i v).imp (.eq u v))) 126 := by
  apply (((f.allE i).allE u).allE v).enlarge _ le_rfl
  simp only [price,depth_rename,depth,entryDepth,K,cap]
  exact of_decide_eq_true rfl

theorem congrFull {m : Nat} (E : Basis Γ) (P : HF.Formula m) (small : depth P ≤ 1024)
    (ρ τ : Fin m → Fin n) (h : Agree Γ ρ τ d) (pos : 2 ≤ d) :
    Pf Γ ((rename ρ P).imp (rename τ P)) (d+64+12*depth P) :=
  Order.AtRank.congr E.eq P (by unfold K cap; omega) ρ τ h pos

/-- Transport just the index of an entry, keeping the graph and value fixed. -/
theorem moveKey (E : Basis Γ) (k : Pf Γ (.eq i j) d) (m : Pf Γ (entry g i u) e) :
    Pf Γ (entry g j u) (max (d+357) e + 1) := by
  have a : Agree Γ (three g i u) (three g j u) (d+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun t => t.elim0)))
    · exact ⟨pad (Order.AtRank.refl (k:=K) (by decide) E.eq g) (by omega),pad (Order.AtRank.refl (k:=K) (by decide) E.eq g) (by omega)⟩
    · exact ⟨pad k (by omega),Order.AtRank.symm (by decide) E.eq k⟩
    · exact ⟨pad (Order.AtRank.refl (k:=K) (by decide) E.eq u) (by omega),pad (Order.AtRank.refl (k:=K) (by decide) E.eq u) (by omega)⟩
  have s := congrFull E (entry (0 : Fin 3) 1 2) (by rw [entryDepth]; decide)
    _ _ a (by omega)
  rw [entryDepth] at s
  have t : Pf Γ ((entry g i u).imp (entry g j u)) (d+357) := s
  exact ap t m

/-- Two agreeing witnesses at a key suffice for comparison at that key. -/
theorem compareEntries (E : Basis Γ) (fg : Pf Γ (functional g) 120)
    (fh : Pf Γ (functional h) 120) (l : Pf Γ (entry g i u) d)
    (r : Pf Γ (entry h i v) d) (p : Pf Γ (.eq u v) d) :
    Pf Γ (compareAt g h i) (max d 128 + 32) := by
  let a := entry g.succ.succ i.succ.succ 1
  let b := entry h.succ.succ i.succ.succ 0
  let Δ := b :: a :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have B : Basis Δ := (E.fresh.fresh.push a).push b
  have f : Pf Δ (functional g.succ.succ) 120 :=
    extra b (extra a ((fg.subst Fin.succ).subst Fin.succ))
  have t : Pf Δ (functional h.succ.succ) 120 :=
    extra b (extra a ((fh.subst Fin.succ).subst Fin.succ))
  have w : Pf Δ (.eq u.succ.succ v.succ.succ) d :=
    extra b (extra a ((p.subst Fin.succ).subst Fin.succ))
  have l' : Pf Δ (entry g.succ.succ i.succ.succ u.succ.succ) d :=
    extra b (extra a ((l.subst Fin.succ).subst Fin.succ))
  have r' : Pf Δ (entry h.succ.succ i.succ.succ v.succ.succ) d :=
    extra b (extra a ((r.subst Fin.succ).subst Fin.succ))
  have x : Pf Δ a 0 := get (.tail _ List.mem_cons_self)
  have y : Pf Δ b 0 := get List.mem_cons_self
  have left := ap (ap (atKey f i.succ.succ 1 u.succ.succ) x) l'
  have right := ap (ap (atKey t i.succ.succ v.succ.succ 0) r') y
  have z := Order.AtRank.trans (by decide) B.eq (Order.AtRank.trans (by decide) B.eq left w) right
  apply z.impI.impI.allI.allI.enlarge
  · simp only [a,b,price,depth,entryDepth,K,cap]
    exact of_decide_eq_true rfl
  · omega

theorem firstOfEqual (E : Basis Γ) (y : Fin n)
    (a : Pf Γ (empty i) 24) (l : Pf Γ (entry g i u) 72) (fg : Pf Γ (functional g) 120)
    (b : Pf Γ (empty j) 24) (r : Pf Γ (entry h j v) 72) (fh : Pf Γ (functional h) 120)
    (p : Pf Γ (.eq u v) 350) : Pf Γ (first y g h) 760 := by
  let z := empty (0 : Fin (n+1))
  let Δ := z :: Γ.map (rename Fin.succ)
  have B : Basis Δ := E.fresh.push z
  have t : Pf Δ z 24 := get List.mem_cons_self
  have k : Pf Δ (.eq i.succ 0) 340 := Search.Reflection.NumberLaws.Pure.emptyEq B (AddSeed.raise z a) t
  have m : Pf Δ (.eq j.succ 0) 340 := Search.Reflection.NumberLaws.Pure.emptyEq B (AddSeed.raise z b) t
  have l' : Pf Δ (entry g.succ 0 u.succ) 698 :=
    moveKey (g:=g.succ) (u:=u.succ) B k (AddSeed.raise z l)
  have r' : Pf Δ (entry h.succ 0 v.succ) 698 :=
    moveKey (g:=h.succ) (u:=v.succ) B m (AddSeed.raise z r)
  have w : Pf Δ (.eq u.succ v.succ) 698 := pad (AddSeed.raise z p) (by decide)
  have q := compareEntries (g:=g.succ) (h:=h.succ) B (AddSeed.raise z fg) (AddSeed.raise z fh)
    l' r' w
  apply (extra (inside 0 y.succ) q).impI.impI.allI.enlarge
  · simp only [z,inside,compareAt,empty,price,depth,entryDepth,K,cap]
    exact of_decide_eq_true rfl
  · decide

theorem addFirst (E : Basis Γ) (y : Fin n)
    (a : Pf Γ (empty i) 24) (s : Pf Γ (.eq x u) 48)
    (l : Pf Γ (entry g i u) 72) (fg : Pf Γ (functional g) 120)
    (b : Pf Γ (empty j) 24) (t : Pf Γ (.eq x v) 48)
    (r : Pf Γ (entry h j v) 72) (fh : Pf Γ (functional h) 120) :
    Pf Γ (first y g h) 760 :=
  firstOfEqual E y a l fg b r fh (pad (Order.AtRank.trans (by decide) E.eq (Order.AtRank.symm (by decide) E.eq s) t) (by decide))

theorem mulFirst (E : Basis Γ) (y : Fin n)
    (a : Pf Γ (empty i) 24) (s : Pf Γ (empty u) 48)
    (l : Pf Γ (entry g i u) 72) (fg : Pf Γ (functional g) 120)
    (b : Pf Γ (empty j) 24) (t : Pf Γ (empty v) 48)
    (r : Pf Γ (entry h j v) 72) (fh : Pf Γ (functional h) 120) :
    Pf Γ (first y g h) 760 := by
  have w : Pf (empty v :: empty u :: Γ) (.eq u v) 340 :=
    Search.Reflection.NumberLaws.Pure.emptyEq ((E.push (empty u)).push (empty v))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have z : Pf Γ (.eq u v) 350 :=
    (s.cut ((extra (empty u) t).cut w)).enlarge (of_decide_eq_true rfl) (by decide)
  exact firstOfEqual E y a l fg b r fh z

end Q5Bounds.Frontend.SetProof.Iteration
end
