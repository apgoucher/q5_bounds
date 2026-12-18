import Q5Bounds.Q5.Lower.Frontend.CodeDecoderExchangeSetup

/-! # A common sum after exchanging the two right summands

Fix only the initial summand t. The test at i quantifies over x
and a proposed value v of t+x. The two witnesses are the value u
of t+i and a common result z of u+x and v+i.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.Interchange
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_plus Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.plusDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
open AddSeed
open Values (Data carry closedMap bind room fit num succMap)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p : HF.Formula n}
    {x y z w a b i j t u v r s : Fin n}
open private Unpair.twoOpen Unpair.underTwo from Q5Bounds.Q5.Lower.Frontend.CodeDecoderNext

def rows (t i x v u z : Fin n) :=
  andF (plus t i u) (andF (plus u x z) (plus v i z))

def common (t i x v : Fin n) :=
  ex (ex (rows t.succ.succ i.succ.succ x.succ.succ v.succ.succ 1 0))

def point (t i : Fin n) : HF.Formula n :=
  .all (.all (.imp (plus t.succ.succ 1 0) (common t.succ.succ i.succ.succ 1 0)))

abbrev Ind (Γ : List (HF.Formula n)) :=
  Order.closed n (Values.sep (point 1 0)) ∈ Γ

theorem commonDepth (t i x v : Fin n) : depth (common t i x v) = 89 := by
  simp only [common,rows,depth_ex,depth_and,Unpair.plusDepth]
  rfl

theorem pointDepth (t i : Fin n) : depth (point t i) = 92 := by
  simp only [point,depth,commonDepth,Unpair.plusDepth]
  rfl

theorem small : depth (point (1 : Fin 2) 0) ≤ 1000 := by rw [pointDepth]; decide

theorem commonMap (f : Fin n → Fin m) (t i x v : Fin n) :
    rename f (common t i x v) = common (f t) (f i) (f x) (f v) := by
  simp only [common,rows,Line.rename_ex,Line.rename_and,Line.rename_plus]
  rfl

theorem pointMap (f : Fin n → Fin m) (t i : Fin n) :
    rename f (point t i) = point (f t) (f i) := by
  simp only [point,rename,Line.rename_plus,commonMap]
  rfl

theorem testAt (t i : Fin n) : Values.test (point 1 0) t i = point t i := by
  rw [Values.test,pointMap]
  rfl

theorem emit (l : Pf Γ (plus t i u) d) (a : Pf Γ (plus u x z) d)
    (r : Pf Γ (plus v i z) d) : Pf Γ (common t i x v) (d+72) := by
  have h : Build Γ (common t i x v) K (d+72) := by
    refine Build.two (P:=rows t.succ.succ i.succ.succ x.succ.succ v.succ.succ 1 0)
      (d:=d+48) u z ?_
    simp only [rows,Line.rename_and,Line.rename_plus]
    exact fun h => ((done l).and ((done a).and (done r)) h).enlarge le_rfl (by omega)
  exact h (fit (by rw [commonDepth]; decide))

theorem takeSums (h : Pf Γ (common t i x v) d) (sm : depth p ≤ 200)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {u z : Fin m}, Pf Δ (plus (f t) (f i) u) 48 →
        Pf Δ (plus u (f x) z) 48 → Pf Δ (plus (f v) (f i) z) 48 → Pf Δ (rename f p) e) :
    Pf Γ p (max d (max 0 e+48)+48) := by
  let r := rows t.succ.succ i.succ.succ x.succ.succ v.succ.succ 1 0
  let Θ := ex r :: Γ.map (rename Fin.succ)
  have j := Unpair.underTwo Γ r
  have u : Pf (Unpair.twoOpen Γ r) r 0 := get List.mem_cons_self
  have a : price r ≤ K := by simp only [r,rows,price,depth_and,Unpair.plusDepth]; decide
  have b := u.right a
  have c : price (andF (plus (1 : Fin (n+2)) x.succ.succ 0)
      (plus v.succ.succ i.succ.succ 0)) ≤ K := by
    simp only [price,depth_and,Unpair.plusDepth]; decide
  have l := use j (u:=1) (z:=0) (pad (u.left a) (by decide)) (b.left c) (b.right c)
  have w : Pf Θ (ex r) 0 := get List.mem_cons_self
  have f := w.exE (q:=rename Fin.succ p) (e:=e) (by rw [Line.rename_comp]; exact l)
    (room (by simp only [r,rows,depth_ex,depth_and,Unpair.plusDepth]; decide))
    (room (by rw [depth_rename]; omega))
  exact h.exE (p:=ex r) f (room (by change depth (common t i x v) ≤ 4000; rw [commonDepth]; decide)) (room (sm.trans (by decide)))

theorem atValue (h : Pf Γ (point t i) d) (a : Pf Γ (plus t x v) e) :
    Pf Γ (common t i x v) (max (d+4) e+1) := by
  have g := (h.allE x).enlarge (max_le le_rfl (fit (by simp only [depth,commonDepth,Unpair.plusDepth]; decide))) le_rfl
  simp only [rename,Line.rename_plus,commonMap] at g
  have k := (g.allE v).enlarge (max_le le_rfl
    (fit (by simp only [depth,Unpair.plusDepth,commonDepth]; decide))) le_rfl
  rw [rename,Line.rename_plus,commonMap] at k
  exact ap k a

def branch (Γ : List (HF.Formula n)) (t : Fin n) :=
  plus t.succ.succ 1 0 :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)

theorem into (Γ : List (HF.Formula n)) (t : Fin n) :
    Force.extend (Fin.succ ∘ Fin.succ) Γ (branch Γ t) := by
  intro u h
  rw [← Line.rename_comp]
  exact .tail _ (List.mem_map_of_mem (List.mem_map_of_mem h))

theorem close (a : Pf (branch Γ t) (common t.succ.succ i.succ.succ 1 0) d) :
    Pf Γ (point t i) (d+10) := by
  unfold branch at a
  apply a.impI.allI.allI.enlarge _ le_rfl
  simp only [price,depth,Unpair.plusDepth,commonDepth]
  decide
theorem indexNumber (h : Pf Γ (plus t i u) 48) : Pf Γ (number i) 512 := by
  have l : Pf Γ (AddAdvance.graph t i u) 48 := h
  have g := l.right (show price (plus t i u) ≤ K by rw [price,Unpair.plusDepth]; decide)
  exact pad (g.left (by
    simp only [price,depth_and,AddAdvance.numDepth,AddAdvance.runDepth]; decide)) (by decide)

private theorem changeEnds (E : Env Γ) (l : Pf Γ (.eq r u) 22002)
    (a : Pf Γ (.eq s w) 22002) (g : Pf Γ (plus r b s) 1320) :
    Pf Γ (plus u b w) 24000 := by
  have h : AddAdvance.Agree Γ (three r b s) (three u b w) 23000 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨pad l (by decide),pad (E.symm l) (by decide)⟩
    · exact ⟨pad (E.refl b) (by decide),pad (E.refl b) (by decide)⟩
    exact ⟨pad a (by decide),pad (E.symm a) (by decide)⟩
  have c := AddAdvance.congrFull E (plus 0 1 2) (by rw [Unpair.plusDepth]; decide)
    _ _ h (by decide)
  rw [Line.rename_plus,Line.rename_plus,Unpair.plusDepth] at c
  exact pad (ap c g) (by decide)

private theorem align (A : Data Γ) (C : LeftProof.Compare Γ)
    (sx : Pf Γ (successor x b) 24) (si : Pf Γ (successor i j) 24)
    (a : Pf Γ (plus t i u) 48) (k : Pf Γ (plus v j w) 24)
    (l : Pf Γ (plus t i r) 48) (m : Pf Γ (plus r x z) 48)
    (p : Pf Γ (plus v i z) 48) : Pf Γ (plus u b w) 24048 := by
  have e := LeftProof.sameAdd A C (pad l (by decide)) a
  apply Values.pickSucc (e:=24000) A (pad (plusNumber m) (by decide))
    (by rw [Unpair.plusDepth]; decide)
  intro n Δ f h s _ ss
  rw [Line.rename_plus]
  have l' := advanceSum (A.map h) (pad (plusMap h m) (by decide)) (succMap h sx) ss
  have r' := advanceSum (A.map h) (pad (plusMap h p) (by decide)) (succMap h si) ss
  have e' := LeftProof.sameAdd (A.map h) (closedMap h C) (pad r' (by decide))
    (pad (plusMap h k) (by decide))
  exact changeEnds (A.map h).basis.env (carry h e) e' l'

theorem finish (A : Data Γ) (C : LeftProof.Compare Γ)
    (f : Pf Γ (point t i) 27066)
    (sx : Pf Γ (successor x b) 24) (si : Pf Γ (successor i j) 24)
    (a : Pf Γ (plus t i u) 48) (h : Pf Γ (plus t x v) 24) (k : Pf Γ (plus v j w) 24) :
    Pf Γ (plus u b w) 27119 := by
  refine pad (takeSums (p:=plus u b w) (e:=24048) (atValue f h)
    (by rw [Unpair.plusDepth]; decide) ?_) (by decide)
  intro n Δ g e r z l m p
  rw [Line.rename_plus]
  exact align (A.map e) (closedMap e C) (succMap e sx) (succMap e si)
    (plusMap e a) (plusMap e k) l m p

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.Interchange
end
