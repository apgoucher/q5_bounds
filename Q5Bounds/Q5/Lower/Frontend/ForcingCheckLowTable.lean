import Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowBase

/-! # A set of codes for the least member bounds of checked children -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (regularF inLevelF dep_in)
open Force (Pf K T N checkAt pad get ap carry comp)
open SetArithmetic (rename two three)
open Order.Compose Order.Compose.Joint
open Decide
open Line.Ground (inductionF progressiveF beforeF depth_induction)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {κ L b s u v z d j t x y A C R h g k U : Fin n}

open Q5Bounds.Frontend.SetProof.Order (added)
open private pairMem makePower from Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyTableEdge

structure Table (Γ : List (HF.Formula n)) (R C A d κ : Fin n) : Prop where
  first : Pf Γ (pow κ A) 0
  second : Pf Γ (pow A C) 0
  law : Pf Γ (spec R C d κ) 0

theorem Table.map (a : Table Γ R C A d κ) (i : Force.extend f Γ Δ) :
    Table Δ (f R) (f C) (f A) (f d) (f κ) := by
  have t := carry i a.law
  rw [renSpec] at t
  exact ⟨carry i a.first,carry i a.second,t⟩

private theorem putTest (jd : Pf Γ (.mem j d) 24)
    (ord : Pf Γ (ordered j b z) 0) (ck : Pf Γ (checkAt u j) 512)
    (bk : Pf Γ (.mem b κ) 24) (mi : Pf Γ (minimal u b) 24) :
    Pf Γ (test z d κ) 644 := by
  refine Goal.witness (P:=ex (recordAt z.succ.succ d.succ.succ κ.succ.succ 1 0)) j ?_
    (small (testDepth ..))
  rw [Line.rename_ex,renRecord]
  apply Goal.witness b
  rw [renRecord]
  change Goal Γ (recordAt z d κ j b) 620
  have l : Goal Γ (ex (andF (checkAt 0 j.succ) (minimal 0 b.succ))) 548 := by
    apply Goal.witness u
    rw [Line.rename_and,renMin,renCheck]
    exact (done ck).leftRight (done mi)
  exact (done jd).leftRight ((done ord).leftRight ((done bk).leftRight l))

theorem Table.enter (a : Table Γ R C A d κ) (q : CheckRank.Frame Γ κ L)
    (pair : Order.pairLaw n ∈ Γ) (dk : Pf Γ (.mem d κ) 24)
    (jd : Pf Γ (.mem j d) 24) (ck : Pf Γ (checkAt u j) 512)
    (bk : Pf Γ (.mem b κ) 24) (mi : Pf Γ (minimal u b) 24) :
    Pf Γ (entry R j b) 753 := by
  let P := ordered j.succ b.succ 0
  have i := added P Γ
  have c := a.map i
  have r := carry i ck
  rw [renCheck] at r
  have m := carry i mi
  rw [renMin] at m
  have h : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have k := trans (ordOfReg q.reg) dk jd
  have z := pairMem (q.map i).ground.equality c.first c.second
    (x:=j.succ) (y:=b.succ) (z:=0)
    (Hit.mk (pad h (by decide)) (small (Graph.ordDepth ..))) (carry i k)
    (pad (carry i bk) (by decide))
  have t := putTest (j:=j.succ) (z:=0) (b:=b.succ) (carry i jd) h r (carry i bk) m
  have w := (point c.law 0).right
  have u : Pf _ (.mem 0 R.succ) 669 := (w.ap ((done z).leftRight (done t)
    (by have l := testDepth 0 d.succ κ.succ; simp only [depth_and,depth]; omega))).pf
  have o := Graph.entryIntro (x:=j.succ) (y:=b.succ) (t:=0) h u
  exact (Order.makePairs pair j b).exE (q:=entry R j b) (e:=705) o
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)

theorem separate (law : Order.closed n (PathSeparate.sepF tableP) ∈ Γ) (C d κ : Fin n) :
    Pf Γ (ex (spec 0 C.succ d.succ κ.succ)) 6 := by
  have a := PathSeparate.reopen tableP (by decide)
    ((testDepth 0 1 (2 : Fin 3)).trans (by decide)) C (two d κ) law
  simp only [PathSeparate.schema,Line.rename_ex,Line.rename_and,rename,Line.rename_comp] at a
  have e : (Fin.cases 0 (Fin.succ ∘ Fin.cases 0
      (Fin.succ ∘ Fin.cases C (two d κ))) : Fin 5 → Fin (n+2)) ∘
      PathSeparate.indices 2 = three 0 d.succ.succ κ.succ.succ :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))
  rw [e,tableP,renTest] at a
  exact a

theorem withTable (pw : Order.closed n powerLaw ∈ Γ)
    (sep : Order.closed n (PathSeparate.sepF tableP) ∈ Γ) (d κ : Fin n)
    {X : HF.Formula n} (sm : depth X ≤ 430)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ R C A, Table Δ R C A (f d) (f κ) → Pf Δ (rename f X) e) :
    Pf Γ X (max 6 e+144) := by
  let P := pow κ.succ 0
  let B := pow (1 : Fin (n+2)) 0
  let D := spec (0 : Fin (n+3)) 1 d.succ.succ.succ κ.succ.succ.succ
  let Γ₁ := P :: Γ.map (rename Fin.succ)
  let Γ₂ := B :: Γ₁.map (rename Fin.succ)
  let Γ₃ := D :: Γ₂.map (rename Fin.succ)
  have i := added P Γ
  have j := added B Γ₁
  have l := added D Γ₂
  have m : Pf Γ₁ P 0 := get List.mem_cons_self
  have r : Pf Γ₂ B 0 := get List.mem_cons_self
  have t : Table Γ₃ 0 1 2 d.succ.succ.succ κ.succ.succ.succ :=
    ⟨carry (comp j l) m,carry l r,get List.mem_cons_self⟩
  have b := go (comp (comp i j) l) 0 1 2 t
  have r₀ := makePower pw κ
  have r₁ := makePower (DecoderArithmetic.Values.closedMap i pw) 0
  have r₂ := separate (DecoderArithmetic.Values.closedMap (comp i j) sep) 0 d.succ.succ κ.succ.succ
  have s₁ : depth (rename Fin.succ X) ≤ 430 := (depth_rename ..).le.trans sm
  have s₂ : depth (rename Fin.succ (rename Fin.succ X)) ≤ 430 := (depth_rename ..).le.trans s₁
  have s₃ : depth (ex D) ≤ 430 := by
    have h := specDepth (0 : Fin (n+3)) 1 d.succ.succ.succ κ.succ.succ.succ
    rw [depth_ex]
    unfold D
    omega
  have z : Pf Γ₃ (rename Fin.succ (rename Fin.succ (rename Fin.succ X))) e := by
    rw [Line.rename_comp,Line.rename_comp]
    exact b
  have y : Pf Γ₂ (rename Fin.succ (rename Fin.succ X)) (max 6 e+48) :=
    r₂.exE z (Order.room s₃) (Order.room s₂)
  have x : Pf Γ₁ (rename Fin.succ X) (max 2 (max 6 e+48)+48) :=
    r₁.exE y (of_decide_eq_true rfl) (Order.room s₁)
  exact pad (r₀.exE x (of_decide_eq_true rfl) (Order.room sm)) (by omega)

end Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow
end
