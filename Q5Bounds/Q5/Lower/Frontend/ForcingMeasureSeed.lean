import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRules

/-! # The finite trace tests for a seed measure

Only the first formula mentions M. The remaining premises concern
the trace, its range and the three indicated Separation instances.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Superhuge (subset both notF)
open SetArithmetic (rename three)
open GraphKit (depth depth_ex depth_and depth_rename)
open CodeInduction
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m : Nat}

inductive Slice where
  | meet
  | complement
  | cone

def hitF : HF.Formula 3 := ex (andF (entry 1 3 0) (.mem 2 0))
def pointF : HF.Formula 3 := ex (andF (entry 1 3 0) (.mem 0 2))
def hit (J s a : Fin n) := rename (three J s a) hitF
def point (J s a : Fin n) := rename (three J s a) pointF
def inhabited (a : Fin n) : HF.Formula n := ex (.mem 0 a.succ)

def literal (z : Slice) (x b : Fin n) : HF.Formula n :=
  match z with
  | .meet => .mem x b
  | .complement => notF (.mem x b)
  | .cone => .mem b x

def value (z : Slice) (J s b : Fin n) : HF.Formula n :=
  match z with
  | .meet => hit J s b
  | .complement => notF (hit J s b)
  | .cone => point J s b

def allowed (z : Slice) (D l b : Fin n) : HF.Formula n :=
  match z with
  | .meet | .complement => subset b D
  | .cone => .mem b l

def every (z : Slice) (c b : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 c.succ) (literal z 0 b.succ))

def equation (z : Slice) (c a b : Fin n) : HF.Formula n :=
  .all (both (.mem 0 c.succ) (andF (.mem 0 a.succ) (literal z 0 b.succ)))

def receipt (z : Slice) (J s a b c : Fin n) : HF.Formula n :=
  andF (equation z c a b) (.imp (hit J s a) (.imp (value z J s b) (hit J s c)))

def slice (z : Slice) (D J s l : Fin n) : HF.Formula n :=
  .all (.all (.imp (subset 1 D.succ.succ) (.imp (allowed z D.succ.succ l.succ.succ 0)
    (ex (receipt z J.succ.succ.succ s.succ.succ.succ 2 1 0)))))

def defines (M D J s : Fin n) : HF.Formula n :=
  .all (both (.mem 0 M.succ) (andF (subset 0 D.succ) (hit J.succ s.succ 0)))

def reflects (D J s : Fin n) : HF.Formula n :=
  .all (.imp (subset 0 D.succ) (.imp (hit J.succ s.succ 0) (inhabited 0)))

def monotone (D J s : Fin n) : HF.Formula n :=
  .all (.all (.imp (subset 1 D.succ.succ) (.imp (subset 0 D.succ.succ)
    (.imp (subset 1 0) (.imp (hit J.succ.succ s.succ.succ 1) (hit J.succ.succ s.succ.succ 0))))))

def enumerates (J s l : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 l.succ) (point J.succ s.succ 0))

def laws (M D J s l : Fin n) :=
  [defines M D J s, hit J s D, reflects D J s, monotone D J s, enumerates J s l,
    slice .meet D J s l, slice .complement D J s l, slice .cone D J s l]

theorem mapHit (f : Fin n → Fin m) (J s a : Fin n) :
    rename f (hit J s a) = hit (f J) (f s) (f a) := by
  rw [hit,Line.rename_comp,SetArithmetic.three_map]; rfl
theorem mapPoint (f : Fin n → Fin m) (J s a : Fin n) :
    rename f (point J s a) = point (f J) (f s) (f a) := by
  rw [point,Line.rename_comp,SetArithmetic.three_map]; rfl
theorem mapSub (f : Fin n → Fin m) (a b : Fin n) :
    rename f (subset a b) = subset (f a) (f b) := rfl
theorem mapLiteral (z : Slice) (f : Fin n → Fin m) (a b : Fin n) :
    rename f (literal z a b) = literal z (f a) (f b) := by cases z <;> rfl
theorem mapAllowed (z : Slice) (f : Fin n → Fin m) (D l b : Fin n) :
    rename f (allowed z D l b) = allowed z (f D) (f l) (f b) := by cases z <;> rfl
theorem mapValue (z : Slice) (f : Fin n → Fin m) (J s a : Fin n) :
    rename f (value z J s a) = value z (f J) (f s) (f a) := by
  cases z with
  | meet => exact mapHit ..
  | cone => exact mapPoint ..
  | complement => exact congrArg (fun p => notF p) (mapHit f J s a)

theorem mapReceipt (z : Slice) (f : Fin n → Fin m) (J s a b c : Fin n) :
    rename f (receipt z J s a b c) = receipt z (f J) (f s) (f a) (f b) (f c) := by
  simp only [receipt,equation,both,Line.rename_and,rename,mapLiteral,mapValue,mapHit]
  rfl

theorem mapLaws (f : Fin n → Fin m) (M D J s l : Fin n) :
    (laws M D J s l).map (rename f) = laws (f M) (f D) (f J) (f s) (f l) := by
  simp only [laws,List.map_cons,List.map_nil,defines,both,reflects,monotone,enumerates,
    slice,inhabited,Line.rename_ex,Line.rename_and,mapReceipt,mapAllowed,mapHit,mapPoint,mapSub,rename]
  rfl

theorem hitDepth (J s a : Fin n) : depth (hit J s a) ≤ 40 := by
  rw [hit,depth_rename]
  decide +kernel
theorem pointDepth (J s a : Fin n) : depth (point J s a) ≤ 40 := by
  rw [point,depth_rename]
  decide +kernel

/-- Fixed formulas leave room for two eliminations and the guard costs. -/
macro "measure_bound" : tactic =>
  `(tactic| (simp only [price,R,laws,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
       implies_true,and_true,defines,reflects,monotone,enumerates,slice,receipt,equation,
       value,literal,allowed,hit,point,inhabited,every,subset,notF,both,orF,
       depth_rename,depth_ex,depth_and,depth] <;> decide +kernel))

theorem smallLaws (M D J s l : Fin n) : ∀ z ∈ laws M D J s l, depth z ≤ 512 := by
  measure_bound

variable {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {M D J s l a b : Fin n} {d e : Nat}

structure Has (Γ : List (HF.Formula n)) (M D J s l : Fin n) : Prop where
  facts : ∀ p ∈ laws M D J s l, p ∈ Γ

theorem Has.map (h : Has Γ M D J s l) (i : Force.extend f Γ Δ) :
    Has Δ (f M) (f D) (f J) (f s) (f l) := by
  constructor
  intro y hy
  rw [← mapLaws] at hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact i _ (h.facts _ hx)

theorem Has.test (h : Has Γ M D J s l) (a : Fin n) :
    Pr Γ (both (.mem a M) (andF (subset a D) (hit J s a))) 2 := by
  have t : Pr Γ (defines M D J s) 0 := take (h.facts _ List.mem_cons_self)
  have i := specialize t a (by measure_bound)
  simp only [both,Line.rename_and,mapSub,mapHit,rename] at i
  exact i

theorem Has.read (h : Has Γ M D J s l) (v : Pr Γ (.mem a M) d) :
    Pr Γ (subset a D) (d+51) ∧ Pr Γ (hit J s a) (d+51) := by
  have i := ap ((h.test a).left (by measure_bound)) v
  exact ⟨pad (i.left (by measure_bound)) (by omega),pad (i.right (by measure_bound)) (by omega)⟩

theorem Has.write (h : Has Γ M D J s l) (i : Pr Γ (subset a D) d)
    (j : Pr Γ (hit J s a) e) : Pr Γ (.mem a M) (max d e+51) := by
  have v := (h.test a).right (by measure_bound)
  exact pad (ap v (i.andI j (by measure_bound))) (by omega)

theorem Has.seed (h : Has Γ M D J s l) : Pr Γ (hit J s D) 0 :=
  take (h.facts _ (.tail _ List.mem_cons_self))

theorem Has.nonempty (h : Has Γ M D J s l) (v : Pr Γ (.mem a M) 0) :
    Pr Γ (inhabited a) 54 := by
  have x : Pr Γ (reflects D J s) 0 := take (h.facts _ (.tail _ (.tail _ List.mem_cons_self)))
  have b := specialize x a (by measure_bound)
  simp only [mapSub,rename,mapHit] at b
  exact pad (ap (ap b (h.read v).1) (h.read v).2) (by decide)

theorem Has.increase (h : Has Γ M D J s l) (v : Pr Γ (.mem a M) 0)
    (ab : Pr Γ (subset a b) 0) (bd : Pr Γ (subset b D) 0) : Pr Γ (.mem b M) 128 := by
  have x : Pr Γ (monotone D J s) 0 :=
    take (h.facts _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have z := specialize x a (by measure_bound)
  have y := specialize z b (by
    simp only [rename,mapSub,mapHit]
    measure_bound)
  simp only [mapSub,rename,mapHit] at y
  obtain ⟨ad,ha⟩ := h.read v
  exact pad (h.write bd (ap (ap (ap (ap y ad) bd) ab) ha)) (by decide)

theorem Has.inRange (h : Has Γ M D J s l) (v : Pr Γ (.mem a l) 0) :
    Pr Γ (point J s a) 4 := by
  have x : Pr Γ (enumerates J s l) 0 :=
    take (h.facts _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  have i := specialize x a (by measure_bound)
  simp only [rename,mapPoint] at i
  exact pad (ap i v) (by decide)

end Q5Bounds.Frontend.SetProof.Measure.Seed
end
