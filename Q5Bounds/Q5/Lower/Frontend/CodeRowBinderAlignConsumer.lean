import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignMarked
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignUnique
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupBasic

/-! # Every free variable read from a shifted graph has the assigned value -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get pad extra carry fit room ap bind)
open HistoryAgreement.Graph (Ground)
open DecoderLookup (orderedDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
    {f : Fin n → Fin m} {p q : HF.Formula n} {R : HF.Formula (n+2)} {formula : Bool}
    {U D a b c i j r s x y u v L T w z N t l h : Fin n}

open Propositional (law)
open MP (sat satMap satDepth)
open Rejection.Term (tripleMap)
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open MP.Witness.Reach (Base)
open DecoderLookup (entryDepth iffF iffDepth)
open Rejection.Trail (Fits done)
open private Line.rename_num Line.rename_pair Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {Δ : List (HF.Formula m)} {P : HF.Formula n}
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open GuardRewrite.Lookup (raw rawDepth originalOnly originalOnlyDepth)

structure Shifted (Γ : List (HF.Formula n)) (U T t h s N : Fin n) : Prop where
  base : Base Γ
  ground : Ground Γ U
  paid : Order.closed n adjoinF ∈ Γ
  terms : Pf Γ (rename (two U T) Line.termsF) 8192
  live : Pf Γ (.mem t U) 8192
  assigned : Pf Γ (.mem s U) 0
  graph : Pf Γ (shiftGraph T t h N s) 0
  no : Pf Γ ((Lookup.pair s).imp .bot) 0

namespace Shifted

theorem map (a : Shifted Γ U T t h s N) (g : Force.extend f Γ Δ) :
    Shifted Δ (f U) (f T) (f t) (f h) (f s) (f N) := by
  have b := carry g a.terms
  rw [Line.rename_comp,SetArithmetic.two_map] at b
  have v := carry g a.graph
  rw [shiftGraphMap] at v
  exact ⟨a.base.map g, a.ground.map g, DecoderArithmetic.Values.closedMap g a.paid,
    b, carry g a.live, carry g a.assigned, v, carry g a.no⟩

theorem atSlot (F : Shifted Γ U T t h s N) (ni : Pf Γ (number i) 512)
    (tag : Pf Γ (tagged 1 a i) 0) (x : Fin n) :
    Pf Γ (.imp (raw s a x) (andF (.mem i N) (shiftValue T t h i x))) (2^229) ∧
    Pf Γ (.imp (andF (.mem i N) (shiftValue T t h i x)) (raw s a x)) (2^229) := by
  have k := Lookup.basic F.base F.paid F.no a x
  have u := ShiftGraph.atValue F.graph ni tag x
  let P := raw s a x
  let Q := andF (HF.Formula.mem i N) (shiftValue T t h i x)
  have s₁ := fit ((ShiftGraph.pointSize T t h N s i a x).trans (by decide))
  have s₂ : GuardRewrite.rank Strong.K P (entry s a x) ≤ Strong.K := by
    apply max_le le_rfl
    apply fit
    rw [depth,entryDepth,rawDepth]
    decide
  have hh : depth Q ≤ 1000 := by
    have := shiftValueDepth T t h i x
    rw [show Q = andF (.mem i N) (shiftValue T t h i x) from rfl,depth_and,depth]; omega
  unfold Q at hh
  have a₁ := ap (extra P (u.left s₁)) (ap (extra P (k.forward.enlarge s₂ le_rfl))
    (get (d:=0) List.mem_cons_self))
  have a₂ := ap (extra Q (k.backward.enlarge s₂ le_rfl)) (ap (extra Q (u.right s₁))
    (get (d:=0) List.mem_cons_self))
  exact ⟨a₁.impI.enlarge (max_le le_rfl (fit (by rw [depth,rawDepth]; omega))) (by decide),
    a₂.impI.enlarge (max_le le_rfl (fit (by unfold Q; rw [depth,rawDepth]; omega))) (by decide)⟩

theorem sole (F : Shifted Γ U T t h s N) (ni : Pf Γ (number i) 512)
    (tag : Pf Γ (tagged 1 a i) 0) (lt : Pf Γ (.mem i N) 2048)
    (w : Pf Γ (shiftValue T t h i x) 0) (lx : Pf Γ (.mem x U) 8192) :
    Pf Γ (originalOnly U s a x) (2^235) := by
  let Q := andF (HF.Formula.mem i N) (shiftValue T t h i x)
  have sq : depth Q ≤ 1000 := by
    have := shiftValueDepth T t h i x
    unfold Q; rw [depth_and,depth]; omega
  have eq := ap (F.atSlot ni tag x).2 (lt.andI w (fit (sq.trans (by decide))))
  let R := raw s.succ a.succ 0
  let H := HF.Formula.mem 0 U.succ
  let Δ := R :: H :: Γ.map (rename Fin.succ)
  have j := Force.comp (bind Γ H) (Force.addContext (H::Γ.map (rename Fin.succ)) R)
  have B := F.map j
  have y := ap (B.atSlot (MP.numMap j ni) (MP.Tag.mapTag j tag) 0).1 (get (d:=0) List.mem_cons_self)
  have size := shiftValueDepth T.succ t.succ h.succ i.succ 0
  have yw := y.right (fit (by simp only [depth_and,depth,Function.comp_apply,id_eq]; omega))
  let V := shiftValue T.succ t.succ h.succ i.succ 0
  have C := B.map (Force.addContext Δ V)
  have wx := carry j w
  rw [shiftValueMap] at wx
  have r := shiftUnique C.base C.ground C.terms C.live (h:=h.succ) (i:=i.succ)
    (x:=0) (get List.mem_cons_self) (extra V wx)
  have b : Fits Γ (.all (.imp H (.imp R (.eq 0 x.succ)))) (2^235 - 100) := by
    exact (Fits.all (Fits.imp (Fits.imp (done (r.inlineProof yw))))).pad (by decide)
  exact (((done lx).and ((done eq).and b)).pad (by decide))
    ((originalOnlyDepth U s a x).le.trans (by decide))

theorem read (F : Shifted Γ U T t h s N) (ni : Pf Γ (number i) 512)
    (tag : Pf Γ (tagged 1 a i) 0) (lt : Pf Γ (.mem i N) 2048)
    (w : Pf Γ (shiftValue T t h i x) 0) (lx : Pf Γ (.mem x U) 8192)
    (v : Pf Γ (tripleF T a s y) 0) : Pf Γ (.eq y x) (2^236) := by
  let C := number a
  let O := originalOnly U s a x
  have j := Force.comp (Force.addContext Γ C) (Force.addContext (C::Γ) O)
  have g := F.map j
  have r := Rejection.Term.uniqueOutput g.base g.ground g.terms (pad g.assigned (by decide))
    (a:=a) (get (.tail _ List.mem_cons_self)) (extra O (extra C tag)) (by decide)
    (x:=x) (get List.mem_cons_self) (extra O (extra C v))
  have u := F.sole ni tag lt w lx
  exact pad ((r.inlineProof (extra C u)).inlineProof (freeCodeNumber tag)) (by decide)

end Shifted
end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
