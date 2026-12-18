import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCounter29
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCounterTables

/-! # A complete unary comparison table yields generalization

The cut for the successor equation shares its test with the later
countertable test. Their heights combine by maximum. The header is
opened only once, before either test is called.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Generalization
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MP.Witness (fork into)
open MP.Witness.Mismatch (indexMap short)
open Recognize (site)
open Row.Rejection (decoderHeader rootNum lookupBase additional)
open Rejection.Probe (Tester Parts Bounded LineData One.slots One.stage)
open Rejection.Probe.Logic (Paid)
open Rejection.Probe.One (sendSmall checked29 successor29)
open Rejection.Probe.One.Counter (Missing zeroLess)
open SetArithmetic (rename)
open Strong (Pf get carry pad extra fit room)
open GraphKit (depth depth_and)
open Alignment (scanned scannedSize scannedMap)
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private toRow from Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryGeneralize
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin 23 → Fin n} {c v s : Fin n} {g : Fin n → Fin m}

def requested (f : Fin 23 → Fin n) (v : Fin n) :=
  scanned true true (f (packet (site 2))) (f (packet (site 4))) (f (packet (site 3)))
    (f 3) v (f 2) (f 0)

theorem requestedMap (g : Fin n → Fin m) :
    rename g (requested f v) = requested (g ∘ f) (g v) :=
  scannedMap g

theorem requestedSize (f : Fin 23 → Fin n) (v : Fin n) : depth (requested f v) ≤ 1503 :=
  scannedSize ..

theorem Data.conflict (run : Alignment.Countertables) (t : Data Γ f c v)
    (fees : Paid Γ additional) (no : Pf Γ ((requested f v).imp .bot) 0) :
    Pf Γ .bot (2^238+2^237+8) := by
  let S := successor c (f 3)
  let e := Force.addContext Γ S
  have w := t.map e
  have bad : Pf (S::Γ) .bot (2^238+2^237) := by
    refine run (head:=true) (c:=c) (d:=f 3) (v:=v) (x:=f 2) (y:=f 0)
      (a:=f 1) (r:=f 4) (N:=f 3) w.seed (fees.map e) w.tag w.num w.zero
      (w.header.left.enlarge (by decide) (by decide))
      (w.parts.2.2.left.enlarge (by decide) (by decide))
      (w.parts.2.2.right.enlarge (by decide) (by decide))
      (w.parts.1.right.enlarge (by decide) (by decide))
      (get List.mem_cons_self) rfl (by intro h; contradiction) (extra S no) ?_
    intro m Δ g j s ns miss
    exact refute29 (w.map j) ns miss
  exact (t.arity.cut bad).enlarge (of_decide_eq_true rfl) (by decide)

theorem fromData (run : Alignment.Countertables) (e : Force.extend f parsed Γ)
    (test : Tester MatrixEval.RejectPath.Unary.bad Γ (f ∘ packet))
    (fees : Paid Γ additional) (tag : Pf Γ (numeralF (f (packet 5)) 29) 0)
    (nv : Pf Γ (number v) 0) (zero : Pf Γ (empty v) 0)
    (no : Pf Γ ((requested f v).imp .bot) 0) :
    Pf Γ .bot (2^238+2^237+1024) := by
  have i := Force.comp (Force.comp toRow (into hypotheses (loc 10))) e
  have h := carry i decoderHeader
  rw [indexMap] at h
  refine pad (Rejection.Probe.Binder.withHeader (h:=2^238+2^237+8) h
    (MP.numMap i rootNum) ?_) (by decide)
  intro m Δ g k c head
  have a := carry k tag
  have b := carry k no
  rw [Line.rename_num] at a
  rw [rename,requestedMap,rename] at b
  exact Data.conflict run (f:=g ∘ f) (v:=g v)
    ⟨Force.comp e k,test.map k,a,MP.numMap k nv,carry k zero,head⟩ (fees.map k) b

theorem fromCountertables (run : Alignment.Countertables) : Rows := by
  intro Δ e _ paid test m Θ f j v nv zero
  let R := requested f v
  let C := R.imp .bot
  let T := numeralF (f (packet 5)) 29
  let extra := Force.comp (Force.addContext Θ C) (Force.addContext (C::Θ) T)
  have k : Force.extend f parsed Θ := Force.comp e j
  have b := Force.comp k extra
  have i := Force.comp j extra
  have deny : Pf (T::C::Θ) .bot (2^238+2^237+1024) := by
    exact fromData (f:=f) run b
      (test.map i) (paid.map i)
      (get List.mem_cons_self) (v:=v) (Strong.extra T (Strong.extra C nv))
      (Strong.extra T (Strong.extra C zero)) (get (.tail _ List.mem_cons_self))
  have o := Force.comp (into (initial 2) 4) (into (fork (initial 2) 4) 1)
  have l := Force.comp o (Force.addContext (opened (initial 2) 4) (atAll loc 0))
  have t := carry (Force.comp l (Force.comp (into hypotheses (loc 10)) k)) Rejection.tagAt29
  rw [Line.rename_num] at t
  have h : Pf (C::Θ) .bot (2^224+(2^238+2^237+1024)) := deny.inlineProof (Strong.extra C t)
  change Pf Θ R (2^239)
  apply h.impI.classical.enlarge _ (by decide)
  have sm : depth R ≤ 1503 := requestedSize ..
  change max (max Strong.K (price (C.imp .bot))) (price R) ≤ Strong.K
  simp only [C,price,depth,Strong.K]
  omega

end Q5Bounds.Frontend.SetProof.Row.Unary.Generalization
end
