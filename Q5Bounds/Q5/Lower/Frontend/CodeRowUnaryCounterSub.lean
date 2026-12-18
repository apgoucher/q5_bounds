import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryChecks
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySendSub

/-! # The substitution test at the decoder's actual vector and premise

First obtain the conclusion arity from the line's header. The caller can then
choose a table code using that arity. The rejection test later supplies a
limit exceeding the table code and all the fields of the line.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MP.Witness (fork into)
open MP.Witness.Mismatch (indexMap short)
open Recognize (site)
open Row.Rejection (seeded decoderHeader rootNum lookupBase additional)
open Row.Rejection.Probe (Tester Parts Bounded)
open Row.Rejection.Probe.One (slots stage send31)
open Rejection.Probe.Logic (Paid)
open SetArithmetic (rename)
open Strong (Pf get carry pad)
open GraphKit (depth_and)
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin 23 → Fin n} {c s : Fin n} {g : Fin n → Fin m}

structure Data (Γ : List (HF.Formula n)) (f : Fin 23 → Fin n) (c : Fin n) : Prop where
  ctx : Force.extend f hypotheses Γ
  check : Tester MatrixEval.RejectPath.Unary.bad Γ (f ∘ loc)
  tag : Pf Γ (numeralF (f (loc 5)) 31) 0
  header : Parts Γ c (f (loc 10)) (f (loc 6))

theorem Data.map (t : Data Γ f c) (e : Force.extend g Γ Δ) : Data Δ (g ∘ f) (g c) := by
  have a := carry e t.tag
  rw [Line.rename_num] at a
  exact ⟨Force.comp t.ctx e,t.check.map e,a,t.header.map e⟩

theorem Data.parts (t : Data Γ f c) :
    Parts Γ (f 5) (f 4) (f (loc 4)) ∧ Parts Γ (f 3) (f 2) (f 4) ∧ Parts Γ (f 1) (f 0) (f 3) := by
  have u := Force.addContext (opened substitution 0) (atAll loc 0)
  have e := Force.comp u t.ctx
  have k := Force.comp (into (fork substitution 0) 1) e
  have i := Force.comp (into substitution 0) k
  exact ⟨(Parts.atFork (initial 0) 4).map i,(Parts.atFork substitution 0).map k,
    (Parts.atFork (fork substitution 0) 1).map e⟩

/-- The bounded table test which remains after the syntax has been decoded.
The vector is slot 5, the premise arity and body are slots 1 and 0. -/
def Missing (Γ : List (HF.Formula n)) (f : Fin 23 → Fin n) (c s : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → Data Δ (g ∘ f) (g c) → ∀ L Z l D M,
    Bounded Δ L (g (f (loc 12))) (g (f (loc 11))) (g (f (loc 6)))
      (g (f (loc 5))) (g (f (loc 4))) →
    AddSeed.Pf Δ (.mem (g s) L) 0 →
    Rejection.Trail.Fits Δ (stage.view (slots L Z (g (f (loc 12))) l D M
      (g (f (loc 11))) (g (f (loc 6))) (g (f (loc 5))) (g (f (loc 4)))
      (g c) (g (f 1)) (g (f 5)) (g (f 0)) (g (f (loc 10))) (g (f 5)) (g (f 2)))
      MatrixEval.RejectPath.Unary.missing) (2^238)

theorem refute31 (t : Data Γ f c) (ns : AddSeed.Pf Γ (number s) 0)
    (miss : Missing Γ f c s) : Pf Γ .bot (2^239+4096) := by
  refine t.check.refute ns ?_
  intro m Δ g e L Z l D M lim line bound
  have w := t.map e
  obtain ⟨outer,child,payload⟩ := w.parts
  exact send31 (lookupBase.map (Force.comp toRow w.ctx)) lim line w.tag w.header outer child
    payload (miss e w L Z l D M lim bound)

/-- The arity is an input to the assignment and countertable construction. -/
theorem atHeader (use : ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 23 → Fin n}
    {c : Fin n}, Data Γ f c → Paid Γ additional →
      Pf Γ (reassign (f (loc (site 2))) (f (loc (site 3))) (f (loc 8))
        (f 0) (f (loc 10)) (f (loc 9))) (2^240)) : Rows := by
  intro Δ e i paid test label
  let U := andF (number 0) (pairF 0 (loc 10).succ (loc 6).succ)
  let Θ := U :: Δ.map (rename Fin.succ)
  let N := number (loc 10).succ
  have k := Strong.bind Δ U
  have u := Force.comp k (Force.addContext Θ N)
  have w : AddSeed.Pf (N :: Θ) U 0 := AddSeed.get (.tail _ List.mem_cons_self)
  have sm : price U ≤ AddSeed.K := by
    simp only [U,price,depth_and,MP.Tag.size,DecoderLookup.numberDepth]
    decide
  have a : Parts (N :: Θ) 0 (loc 10).succ (loc 6).succ :=
    ⟨AddSeed.pad (w.left sm) (by decide),AddSeed.get List.mem_cons_self,
      AddSeed.pad (w.right sm) (by decide)⟩
  have h := carry u label
  rw [tag,Line.rename_num] at h
  have t : Data (N :: Θ) Fin.succ 0 := ⟨Force.comp e u,test.map u,h,a⟩
  have nt : Pf Θ N 512 := MP.numMap (f:=Fin.succ ∘ loc) (a:=10) (Force.comp i k) rootNum
  have r := (use t (paid.map u)).inlineProof nt
  have hd := carry i decoderHeader
  rw [indexMap] at hd
  refine pad (hd.exE (p:=U) (e:=512+2^240)
    (q:=reassign (loc (site 2)) (loc (site 3)) (loc 8) 0 (loc 10) (loc 9)) ?_
    (Strong.room ((short ..).trans (by decide)))
    (Strong.room ((Alignment.reassignSize ..).trans (by decide)))) (by decide)
  rw [Alignment.reassignMap]
  exact r

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst
end
