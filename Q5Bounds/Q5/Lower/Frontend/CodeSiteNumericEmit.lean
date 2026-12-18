import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitFrame

/-! # Running the entire emission test

Only the term side asks for a sixth register. It uses the same numeral
two as the size estimate for the table key. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open SetArithmetic (rename)
open Row.MP.Witness.Reach (Base)
open Row.Rejection
open Row.Rejection.Probe.Calc (Tree avoids)
open Trail (Fits Stage Small)
open Row.Rejection.Flag (Register)
open Strong (Pf K pad get ap extra carry)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open DecoderArithmetic.Values (num)
open private Line.rename_plus Line.rename_num Line.rename_pair Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m o j k d : Nat} {Γ : List (HF.Formula n)}
  {Δ : List (HF.Formula o)} {g : Fin n → Fin o} {t : Stage B m} {f : Fin m → Fin n}
  {η : Nat → Fin n} {x y z a b c R L M l v H : Fin n} {α β γ : E} {p q : P}
open Probe.Logic.Special
open Root.Proof (entryF)
variable {mode : Bool} {s : Fin n}

theorem EmissionClosed.map (h : EmissionClosed Γ H) (e : Force.extend g Γ Δ) :
    EmissionClosed Δ (g H) :=
  fun u => h (Force.comp e u)

namespace Emit
variable {T : Fin n}

/-- A block after filling the registers from 15 through k. -/
private def Run (k : Nat) (p : P) (d : Nat) : Prop :=
  ∀ {n m} {B : SortContext sig} {t : Stage B m} {f : Fin m → Fin n}
    {Γ : List (HF.Formula n)} {H L R T s l M c v : Fin n} {η : Nat → Fin n},
    EmissionClosed Γ H → Data Γ H t f L R T s l M c v → Regs Γ t f η k →
      Fits Γ (t.view f p) d

private theorem bind {i : Nat} (lo : 15 ≤ i) (hi : i = k+1) (go : Run i p d) :
    Run k (.all i p) (d+8) := by
  intro n m B t f Γ H L R T s l M c v η h a r
  refine Stage.bounded a.limit ?_
  intro o Δ g e x sm
  let σ : Nat → Fin o := fun j => if j = i then x else g (η j)
  apply go (η:=σ) (h.map e) ((a.map e).push i lo x)
  intro j left right
  by_cases same : j = i
  · subst j
    simp only [σ,if_true]
    exact ⟨⟨.here,by simp [Stage.push,MatrixEval.Limited.assign,MatrixEval.Limited.top],rfl⟩,sm.num.arithmetic⟩
  · simp only [σ,if_neg same]
    have old := r.map e j left (by omega)
    exact ⟨old.1.push x same,old.2⟩

private theorem termBody : Run 20 (.imp conditions (test true terms)) (2^240+12) := by
  intro n m B t f Γ H L R T s l M c v η h a r
  let C := t.view f conditions
  let W := t.view f (test true terms)
  let L₀ := HF.Formula.mem (η 20) s
  let e := Force.addContext Γ L₀
  have w := Frame.mk (mode:=true) (a.map e) (r.map e)
    (fun _ => AddSeed.get List.mem_cons_self)
  have body : Fits (L₀::Γ) W (2^240) := by
    refine Fits.pad (execute terms w termsChecked.1 ?_) termsChecked.2
    exact h e η true (fun j lo hi => (r.map e j lo hi).2)
      (fun _ => ⟨s,(a.map e).two,AddSeed.get List.mem_cons_self⟩)
  have p := Force.addContext Γ C
  have last := r 20 (by decide) le_rfl
  have tx : Tree Γ t.slots f t.reg (.var 20) (η 20) 312 :=
    .reg last.1 (AddSeed.pad last.2 (by decide))
  have ty : Tree Γ t.slots f t.reg (.lit 2) s 312 :=
    .lit (AddSeed.pad a.ns (by decide)) (by decide) (AddSeed.pad a.two (by decide))
  intro sm
  change depth (.imp C W) ≤ 2^245 at sm
  rw [depth] at sm
  have lt : Pf (C::Γ) L₀ (2^237) := Tree.readLt320 (t:=t) (f:=f) (a.A.map p)
    (tx.map p) (ty.map p) (get List.mem_cons_self) (by change depth C ≤ _;omega)
      (by decide) (by decide)
  have u := body.imp (by rw [depth]; unfold L₀; rw [depth]; omega)
  exact (ap (extra C u) lt).impI.enlarge (max_le le_rfl
    (by simp only [price,Strong.K,depth]; omega)) (by omega)

private theorem bothBlocks : Run 19 (.both termCheck (test false formulas)) (2^240+44) := by
  intro n m B t f Γ H L R T s l M c v η h a r
  have w := Frame.mk (mode:=false) a r (by simp)
  have out := execute formulas w formulasChecked.1
    (h (Force.sameContext Γ) η false (fun j lo hi => (r j lo hi).2) (by simp))
  have term := bind (k:=19) (by decide) rfl termBody h a r
  exact Fits.pad (Stage.both (u:=t) (f:=f) term out) (by have := formulasChecked.2; omega)

private theorem allBlocks : Run 14 compat (2^240+84) := by
  rw [shape]
  exact bind (by decide) rfl (bind (by decide) rfl (bind (by decide) rfl
    (bind (by decide) rfl (bind (by decide) rfl bothBlocks))))

end Emit

theorem emission {X u w : Fin n} (A : Base Γ) (closed : EmissionClosed Γ H) :
    Emission Γ Root.member (fun _ => H) X x b u w := by
  intro o Δ g e R T s l M c v L nr ns two pr lt _ sheet win
  let f := link (g X) (g x) (g b) (g u) (g w) L R l c M
  have lim : matched.Limit f L :=
    (((((((Trail.start L (g w) (g X)).push (g x) 9).push (g b) 10).push (g u) 11).push R 14).push l 2).push c 3).push M 4
  have data : Emit.Data Δ (g H) matched f L R T s l M c v :=
    ⟨A.map e,sheet,win,lim,⟨.there (.there (.there .here)),rfl,rfl⟩,
      ⟨.there (.there .here),rfl,rfl⟩,⟨.there .here,rfl,rfl⟩,⟨.here,rfl,rfl⟩,nr,ns,two,pr,lt⟩
  have r : Regs Δ matched f (fun _ => s) 14 := by intro j lo hi; omega
  exact (Emit.allBlocks (closed.map e) data r).pad (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
end
