import Q5Bounds.Q5.Lower.Frontend.CodeTermFinish

/-! # Numeral triples suffice for represented outputs of binary graphs -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Terms
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing.Realize.Critical
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open Root (Num zero succ plus times)
open MatrixEval (Arg)
open SetArithmetic (Slots two three)
open GraphKit (depth depth_ex depth_and depth_rename)
open VonNeumannArithmetic (ex andF)
open Translation
open Line.Ground (old)
open Link.Accept.Rep (erank qrank)
open Q5Bounds.Frontend.Proof hiding budget
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.Ground.readAll from Q5Bounds.Q5.Lower.Frontend.CodeForceImpIntro
open private Line.Gen.wk Line.Gen.wkTerm Line.Gen.wkGuard from Q5Bounds.Q5.Lower.Frontend.CodeLineGen
variable {F : Ctx} {Γ : Assumptions F} {d e n : Nat} {B : SortContext sig}
variable {s : Slots B [] n} {w : Fin n → Raw F} {σ : Sub B F}
variable {a b : Arg B} {x y u v : Raw F}

open private Translation.native from Q5Bounds.Q5.Lower.Frontend.CodeGroundReflection
open private LaverWA0.VonNeumannArithmetic.iterate from Q5Bounds.Theory.VonNeumannArithmetic
open VonNeumannArithmetic (number)
open Line.CheckChild (assume)
variable {op : Guards.Op}

abbrev graph3 (op : Guards.Op) (r t : Num F) (u : Raw F) :=
  Line.read (symbol op) (three (nu r) (nu t) u)

/-- Only numeral names appear on the left. The right side is native arithmetic. -/
def Triples (op : Guards.Op) : Prop :=
  ∀ {F : Ctx} {Γ : Assumptions F} {d : Nat} (r t c : Num F), Extension Γ d →
    G Γ (nu r) d → G Γ (nu t) d → G Γ (nu c) d →
    Compare Γ (graph3 op r t (nu c)) (.equal c (op.eval r t)) budget (d+2048)

theorem graphDepth (op : Guards.Op) : depth (symbol op) ≤ 200 := by
  cases op <;> decide +kernel

theorem graphRoom (op : Guards.Op) : 1024 + 4*depth (symbol op) ≤ budget := by
  have h := graphDepth op
  have l : 4096 ≤ budget := by decide
  omega

theorem resultGuard (op : Guards.Op) (h : Extension Γ d) (r t : Num F)
    (a : G Γ (nu r) d) (b : G Γ (nu t) d) : G Γ (nu (op.eval r t)) (d+2) := by
  obtain ⟨law⟩ := h.law
  have l := h.length
  have m : 768 ≤ budget := by decide
  cases op with
  | add => exact (((Guards.add law r t).mp a).mp b).enlarge (by omega) (by omega)
  | mul => exact (((Guards.mul law r t).mp a).mp b).enlarge (by omega) (by omega)

theorem triplesIn (law : Triples op) (h : Extension Γ d) (r t : Num F) (g : G Γ u d)
    (a : G Γ (nu r) d) (b : G Γ (nu t) d) :
    Deduction Γ ((nameEquality u (nu (op.eval r t))).imp (graph3 op r t u)) budget (d+4096) := by
  have gd := graphDepth op
  have y := resultGuard op h r t a b
  have z := law r t _ (h.raise (Nat.le_add_right _ 2))
    (a.enlarge le_rfl (by omega)) (b.enlarge le_rfl (by omega)) y
  have e : Deduction Γ (.equal (op.eval r t) (op.eval r t)) budget 0 :=
    ⟨.eqRefl _,Nat.zero_le _,le_rfl⟩
  have p := applyImp z.write e
  have mv := givenEquality (g.enlarge le_rfl (Nat.le_add_right _ 2)) y
  have l := transport (symbol op) ((h.raise (Nat.le_add_right _ 2)).weaken _)
    (threeMoves ((same h a).weaken _) ((same h b).weaken _) mv) (graphRoom op)
  exact (introAt (eqPrice _ _) l.left (applyImp l.write (p.weaken _))).enlarge le_rfl (by omega)

theorem triplesOut (law : Triples op) (h : Extension Γ d) (r t c : Num F)
    (a : G Γ (nu r) d) (b : G Γ (nu t) d) (v : Move Γ u (nu c) d)
    (p : Deduction Γ (graph3 op r t u) budget d) :
    E Γ u (nu (op.eval r t)) (d+3300) := by
  have gd := graphDepth op
  have y := resultGuard op h r t a b
  have m := transport (symbol op) (h.raise (Nat.le_add_right _ 2))
    (threeMoves (same h a) (same h b) (v.raise (by omega))) (graphRoom op)
  have z := law r t c h a b v.right
  have q := applyImp z.read (applyImp m.read p)
  let eq : Form F := .equal c (op.eval r t)
  have eqv := Translation.native c (op.eval r t) (Γ:=eq::Γ) .here
    ((h.weaken eq).equality.identity (v.right.weaken eq))
  have w := cut z.right (eqPrice _ _) q eqv
  have k := (h.raise (Nat.le_add_right _ 2)).equality.chain
    (v.left.enlarge le_rfl (by omega)) (v.right.enlarge le_rfl (by omega)) y
  exact (applyImp (applyImp k v.eq) w).enlarge le_rfl (by omega)

private theorem graphNumber {p : HF.Formula 3} {ρ : Fin 3 → Raw F}
    (room : 1024 + 4 * depth (andF (number 0) (andF (number 1) (andF (number 2) p))) ≤ budget)
    (h : Deduction Γ (Line.read (andF (number 0) (andF (number 1) (andF (number 2) p))) ρ) budget 0) :
    Deduction Γ (Positive.natural (ρ 2)) budget 24 := by
  have a := (Line.CheckChild.project (by omega) h).2
  rw [depth_and] at room
  have b := (Line.CheckChild.project (by omega) a).2
  rw [depth_and] at room
  have c := (Line.CheckChild.project (by omega) b).1
  have e : number (2 : Fin 3) = SetArithmetic.rename (fun _ => 2) (number (0 : Fin 1)) := rfl
  rw [e,Line.read_rename] at c
  exact c

theorem outputNumber (op : Guards.Op) (r t : Num F)
    (h : Deduction Γ (graph3 op r t u) budget 0) :
    Deduction Γ (Positive.natural u) budget 24 := by
  cases op with
  | add => exact graphNumber (p:=LaverWA0.VonNeumannArithmetic.iterate (.eq 0 1)
      (VonNeumannArithmetic.successor 1 2) 0 1 2) (ρ:=three (nu r) (nu t) u) (graphRoom .add) h
  | mul => exact graphNumber (p:=LaverWA0.VonNeumannArithmetic.iterate (VonNeumannArithmetic.empty 1)
      (VonNeumannArithmetic.plus 1 0 2) 0 1 2) (ρ:=three (nu r) (nu t) u) (graphRoom .mul) h

end Q5Bounds.Frontend.SetProof.GroundMatrix.Terms
end
