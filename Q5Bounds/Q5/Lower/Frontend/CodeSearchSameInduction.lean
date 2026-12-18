import Q5Bounds.Q5.Lower.Frontend.CodeSearchSameStep
import Q5Bounds.Q5.Lower.Frontend.CodeNumeralGround

/-! # Membership induction for equality of checks

The induction hypothesis quantifies over both check names and over the
condition, so it applies to the children chosen at a refinement.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Same
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force Decide
open Decide.Numericity (CheckRules)
open Atoms.EqLogic (eqAt memAt carryEq renEq eqDepth)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p a b c x y z : Fin n}

open Line.Ground (beforeF inductionF progressiveF depth_induction)
open Foundation (close reopenAt)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
attribute [local irreducible] checkAt eqAt memAt

private abbrev up (a : Fin n) := a.succ.succ.succ.succ

def test (w : Site n) (a b x y p : Fin n) :=
  (checkAt x a).imp ((checkAt y b).imp ((Force.valid w p).imp ((eqAt w p x y).imp (.eq a b))))

def claim (w : Site n) (a : Fin n) : HF.Formula n :=
  .all (.all (.all (.all (test (w.map up) (up a) 3 2 1 0))))

def earlier (w : Site n) (a : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 a.succ) (claim (w.map Fin.succ) 0))

def stage (w : Site n) : HF.Formula n :=
  .all (.imp (earlier (w.map Fin.succ) 0) (claim (w.map Fin.succ) 0))

def allChecks (w : Site n) : HF.Formula n := .all (claim (w.map Fin.succ) 0)

theorem renTest (f : Fin n → Fin m) (w : Site n) (a b x y p : Fin n) :
    rename f (test w a b x y p) = test (w.map f) (f a) (f b) (f x) (f y) (f p) := by
  simp only [test,rename,renCheck,Force.valid,renEq]
  rfl

theorem renClaim (f : Fin n → Fin m) (w : Site n) (a : Fin n) :
    rename f (claim w a) = claim (w.map f) (f a) := by
  rw [claim,rename,rename,rename,rename,renTest]
  rfl

theorem renEarlier (f : Fin n → Fin m) (w : Site n) (a : Fin n) :
    rename f (earlier w a) = earlier (w.map f) (f a) := by
  rw [earlier,rename,rename,renClaim]
  rfl

theorem testDepth (w : Site n) (a b x y p : Fin n) : depth (test w a b x y p) ≤ 440 := by
  have c := checkDepth x a
  have d := checkDepth y b
  have e := eqDepth w p x y
  simp only [test,Force.valid,depth]
  omega

theorem claimDepth (w : Site n) (a : Fin n) : depth (claim w a) ≤ 444 := by
  have h := testDepth (w.map up) (up a) 3 2 1 0
  simp only [claim,depth]
  omega

private theorem room {P : HF.Formula n} (h : depth P ≤ 500) : price P ≤ K := by
  unfold price K
  omega

theorem useClaim (u : Pf Γ (claim w a) d) (l : Pf Γ (checkAt x a) T)
    (r : Pf Γ (checkAt y b) T) (vp : Pf Γ (Force.valid w p) T)
    (eq : Pf Γ (eqAt w p x y) T) : Pf Γ (.eq a b) (max d T+12) := by
  have m := ((((u.allE b).allE x).allE y).allE p)
  simp only [rename,renTest] at m
  have q : Pf Γ (test w a b x y p) (d+8) := by
    apply m.enlarge _ le_rfl
    refine max_le (max_le (max_le (max_le le_rfl ?_) ?_) ?_) ?_
    · exact room ((claimDepth w a).trans (by decide))
    · exact room ((Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_right (testDepth ..) 1) 1) 1).trans (by decide))
    · exact room ((Nat.add_le_add_right (Nat.add_le_add_right (testDepth ..) 1) 1).trans (by decide))
    · exact room ((Nat.add_le_add_right (testDepth ..) 1).trans (by decide))
  exact pad (ap (ap (ap (ap q l) r) vp) eq) (by omega)

theorem useEarlier (h : Pf Γ (earlier w a) 512) : Earlier Γ w a := by
  intro m Δ f i c d z u p mem l r v e
  have t := carry i h
  rw [renEarlier] at t
  have s := claimDepth ((w.map f).map Fin.succ) 0
  have q := (t.allE c).enlarge (max_le le_rfl (room (by simp only [depth]; omega))) le_rfl
  rw [rename,renClaim] at q
  have y : Pf Δ (claim (w.map f) c) 515 := ap q mem
  exact pad (useClaim y (pad l (by decide)) (pad r (by decide)) (pad v (by decide)) e) (by decide)

theorem progressOf (r : ChecksOnly Γ w)
    (s : Order.closed n (PureZFCore.sentence .extensionality) ∈ Γ) :
    Pf Γ (stage w) (2^246+30) := by
  let w' := w.map Fin.succ
  let W := w'.map up
  let E := earlier w' 0
  let D := E :: Γ.map (rename Fin.succ)
  let R := D.map (rename Fin.succ)
  let S := R.map (rename Fin.succ)
  let U := S.map (rename Fin.succ)
  let Θ := eqAt W 0 2 1 :: Force.valid W 0 :: checkAt 1 3 :: checkAt 2 4 :: U.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ D := Atoms.Mem.bind
  have j : Force.extend Fin.succ D R := fun _ h => List.mem_map_of_mem h
  have k : Force.extend Fin.succ R S := fun _ h => List.mem_map_of_mem h
  have l : Force.extend Fin.succ S U := fun _ h => List.mem_map_of_mem h
  have t : Force.extend Fin.succ U Θ :=
    fun _ h => .tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem h))))
  have h : Force.extend up D Θ := Force.comp j (Force.comp k (Force.comp l t))
  have old : Earlier D w' 0 := useEarlier (get List.mem_cons_self)
  have e := Force.comp i h
  have ext := e _ s
  rw [Order.closed,Line.rename_comp,
    show (up ∘ Fin.succ) ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 from
      funext fun i => i.elim0] at ext
  have a := stepOf (a:=4) (b:=3) (x:=2) (y:=1) (p:=0)
    (r.map e) ext (Earlier.map old h)
    (get (.tail _ List.mem_cons_self))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get List.mem_cons_self)
  change Pf Θ (.eq 4 3) (2^246) at a
  have b : Pf (U.map (rename Fin.succ)) (test W 4 3 2 1 0) (2^246+8) := by
    apply a.impI.impI.impI.impI.enlarge _ le_rfl
    have g := checkDepth (2 : Fin (n+5)) 4
    have y := checkDepth (1 : Fin (n+5)) 3
    have q := eqDepth W 0 2 1
    simp only [price,K,Force.valid,depth]
    omega
  have g : Pf D (claim w' 0) (2^246+24) := by
    apply b.allI.allI.allI.allI.enlarge _ le_rfl
    have u := testDepth W 4 3 2 1 0
    simp only [price,K,depth]
    omega
  apply g.impI.allI.enlarge _ le_rfl
  have u := claimDepth w' 0
  have v := claimDepth (w'.map Fin.succ) 0
  simp only [price,E,earlier,K,depth]
  omega

theorem progress (r : CheckRules Γ w) (s : GroundNaturals Γ) :
    Pf Γ (stage w) (2^246+30) := progressOf (ChecksOnly.ofNumeric r) s.ext

def predicate : HF.Formula 4 := claim ⟨1,2,3⟩ 0
def ax : HF.Formula 0 := close (inductionF predicate)
def augment (Ω : List (HF.Formula 1)) := closedAtInput ax :: Ω

theorem predDepth : depth predicate ≤ 444 := claimDepth ..

theorem insert {Ω : List (HF.Formula 1)} (s : Background Ω) : Background (augment Ω) :=
  s.consClosed (Foundation.ordinary predicate (by decide)
    (predDepth.trans (by decide))) le_rfl le_rfl

theorem runOf (r : ChecksOnly Γ w)
    (s : Order.closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (law : Order.closed n ax ∈ Γ) :
    Pf Γ (allChecks w) (2^246+31) := by
  let f := SetArithmetic.three w.carrier w.order w.names
  have h := reopenAt (p:=inductionF predicate) f
    (by rw [depth_induction]; have := predDepth; omega) law
  simp only [inductionF,progressiveF,beforeF,predicate,rename,renClaim] at h
  have k : Pf Γ ((stage w).imp (allChecks w)) 6 := h
  exact ap k (progressOf r s)

theorem run (r : CheckRules Γ w) (s : GroundNaturals Γ) (law : Order.closed n ax ∈ Γ) :
    Pf Γ (allChecks w) (2^246+31) := runOf (ChecksOnly.ofNumeric r) s.ext law

end Q5Bounds.Frontend.SetProof.Search.Reflection.Same
end
