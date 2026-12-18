import Q5Bounds.Q5.Lower.Frontend.CodeTermRules

/-! # Conversion of two-witness graphs from their restrictions to numeral inputs -/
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

open SetArithmetic (rename)
open Line.CheckChild (project pairI exI assume)

def symbol : Guards.Op → HF.Formula 3
  | .add => S.add
  | .mul => S.mul

/-- The two local assumptions speak only about canonical input names.
The output may be any hereditary name in an extension of the input context. -/
def Binary (op : Guards.Op) : Prop :=
  ∀ {F : Ctx} {Γ : Assumptions F} {d : Nat} {u : Raw F} (r t : Num F), Extension Γ d →
    G Γ u d → G Γ (nu r) d → G Γ (nu t) d →
    Compare Γ (Line.read (symbol op) (three (nu r) (nu t) u))
      (nameEquality u (nu (op.eval r t))) budget (d+4096)

variable {op : Guards.Op}

theorem binaryOutAt {r t : Num F} (law : Binary op) (h : Extension Γ d) (g : G Γ u d)
    (mx : Move Γ x (nu r) d) (my : Move Γ y (nu t) d)
    (room : 1024 + 4*depth (symbol op) ≤ budget)
    (p : Deduction Γ (Line.read (symbol op) (three x y u)) budget e) :
    E Γ u (nu (op.eval r t)) (max (d+16*depth (symbol op)) e + 4099) := by
  have z := transport (symbol op) (h.raise (Nat.le_add_right _ 2))
    (threeMoves (mx.raise (by omega)) (my.raise (by omega)) (same h g)) room
  have f := (law r t h g mx.right my.right).read
  exact (applyImp f (applyImp z.read p)).enlarge le_rfl (by omega)

abbrev inner (op : Guards.Op) (s : Slots B [] n) (z : Fin n) (a b : Arg B) :=
  andF (graphAt s.up.up 1 a) (andF (graphAt s.up.up 0 b)
    (rename (three 1 0 z.succ.succ) (symbol op)))
abbrev binary (op : Guards.Op) (s : Slots B [] n) (z : Fin n) (a b : Arg B) :=
  ex (ex (inner op s z a b))

theorem binaryDepth (op : Guards.Op) (s : Slots B [] n) (z : Fin n) (a b : Arg B) :
    depth (binary op s z a b) =
      max (depth (graphAt s.up.up 1 a))
        (max (depth (graphAt s.up.up 0 b)) (depth (symbol op) + 1)+2+1)+2+3+3 := by
  rw [binary,depth_ex,depth_ex,inner,depth_and,depth_and,depth_rename]

theorem binaryBody {w₂ : Fin (n+2) → Raw F} (law : Binary op) (l : At a) (r : At b)
    (m : Match Γ s.up.up w₂ σ d) (z : Fin n)
    (room : 1024 + 4*depth (binary op s z a b) ≤ budget)
    (g : G Γ (w₂ z.succ.succ) d) (g₁ : G Γ (w₂ 1) d) (g₂ : G Γ (w₂ 0) d)
    (t : Deduction Γ (Line.read (inner op s z a b) w₂) budget 0) :
    E Γ (w₂ z.succ.succ) (nu (op.eval (value σ a) (value σ b)))
      (d+16*depth (binary op s z a b)+8112) := by
  have h := binaryDepth op s z a b
  obtain ⟨t₁,t₂⟩ := Line.CheckChild.project (p:=graphAt s.up.up 1 a) (q:=andF (graphAt s.up.up 0 b) (rename (three 1 0 z.succ.succ) (symbol op))) (by rw [depth_and,depth_and,depth_rename]; omega) t
  obtain ⟨t₃,t₄⟩ := Line.CheckChild.project (by rw [depth_and,depth_rename]; omega) t₂
  rw [Line.read_rename,SetArithmetic.three_map] at t₄
  let j := max (d+4+16*depth (symbol op)) (0+8+8+4)+4099
  let k := max (max (d+2+16*depth (graphAt s.up.up 0 b)+8192) (0+8+8+2)) j + 7
  refine (withOperand (e:=k) l m 1 (by omega) g₁ t₁ ?_).enlarge le_rfl (by unfold k j; omega)
  intro mx
  let x := w₂ 1
  let y := nu (value σ a)
  have q := (m.weaken (guard y)).weaken (nameEquality x y)
  apply withOperand (e:=j) r q 0 (by omega) ((g₂.weaken _).weaken _) ((t₃.weaken _).weaken _)
  intro my
  exact binaryOutAt law ((q.context.weaken _).weaken _)
    ((((g.weaken _).weaken _).weaken _).weaken _) ((mx.weaken _).weaken _) my
    (by omega) ((((t₄.weaken _).weaken _).weaken _).weaken _)

theorem shiftResult (op : Guards.Op) (σ : Sub B F) (a b : Arg B) :
    old (nu (op.eval (value σ a) (value σ b))) =
      nu (op.eval (value (Translation.raised .raw σ) a) (value (Translation.raised .raw σ) b)) := by
  rw [shiftValue,shiftValue]
  cases op <;> rfl

theorem binaryOut (law : Binary op) (l : At a) (r : At b)
    (m : Match Γ s w σ d) (z : Fin n)
    (room : 1024 + 4*depth (binary op s z a b) ≤ budget)
    (g : G Γ (w z) d) (t : Deduction Γ (Line.read (binary op s z a b) w) budget 0) :
    E Γ (w z) (nu (op.eval (value σ a) (value σ b)))
      (d+16*depth (binary op s z a b)+8190) := by
  let p := inner op s z a b
  let P := Line.read (ex p) (Link.Accept.push w)
  let Q := Line.read p (Link.Accept.push (Link.Accept.push w))
  let τ : Sub B (.raw::F) := Translation.raised .raw σ
  have m₁ := inBranch m P
  have m₂ := inBranch m₁ Q
  have f := binaryBody law l r m₂ z room (liftedGuard (liftedGuard g P) Q)
    (liftedGuard (upperGuard P) Q) (upperGuard Q) (assume .here)
  have hi : 1024+4*depth (ex p) ≤ budget := by
    change 1024+4*depth (ex (ex p)) ≤ budget at room
    rw [depth_ex] at room; omega
  have h : Deduction (branch Γ P) (Line.read (ex p) (Link.Accept.push w)) budget 0 := assume .here
  have j := useEx (x:=old (w z)) (y:=nu (op.eval (value τ a) (value τ b)))
    (e:=d+3+3+16*depth (binary op s z a b)+8112) hi h (by rw [shiftResult]; exact f)
  have q := useEx (x:=w z) (y:=nu (op.eval (value σ a) (value σ b)))
    (e:=max 0 (d+3+3+16*depth (binary op s z a b)+8112)+24) room t (by rw [shiftResult]; exact j)
  exact q.enlarge le_rfl (by omega)

theorem binaryIn (law : Binary op) (l : At a) (r : At b)
    (m : Match Γ s w σ d) (z : Fin n)
    (room : 1024 + 4*depth (binary op s z a b) ≤ budget)
    (g : G Γ (w z) d) (t : E Γ (w z) (nu (op.eval (value σ a) (value σ b))) 0) :
    Deduction Γ (Line.read (binary op s z a b) w) budget
      (d+16*depth (binary op s z a b)+8190) := by
  have h := binaryDepth op s z a b
  let x := nu (value σ a)
  let y := nu (value σ b)
  let Δ := guard y :: guard x :: Γ
  let w₂ : Fin (n+2) → Raw F := Fin.cases y (Fin.cases x w)
  have u : G Γ x (d+depth (graphAt s.up.up 1 a)) := m.guards.term s.up.up 1 a
  have v : G (guard x::Γ) y (d+depth (graphAt s.up.up 0 b)+1) :=
    (m.guards.term s.up.up 0 b).weaken _
  have gx : G Δ x (d+2) := assume (.there .here)
  have gy : G Δ y (d+2) := assume .here
  have m₂ := ignore (ignore ((m.weaken (guard x)).weaken (guard y)) x) y
  have ra := atName l m₂ 1 (by omega) rfl gx
  have rb := atName r m₂ 0 (by omega) rfl gy
  have f := (law (value σ a) (value σ b) m₂.context ((g.weaken _).weaken _) gx gy).write
  have k : Deduction Δ (Line.read (rename (three 1 0 z.succ.succ) (symbol op)) w₂) budget
      (max (d+2+4096) (0+2)+1) := by
    rw [Line.read_rename,SetArithmetic.three_map]
    exact applyImp f ((t.weaken _).weaken _)
  have p := pairI (by rw [depth_and,depth_rename]; omega) rb k
  have q := pairI (by rw [depth_and,depth_and,depth_rename]; omega) ra p
  have j := exI (by rw [depth_ex,depth_and,depth_and,depth_rename]; omega) gy q
  have i := exI (by change 34+4*depth (binary op s z a b) ≤ budget; omega) gx j
  have e := smallRead _ w room
  exact (cut (guardPrice _) e u (cut (guardPrice _) e v i)).enlarge le_rfl (by omega)

theorem binaryCompare (law : Binary op) (l : At a) (r : At b)
    (m : Match Γ s w σ d) (z : Fin n)
    (room : 1024 + 4*depth (binary op s z a b) ≤ budget)
    (g : G Γ (w z) d) :
    Compare Γ (Line.read (binary op s z a b) w) (nameEquality (w z)
      (nu (op.eval (value σ a) (value σ b)))) budget (d+16*depth (binary op s z a b)+8192) := by
  have p := smallRead _ w room
  have q := eqPrice (w z) (nu (op.eval (value σ a) (value σ b)))
  refine ⟨p,q,?_,?_⟩
  · exact (introAt p q (binaryOut law l r (m.weaken _) z room (g.weaken _) (assume .here))).enlarge
      le_rfl (by omega)
  · exact (introAt q p (binaryIn law l r (m.weaken _) z room (g.weaken _) (assume .here))).enlarge
      le_rfl (by omega)

end Q5Bounds.Frontend.SetProof.GroundMatrix.Terms
end
