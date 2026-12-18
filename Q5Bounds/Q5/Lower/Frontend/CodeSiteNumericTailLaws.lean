import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTailGuards

/-! # Checking the singleton table against every numerical scan law

The deductions below are open in the slot W and all its future renamings.
A guard contributes a hypothesis, so each row only needs to point to the
pair and numeral graphs actually used in its verification.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Strong (Pf K pad carry ap get extra)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (Address)
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {W w z a y i r t U x b p h l u v : Fin n}
  {P Q : HF.Formula n}

private theorem head : Valid 0 headLaw := by
  refine Valid.block (n:=1) (k:=6) (W:=0) ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  exact Valid.head 4 List.mem_cons_self

private theorem zero : Valid 0 zeroLaw := by
  refine Valid.block (n:=1) (k:=5) (W:=0) ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  exact Valid.function 3 4 (.tail _ List.mem_cons_self) List.mem_cons_self

private theorem tail : Valid 0 tailLaw := by
  refine Valid.block (n:=1) (k:=10) (W:=0) ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  exact Valid.tail 8 7 6 9
    (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
    (.tail _ (.tail _ List.mem_cons_self))

private theorem next : Valid 0 nextLaw := by
  refine Valid.block (n:=1) (k:=9) (W:=0) ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  exact Valid.function 6 3 (.tail _ (.tail _ (.tail _ List.mem_cons_self))) List.mem_cons_self

private theorem constant (v : Bool) : Valid 0 (constLaw v) := by
  refine Valid.block (n:=1) (k:=6) (W:=0) ?_
  refine Valid.skip ?_
  refine Valid.skip ?_
  refine Valid.skip ?_
  refine Valid.skip ?_
  exact Valid.formula _ _ _ _ _

private theorem neg : Valid 0 negLaw := by
  refine Valid.block (n:=1) (k:=6) (W:=0) ?_
  refine Valid.skip ?_
  refine Valid.skip ?_
  refine Valid.skip ?_
  exact Valid.formula _ _ _ _ _

private theorem gate (v : GateKind) : Valid 0 v.rowLaw := by
  refine Valid.block (n:=1) (k:=8) (W:=0) ?_
  refine Valid.skip ?_
  refine Valid.skip ?_
  refine Valid.skip ?_
  refine Valid.skip ?_
  exact Valid.formula _ _ _ _ _

private theorem add : Valid 0 Rest.addLaw := by
  refine Valid.block (n:=1) (k:=10) (W:=0) ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  exact Valid.function 4 1 (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) List.mem_cons_self

private theorem mul : Valid 0 Rest.mulLaw := by
  refine Valid.block (n:=1) (k:=11) (W:=0) ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  exact Valid.function 5 1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    List.mem_cons_self

private theorem eq : Valid 0 Rest.eqLaw := by
  refine Valid.block (n:=1) (k:=10) (W:=0) ?_
  unfold Rest.eqBody
  refine Valid.guards _ ?_
  exact Valid.formula _ _ _ _ _

private theorem lt : Valid 0 Rest.ltLaw := by
  refine Valid.block (n:=1) (k:=23) (W:=0) ?_
  unfold Rest.ltBody
  refine Valid.guards _ ?_
  exact Valid.formula _ _ _ _ _

private theorem some : Valid 0 Rest.someLaw := by
  refine Valid.block (n:=1) (k:=28) (W:=0) ?_
  unfold Rest.someBody
  refine Valid.guards _ ?_
  exact Valid.formula _ _ _ _ _

private theorem all : Valid 0 Rest.allLaw := by
  refine Valid.block (n:=1) (k:=29) (W:=0) ?_
  unfold Rest.allBody
  refine Valid.guards _ ?_
  exact Valid.formula _ _ _ _ _

private theorem truth : Valid 0 (HF.Formula.imp (.bot : HF.Formula 1) .bot) := by
  refine Valid.imp ?_
  constructor
  intro m Δ g B h
  exact done (h _ List.mem_cons_self |> fun v => pad v (Nat.zero_le _))

theorem test : Valid 0 (combined Rest.rest) := by
  have initial : Valid 0 basic := (head.and zero).and ((constant true).and (constant false))
  have last : Valid 0 Rest.rest :=
    add.and (mul.and (eq.and (lt.and (some.and (all.and truth)))))
  exact initial.and (tail.and (next.and (neg.and ((gate .both).and ((gate .either).and
    ((gate .arrow).and ((gate .iff).and last)))))))

theorem Valid.binding {p : HF.Formula 1} (checked : Valid 0 p) (size : depth p ≤ 1000)
    (A : Base Γ) (C : Row.MP.Context Γ U) : BindingLaw Γ p := by
  intro m Δ g e z w a y i r t W nz zero _ _ _ stack _ addr row
  have B : Seed Δ W := ⟨A.map e,g U,C.map e,z,w,a,y,i,r,t,nz,zero,stack,addr,row⟩
  have ok := checked.run (fun _ => W) B (by simp)
  exact pad (ok (by rw [depth_rename];omega)) (by omega)

theorem singleton (A : Base Γ) (C : Row.MP.Context Γ U) :
    BindingLaw Γ (combined Rest.rest) :=
  test.binding (combinedSize (Rest.small.trans (by decide))) A C

theorem forBook {G : HF.Formula 1} {s : Fin 6 → Fin n} (B : Tag.Book Γ G s) :
    BindingLaw Γ (combined Rest.rest) :=
  singleton B.basis (Row.Rejection.Gate.baseContext B.basis B.ground)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Initial
end
