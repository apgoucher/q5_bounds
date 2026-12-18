import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedGraph
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedCapOp
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedArithOp

/-! # Binary expressions inside a bounded comparison

The parent graph introduces x, then y, below their own bounds.
Both saved judgments may be used again to certify the output bound
because extending the slot map preserves every earlier expression.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open AddSeed (Pf get ap pad extra)
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_ex depth_rename)
open MatrixEval (Arg E shift Op)
open MatrixEval.Limited (bound wks top prev graph exLt cap)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open Search.Reflection (valueAt)
open MP.Witness.Reach (Base)
open Trail (Fits)
open private Search.Reflection.reindex from Q5Bounds.Q5.Lower.Frontend.CodeSearchTermRename
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
local notation "S" => ArithmeticPath.canonical
variable {B : SortContext sig} {n m d e : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z : Fin n} {a b : E}

open MatrixEval.Limited (operation)

/- Both bounded evaluators use the same binary operation. Evaluate at the
scanner's depth allowance and narrow the output using the given bound. -/
structure ScanValue (Γ : List (HF.Formula n)) (s : Slots B [] m)
    (f : Fin m → Fin n) (ρ : Nat → Arg B) (a : E) (x : Fin n) (d : Nat) : Prop where
  num : AddSeed.Pf Γ (number x) 512
  size : depth (Calc.ceiling s f (bound ρ a)) ≤ 12328
  guard : AddSeed.Pf Γ (ltGraph x (Calc.ceiling s f (bound ρ a))) d
  body : Fits Γ (test s.bind (Fin.cases x f) (graph (wks ρ) top a)) d

theorem ScanValue.small (v : Value Γ s f ρ a x d) (h : d ≤ e) : ScanValue Γ s f ρ a x e :=
  ⟨v.num,v.size.trans (by decide),AddSeed.pad v.guard h,v.body.pad h⟩

theorem ScanValue.into {p : MatrixEval.Limited.Form (N::B)} (v : ScanValue Γ s f ρ a x d)
    (h : Fits Γ (test s.bind (Fin.cases x f) p) e) :
    Fits Γ (test s f (exLt (bound ρ a) ((graph (wks ρ) top a).conj p)))
      (max 512 (max d (max d e + 24)+24)+36) :=
  Calc.introBound v.num v.guard (v.body.and h)

private theorem ScanValue.hyp (v : ScanValue Γ s f ρ a x d) (p : HF.Formula n) :
    ScanValue (p :: Γ) s f ρ a x d :=
  ⟨extra p v.num,v.size,extra p v.guard,fun h => Strong.extra p (v.body h)⟩

private theorem ScanValue.forget {k : Nat} {p : HF.Formula n} (v : ScanValue (p :: Γ) s f ρ a x d)
    (nx : Pf Γ (number x) 512) (t : Pf Γ p e) (cost : e+d ≤ k) :
    ScanValue Γ s f ρ a x k :=
  ⟨nx,v.size,pad (v.guard.inlineProof t) cost,
    fun h => Strong.pad ((v.body h).inlineProof (t.enlarge (by decide) le_rfl)) cost⟩

private theorem scanBody (o : Op) (A : Base Γ) (p : Pf Γ (equation o x y z) 0)
    (l : ScanValue Γ s.bind (Fin.cases z f) (wks ρ) a x d)
    (r : ScanValue Γ s.bind.bind (Fin.cases x (Fin.cases z f)) (wks (wks ρ)) b y e) :
    Fits Γ (test s.bind (Fin.cases z f) (graph (wks ρ) top (.bin o a b)))
      (max (max d e) (2^222)+168) := by
  have op : Fits Γ (test s.bind.bind.bind (Fin.cases y (Fin.cases x (Fin.cases z f)))
      (operation prev top (shift (shift top)) o)) (2^222) := by
    unfold test
    change Fits Γ (rename _ (SetArithmetic.formula S s.bind.bind.bind
      (operation (.bvar (.there .here)) (.bvar .here)
        (.bvar (.there (.there .here))) o))) _
    cases o with
    | add =>
      rw [operationAdd,addOpMap]
      exact Trail.done ((addOpFrom A.facts l.num r.num p).enlarge (by decide) le_rfl)
    | mul =>
      rw [operationMul,mulOpMap]
      exact Trail.done ((mulOpFrom A.facts l.num r.num p).enlarge (by decide) le_rfl)
    | pair =>
      rw [operationPair,pairOpMap]
      exact Trail.done ((pairOpFrom A.facts l.num r.num p).enlarge (by decide) le_rfl)
  rw [MatrixEval.Limited.graph]
  exact (l.into (r.into op)).pad (by omega)

theorem ScanValue.binary (o : Op) (A : Base Γ) (nz : Pf Γ (number z) 512) (p : Pf Γ (equation o x y z) 0)
    (l : ScanValue Γ s.bind (Fin.cases z f) (wks ρ) a x d)
    (r : ScanValue Γ s.bind.bind (Fin.cases x (Fin.cases z f)) (wks (wks ρ)) b y e)
    (sm : depth (ceiling s f (cap (bound ρ a) (bound ρ b))) ≤ 12328) :
    ScanValue Γ s f ρ (.bin o a b) z (max (max d e) (2^228)+160000) := by
  refine ⟨nz,sm,?_,(scanBody o A p l r).pad (by omega)⟩
  have lg := l.guard
  have rg := r.guard
  have sl := l.size
  have sr := r.size
  rw [slide,ignore] at lg sl
  rw [slide,ignore,slide,ignore] at rg sr
  exact Cap.Scan.nodeGuard (s:=Search.Reflection.reindex s f) (a:=bound ρ a) (b:=bound ρ b)
    A l.num nz p lg rg sl sr sm

/-- Discharge a stored equation by cutting it into the binary rule. -/
theorem ScanValue.fromRow (o : Op) (A : Base Γ) (nz : Pf Γ (number z) 512)
    (eq : Pf Γ (equation o x y z) 48)
    (l : ScanValue Γ s.bind (Fin.cases z f) (wks ρ) a x d)
    (r : ScanValue Γ s.bind.bind (Fin.cases x (Fin.cases z f)) (wks (wks ρ)) b y e)
    (sm : depth (ceiling s f (cap (bound ρ a) (bound ρ b))) ≤ 12328) :
    ScanValue Γ s f ρ (.bin o a b) z (max (max d e) (2^228)+160048) := by
  let p := equation o x y z
  have h := ScanValue.binary o (A.map (Force.addContext Γ p)) (extra p nz)
    (get List.mem_cons_self) (l.hyp p) (r.hyp p) sm
  exact h.forget nz eq (by omega)

theorem binaryBody (o : Op) (A : Base Γ) (p : Pf Γ (equation o x y z) 0)
    (l : Value Γ s.bind (Fin.cases z f) (wks ρ) a x d)
    (r : Value Γ s.bind.bind (Fin.cases x (Fin.cases z f)) (wks (wks ρ)) b y e) :
    Fits Γ (test s.bind (Fin.cases z f) (graph (wks ρ) top (.bin o a b)))
      (max (max d e) (2^222)+168) := by
  exact scanBody o A p (ScanValue.small l le_rfl) (ScanValue.small r le_rfl)

theorem Value.binary (o : Op) (A : Base Γ) (nz : Pf Γ (number z) 512) (p : Pf Γ (equation o x y z) 0)
    (l : Value Γ s.bind (Fin.cases z f) (wks ρ) a x d)
    (r : Value Γ s.bind.bind (Fin.cases x (Fin.cases z f)) (wks (wks ρ)) b y e)
    (sm : depth (ceiling s f (cap (bound ρ a) (bound ρ b))) ≤ 1800) :
    Value Γ s f ρ (.bin o a b) z (max (max d e) (2^228)+160000) := by
  have v := ScanValue.binary o A nz p (ScanValue.small l le_rfl) (ScanValue.small r le_rfl)
    (sm.trans (by decide))
  exact ⟨nz,sm,v.guard,v.body⟩

theorem pairBody (A : Base Γ) (pair : Pf Γ (pairF x y z) 0)
    (l : Value Γ s.bind (Fin.cases z f) (wks ρ) a x d)
    (r : Value Γ s.bind.bind (Fin.cases x (Fin.cases z f)) (wks (wks ρ)) b y e) :
    Fits Γ (test s.bind (Fin.cases z f) (graph (wks ρ) top (.bin .pair a b)))
      (max (max d e) (2^222)+168) :=
  binaryBody .pair A pair l r

theorem Value.pair (A : Base Γ) (nz : Pf Γ (number z) 512) (p : Pf Γ (pairF x y z) 0)
    (l : Value Γ s.bind (Fin.cases z f) (wks ρ) a x d)
    (r : Value Γ s.bind.bind (Fin.cases x (Fin.cases z f)) (wks (wks ρ)) b y e)
    (sm : depth (ceiling s f (cap (bound ρ a) (bound ρ b))) ≤ 1800) :
    Value Γ s f ρ (.bin .pair a b) z (max (max d e) (2^228)+160000) :=
  Value.binary .pair A nz p l r sm

theorem Value.add (A : Base Γ) (nz : Pf Γ (number z) 512) (p : Pf Γ (plus x y z) 0)
    (l : Value Γ s.bind (Fin.cases z f) (wks ρ) a x d)
    (r : Value Γ s.bind.bind (Fin.cases x (Fin.cases z f)) (wks (wks ρ)) b y e)
    (sm : depth (ceiling s f (cap (bound ρ a) (bound ρ b))) ≤ 1800) :
    Value Γ s f ρ (.bin .add a b) z (max (max d e) (2^228)+160000) :=
  Value.binary .add A nz p l r sm

theorem Value.mul (A : Base Γ) (nz : Pf Γ (number z) 512) (p : Pf Γ (prodF x y z) 0)
    (l : Value Γ s.bind (Fin.cases z f) (wks ρ) a x d)
    (r : Value Γ s.bind.bind (Fin.cases x (Fin.cases z f)) (wks (wks ρ)) b y e)
    (sm : depth (ceiling s f (cap (bound ρ a) (bound ρ b))) ≤ 1800) :
    Value Γ s f ρ (.bin .mul a b) z (max (max d e) (2^228)+160000) :=
  Value.binary .mul A nz p l r sm

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end
