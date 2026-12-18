import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedGraphLit
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailNativeCases

/-! # Recovering the operands of a bounded comparison

The register graph has a common equality witness. For a literal,
cut the graph into the context to reuse the numerical reading proof.
Pair transport uses a single congruence at the maximum of the two
input heights.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Strong (Pf ap pad)
open SetArithmetic (rename three Slots)
open MatrixEval (Arg)
open MatrixEval.Limited (wks top graph)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MP.Witness.Reach (Base)
open private Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m d e : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z u v : Fin n}

theorem openRegister (A : Base Γ) (j : Nat) (i : Variable B N)
    (h : ρ j = .bvar i) (v : f (s.bound i) = y)
    (t : Pf Γ (test s.bind (Fin.cases x f) (graph (wks ρ) top (.var j))) 0) :
    Pf Γ (.eq x y) (2^225) := by
  rw [test,MatrixEval.Limited.graph,wks,h] at t
  change Pf Γ (rename (Fin.cases x f) (SetArithmetic.formula ArithmeticPath.canonical
    s.bind (.equal (.bvar (.there i)) (.bvar .here)))) _ at t
  rw [SetArithmetic.formula,varGraph,varGraph] at t
  subst y
  have eq := Trail.Native.equalAt (x:=f (s.bound i)) (y:=x) A.eq t
  exact pad (Order.AtRank.symm (by decide) A.eq eq) (by decide)

theorem openLiteral (A : Base Γ) (j : Nat) (hj : j ≤ 31)
    (t : Pf Γ (test s.bind (Fin.cases x f) (graph (wks ρ) top (.lit j))) 0) :
    Pf Γ (numeralF x j) (2^225) := by
  let P := test s.bind (Fin.cases x f) (graph (wks ρ) top (.lit j))
  have read := literalRead (s:=s) (f:=f) (ρ:=ρ) (x:=x) (d:=0)
    (A.map (Force.addContext Γ P)) hj (AddSeed.get List.mem_cons_self)
  have k : Pf (P :: Γ) (numeralF x j) 9048 := read.enlarge (by decide) le_rfl
  exact pad (k.inlineProof t) (by decide)

theorem shiftPair (A : Base Γ) (p : Pf Γ (pairF x y z) 0)
    (l : Pf Γ (.eq x u) d) (r : Pf Γ (.eq y v) e) :
    Pf Γ (pairF u v z) (max d e + 2^220) := by
  have a : Order.AtRank.Agree Strong.K Γ (three x y z) (three u v z) (max d e+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨pad l (by omega),pad (Order.AtRank.symm (by decide) A.eq l) (by omega)⟩
    · exact ⟨pad r (by omega),pad (Order.AtRank.symm (by decide) A.eq r) (by omega)⟩
    have g := Order.AtRank.refl (k:=Strong.K) (by decide) A.eq z
    exact ⟨pad g (by omega),pad g (by omega)⟩
  have h := Order.AtRank.congr A.eq (pairF 0 1 2)
    (by rw [Commutative.pairDepth]; decide) _ _ a (by omega)
  rw [Line.rename_pair,Line.rename_pair,Commutative.pairDepth] at h
  exact pad (ap h p) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end
