import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCompute
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryExtraWrite
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryExtraFrame
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryExtraBound

/-! # The auxiliary scanner writes every row whose fields fit

Only labels zero and one test formula or term agreement in a
nonsubstitution table. All other labels can be written as soon as
the address fits. Each entry below remembers the expression used to
compute its coordinate and the bound on that coordinate.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open MatrixEval.Table (row plus)
open MatrixEval.Coding (pair)
open MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Calc (Tree avoids)
open Strong (Pf pad)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m j k d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}

theorem ExtraFrame.map (F : ExtraFrame Γ t f L R a b x y) (i : Force.extend g Γ Δ) :
    ExtraFrame Δ t (g ∘ f) (g L) (g R) (g a) (g b) (g x) (g y) := by
  obtain ⟨l,M,c,v,N,U,T,D,head,out,C,data⟩ := F.out
  obtain ⟨z,tree,hz⟩ := F.nz
  exact ⟨⟨g l,g M,g c,g v,g N,g U,g T,g D,head,out.map i,C.map i,data.map i⟩,
    F.radius.map i,F.ta.map i,F.tb.map i,F.tx.map i,F.ty.map i,⟨g z,tree.map i,Strong.carry i hz⟩⟩

theorem ExtraFrame.base (F : ExtraFrame Γ t f L R a b x y) : Base Γ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,out,_⟩ := F.out
  exact out.A

structure Field (Γ : List (HF.Formula n)) (t : Stage B m) (f : Fin m → Fin n)
    (R : Fin n) (α : E) (z : Fin n) : Prop where
  tree : Tree Γ t.slots f t.reg α z 3
  below : Pf Γ (.mem z R) (2^231+2^225)
  free : avoids 11 α

theorem Field.map (v : Field Γ t f R α z) (i : Force.extend g Γ Δ) :
    Field Δ t (g ∘ f) (g R) α (g z) :=
  ⟨v.tree.map i,Strong.carry i v.below,v.free⟩

theorem ExtraFrame.empty (F : ExtraFrame Γ t f L R a b x y) :
    ∃ z, Field Γ t f R (.lit 0) z := by
  obtain ⟨z,u,h⟩ := F.nz
  exact ⟨z,u,pad h (by decide), trivial⟩

theorem ExtraFrame.write (F : ExtraFrame Γ t f L R a b x y)
    (lo : 2 ≤ j) (hi : j ≤ 4) {w v : Fin n}
    (p : Field Γ t f R α z) (q : Field Γ t f R β w) (r : Field Γ t f R γ v) :
    Fits Γ (t.view f (row j α β γ)) (2^231+2^229) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,out,C,data⟩ := F.out
  exact out.extra lo hi p.tree q.tree r.tree p.free q.free r.free p.below q.below r.below C data

def consExpr := pair (.lit 1 : E) (pair (.var 16) (.var 17))
def succExpr := plus (.var 18) (.lit 1)
def freeExpr := pair (.lit 1 : E) (.var 16)
def appExpr := pair (.lit 2 : E) (pair (.var 16) (.lit 0))

theorem ExtraFrame.cons (F : ExtraFrame Γ t f L R a b x y) :
    Compute Γ t f consExpr 2 (2^225+(2^225+0+0)+2^225) :=
  Compute.pairing (Compute.lit (by decide)) (Compute.pairing (Compute.reg F.ta) (Compute.reg F.tb))

theorem ExtraFrame.next (F : ExtraFrame Γ t f L R a b x y) :
    Compute Γ t f succExpr 1 (2^225+2^225+0) :=
  Compute.adding (Compute.reg F.tx) (Compute.lit (by decide))

theorem ExtraFrame.fr (F : ExtraFrame Γ t f L R a b x y) :
    Compute Γ t f freeExpr 1 (2^225+0+2^225) :=
  Compute.pairing (Compute.lit (by decide)) (Compute.reg F.ta)

theorem ExtraFrame.app (F : ExtraFrame Γ t f L R a b x y) :
    Compute Γ t f appExpr 2 (2^225+(2^225+2^225+0)+2^225) :=
  Compute.pairing (Compute.lit (by decide)) (Compute.pairing (Compute.reg F.ta) (Compute.lit (by decide)))

theorem skipPremise (p : P) (h : Fits Γ (t.view f q) d) :
    Fits Γ (t.view f (.imp p q)) (d+2) :=
  Stage.arrow (fun size => Strong.extra _ (h size))

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
