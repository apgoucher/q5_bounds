import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedTreeCheck

/-! # The left operand of the inner pair is below the enclosing bound -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (pairF)
open AddSeed (Pf get pad extra)
open MatrixEval (Coding)
open Item1SchemaChallenge (sig)
open MP.Witness.Reach (Base)
variable {B : SortContext sig} {n m j k l : Nat} {Γ : List (HF.Formula n)}
  {f : Fin m → Fin n} {t : Trail.Stage B m} {x y a z R w : Fin n}

private theorem uniqueReg (s : Tree Γ t.slots f t.reg (.var j) x k)
    (h : Tree Γ t.slots f t.reg (.var j) a l) : x = a := by
  cases s with
  | reg u _ =>
    cases h with
    | reg v _ =>
      obtain ⟨i,u,rfl⟩ := u
      obtain ⟨j,v,rfl⟩ := v
      have eq := u.symm.trans v
      cases eq
      rfl

private theorem fromPairs (A : Base Γ)
    (nR : Pf Γ (number R) 512) (nz : Pf Γ (number z) 512)
    (nw : Pf Γ (number w) 512) (ny : Pf Γ (number y) 512)
    (outer : Pf Γ (pairF x w z) 48) (inner : Pf Γ (pairF a y w) 48)
    (small : Strong.Pf Γ (.mem z R) (2^231)) :
    Strong.Pf Γ (.mem a R) (2^231 + 2^225) := by
  let p := HF.Formula.mem z R
  have G := A.facts.map (Force.addContext Γ p)
  have l := (Commutative.pair G (extra p nw) (extra p outer)).2
  have r := (Commutative.pair G (extra p ny) (extra p inner)).1
  have s := MP.Strict.weakStrict G (extra p nz) (extra p nR) l (get (d:=0) List.mem_cons_self)
  have h := MP.Strict.weakStrict G (extra p nw) (extra p nR) r s
  exact (h.enlarge (by decide) (show _ ≤ 2^225 by decide)).inlineProof small

theorem Tree.firstLess (A : Base Γ)
    (tree : Tree Γ t.slots f t.reg (Coding.pair (.lit 1) (Coding.pair (.var 16) (.var 17))) z 3)
    (ta : Tree Γ t.slots f t.reg (.var 16) a 3)
    (nR : Pf Γ (number R) 512) (small : Strong.Pf Γ (.mem z R) (2^231)) :
    Strong.Pf Γ (.mem a R) (2^231 + 2^225) := by
  cases tree with
  | binary nz outer _ u =>
    cases u with
    | binary nw inner left right =>
      have eq := uniqueReg left ta
      subst a
      cases right with
      | reg _ ny => exact fromPairs A nR nz nw ny outer inner small

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end
