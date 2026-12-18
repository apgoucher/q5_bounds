import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLiteral
import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagReadRegister
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedInvertArith
import Q5Bounds.Q5.Lower.SubstUnaryReject

/-! # Recovering the successor equation on a unary line

The two bound registers can be arbitrarily far below the latest
witness. The same proof handles the arity in the generalisation
branch and the auxiliary field in the strengthening branch.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open Strong (Pf pad get carry ap extra fit)
open SetArithmetic (rename two)
open GraphKit (depth depth_and)
open MP.Witness.Reach (Base)
open MatrixEval (P)
open MatrixEval.RejectPath.Unary (shapeTest)
open Item1SchemaChallenge (sig)
open Trail (Fits Stage)
variable {n m : Nat} {Γ : List (HF.Formula n)}
  {L Z X l D M i h k u c d v x y a r b e : Fin n}
  {B : SortContext sig} {t : Stage B m} {f : Fin m → Fin n}

private theorem transport (A : Base Γ) (u : Pf Γ (.eq x a) (2^225))
    (v : Pf Γ (.eq y b) 0) (s : Pf Γ (successor x y) 0) :
    Pf Γ (successor a b) (2^226) := by
  have w : Order.AtRank.Agree Strong.K Γ (two x y) (two a b) (2^225+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)
    · exact ⟨pad u (by decide),Order.AtRank.symm (by decide) A.eq u⟩
    exact ⟨pad v (by decide),pad (Order.AtRank.symm (by decide) A.eq v) (by decide)⟩
  have q := Order.AtRank.congr A.eq (successor 0 1) (of_decide_eq_true rfl) _ _ w (by decide)
  exact pad (ap q s) (of_decide_eq_true rfl)

theorem wrongStep {i j : Nat} (A : Base Γ)
    (reg : Flag.Register t f i x) (reg2 : Flag.Register t f j y)
    (no : Pf Γ ((successor x y).imp .bot) 0) :
    Fits Γ ((t.view f (.eq (.var j) (.bin .add (.var i) (.lit 1)))).imp .bot) (2^236) := by
  let C := t.view f (.eq (.var j) (.bin .add (.var i) (.lit 1)))
  intro size
  change depth (C.imp .bot) ≤ _ at size
  rw [depth] at size
  have sm : depth C ≤ 2^245 := by omega
  have e := Force.addContext Γ C
  obtain ⟨z,hz,hy⟩ := reg2
  have v : Flag.Read.Reg t.slots f t.reg i x := reg
  have bad : Pf (C :: Γ) .bot (2^226+1+2^227+2^230) := by
    refine Calc.readTest (s:=t) (f:=f) (a:=.bin .add (.var i) (.lit 1))
      (A.map e) j z hz hy (get List.mem_cons_self) sm le_rfl ?_
    intro l Δ g p a b eq right good
    refine Calc.openSucc (a:=.var i) (A.map (Force.comp e p)) right good ?_
    intro m Θ k q w sw var _
    have ext := Force.comp e (Force.comp p q)
    have ctx := A.map ext
    have r := (v.push g a).push k (k b)
    obtain ⟨r,hr,vr⟩ := r
    have wx := Calc.openRegister ctx i r hr vr var
    have h := transport ctx wx (b:=k (g y)) (carry q eq) sw
    exact ap (carry ext no) h
  apply bad.impI.enlarge _ (by decide)
  simp only [price,depth,Strong.K]
  omega

private theorem firstWrong {α β γ δ : HF.Formula n}
    (tag : Fits Γ α (2^230)) (bad : Fits Γ (β.imp .bot) (2^236)) :
    Fits Γ ((andF (α.imp (andF β γ)) δ).imp .bot) (2^238) := by
  intro sz
  let C := andF (α.imp (andF β γ)) δ
  have size : price C ≤ Strong.K ∧ price (andF β γ) ≤ Strong.K ∧
      price (C.imp .bot) ≤ Strong.K ∧ depth α ≤ 2^245 ∧ depth (β.imp .bot) ≤ 2^245 := by
    simp only [price,Strong.K,C,depth,depth_and] at sz ⊢
    omega
  obtain ⟨sc,sp,sr,sa,sb⟩ := size
  have h : Pf (C :: Γ) C 0 := get List.mem_cons_self
  have q := (ap (h.left sc) (extra C (tag sa))).left sp
  exact (ap (extra C (bad sb)) q).impI.enlarge (max_le le_rfl sr) (by decide)

theorem wrong29 (A : Base Γ) (nk : AddSeed.Pf Γ (number k) 0)
    (tag : Pf Γ (numeralF k 29) 0)
    (no : Pf Γ ((successor c d).imp .bot) 0) :
    Fits Γ ((stage.view (slots L Z X l D M i h k u c d v x y a r) shapeTest).imp .bot)
      (2^238) := by
  let f := slots L Z X l D M i h k u c d v x y a r
  have src : Flag.Register stage f 9 c := ⟨.there (.there (.there (.there (.there (.there (.here)))))),rfl,rfl⟩
  have dst : Flag.Register stage f 10 d := ⟨.there (.there (.there (.there (.there (.here))))),rfl,rfl⟩
  have kt : Fits Γ (stage.view f (.eq (.var 7) (.lit 29))) (2^230) :=
    tagLiteral A 29 (by decide) nk tag
  exact firstWrong (γ:=stage.view f (.eq (.var 22) (.lit 9)))
    (δ:=stage.view f (.imp (.eq (.var 7) (.lit 30))
      (.eq (.var 22) (.bin .add (.var 9) (.lit 1))))) kt (wrongStep A src dst no)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
end
