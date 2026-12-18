import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedPairTo

/-! # Reading and writing the bounded addition and product tests

Both tests introduce an output slot and two input slots. Recover the
three equations before transporting the underlying arithmetic relation.
This treats repeated inputs and aliased outputs in exactly the same way.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open AddSeed (Pf ap pad)
open Values (carry fit)
open SetArithmetic (rename three Slots)
open GraphKit (depth depth_and depth_ex depth_rename)
open MP.Witness.Reach.Pure (openTwo)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MatrixEval.Limited (operation)
open private Line.rename_ex Line.rename_and Line.rename_prod Line.rename_plus Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.prodDepth Unpair.plusDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
variable {n m : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig}
  {P : HF.Formula 3} {x y z : Fin n}

private def ternary (P : HF.Formula 3) (x y z : Fin n) :=
  ex (andF (ex (ex (andF (.eq 1 x.succ.succ.succ)
    (andF (.eq 0 y.succ.succ.succ) (rename (three 1 0 2) P))))) (.eq 0 z.succ))

private theorem ternaryMap (f : Fin n → Fin m) (P : HF.Formula 3) (x y z : Fin n) :
    rename f (ternary P x y z) = ternary P (f x) (f y) (f z) := by
  rw [ternary,Line.rename_ex,Line.rename_and,Line.rename_ex,Line.rename_ex,Line.rename_and,
    Line.rename_and,Line.rename_comp,SetArithmetic.three_map]
  rfl

private theorem ternarySize (P : HF.Formula 3) (hp : depth P ≤ 130) (x y z : Fin n) :
    depth (ternary P x y z) ≤ 200 := by
  simp only [ternary,depth_ex,depth_and,depth,depth_rename]
  omega

private theorem ternaryFrom (A : Commutative.Facts Γ) (hp : depth P ≤ 130)
    (h : Pf Γ (rename (three x y z) P) 0) : Pf Γ (ternary P x y z) (2^222) := by
  have E := A.data.basis.env
  have b : Build Γ (ternary P x y z) AddSeed.K 132 := by
    apply Build.one (d:=120) z
    rw [Line.rename_and,Line.rename_ex,Line.rename_ex,Line.rename_and,Line.rename_and,
      Line.rename_comp,SetArithmetic.three_map]
    apply Build.and (d:=96) (e:=2) _ (done (E.refl z))
    apply Build.two (d:=72) x y
    rw [Line.rename_and,Line.rename_and,Line.rename_comp P,SetArithmetic.three_map]
    exact (done (E.refl x)).and ((done (E.refl y)).and (done (pad h (by decide : 0 ≤ 24))))
  exact pad (b (fit ((ternarySize P hp ..).trans (by decide)))) (by decide)

private theorem ternaryTo (A : Commutative.Facts Γ) (hp : depth P ≤ 130)
    (h : Pf Γ (ternary P x y z) 0) : Pf Γ (rename (three x y z) P) (2^222) := by
  have s := ternarySize P hp x y z
  unfold ternary at h s
  refine pad (read (T:=rename (three x y z) P) (e:=3500) h (s.trans (by decide))
    (by rw [depth_rename];omega) ?_) (by decide)
  intro Δ f u v
  rw [depth_ex,depth_and] at s
  refine pad (openTwo (T:=rename Fin.succ (rename (three x y z) P)) (e:=3000) u
    (by omega) (by rw [depth_rename,depth_rename];omega) ?_) (by decide)
  intro Θ g l r t
  have E := (A.map (Force.comp f g)).data.basis.env
  have a : Pf Θ (.eq 2 z.succ.succ.succ) 24 := carry g v
  have b : AddAdvance.Agree Θ (three 1 0 2) (three x.succ.succ.succ y.succ.succ.succ z.succ.succ.succ) 60 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨pad l (by decide),pad (E.symm l) (by decide)⟩
    · exact ⟨pad r (by decide),pad (E.symm r) (by decide)⟩
    exact ⟨pad a (by decide),pad (E.symm a) (by decide)⟩
  have c := AddAdvance.congrFull E P (by omega) _ _ b (by decide)
  rw [Line.rename_comp,Line.rename_comp,SetArithmetic.three_map]
  exact pad (ap c t) (by omega)

def addOp (x y z : Fin n) := ternary (plus 0 1 2) x y z

theorem addOpMap (f : Fin n → Fin m) (x y z : Fin n) :
    rename f (addOp x y z) = addOp (f x) (f y) (f z) :=
  ternaryMap f _ x y z

theorem addOpSize (x y z : Fin n) : depth (addOp x y z) ≤ 200 :=
  ternarySize (plus 0 1 2) (by rw [Unpair.plusDepth];decide) x y z

theorem operationAdd (s : Slots B [] n) (i j k : Variable B N) :
    SetArithmetic.formula ArithmeticPath.canonical s
      (operation (.bvar i) (.bvar j) (.bvar k) .add) =
    addOp (s.bound i) (s.bound j) (s.bound k) := by
  rw [operation,SetArithmetic.formula,MatrixEval.Limited.plus,varGraph,
    SetArithmetic.graph,varGraph,varGraph,addOp,ternary,Line.rename_plus]
  rfl

theorem addOpFrom (A : Commutative.Facts Γ)
    (_nx : Pf Γ (number x) 512) (_ny : Pf Γ (number y) 512)
    (h : Pf Γ (plus x y z) 0) : Pf Γ (addOp x y z) (2^222) := by
  apply ternaryFrom A (by rw [Unpair.plusDepth];decide)
  rw [Line.rename_plus]
  exact h

theorem addOpTo (A : Commutative.Facts Γ)
    (_nx : Pf Γ (number x) 512) (_ny : Pf Γ (number y) 512)
    (h : Pf Γ (addOp x y z) 0) : Pf Γ (plus x y z) (2^222) := by
  have w := ternaryTo A (P:=plus 0 1 2) (by rw [Unpair.plusDepth];decide) h
  rw [Line.rename_plus] at w
  exact w

def mulOp (x y z : Fin n) := ternary (prodF 0 1 2) x y z

theorem mulOpMap (f : Fin n → Fin m) (x y z : Fin n) :
    rename f (mulOp x y z) = mulOp (f x) (f y) (f z) :=
  ternaryMap f _ x y z

theorem mulOpSize (x y z : Fin n) : depth (mulOp x y z) ≤ 200 :=
  ternarySize (prodF 0 1 2) (by rw [Unpair.prodDepth];decide) x y z

theorem operationMul (s : Slots B [] n) (i j k : Variable B N) :
    SetArithmetic.formula ArithmeticPath.canonical s
      (operation (.bvar i) (.bvar j) (.bvar k) .mul) =
    mulOp (s.bound i) (s.bound j) (s.bound k) := by
  rw [operation,SetArithmetic.formula,MatrixEval.Limited.times,varGraph,
    SetArithmetic.graph,varGraph,varGraph,mulOp,ternary,Line.rename_prod]
  rfl

theorem mulOpFrom (A : Commutative.Facts Γ)
    (_nx : Pf Γ (number x) 512) (_ny : Pf Γ (number y) 512)
    (h : Pf Γ (prodF x y z) 0) : Pf Γ (mulOp x y z) (2^222) := by
  apply ternaryFrom A (by rw [Unpair.prodDepth];decide)
  rw [Line.rename_prod]
  exact h

theorem mulOpTo (A : Commutative.Facts Γ)
    (_nx : Pf Γ (number x) 512) (_ny : Pf Γ (number y) 512)
    (h : Pf Γ (mulOp x y z) 0) : Pf Γ (prodF x y z) (2^222) := by
  have w := ternaryTo A (P:=prodF 0 1 2) (by rw [Unpair.prodDepth];decide) h
  rw [Line.rename_prod] at w
  exact w

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
