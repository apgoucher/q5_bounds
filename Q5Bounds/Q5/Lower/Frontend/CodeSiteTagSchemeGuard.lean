import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeWrite
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableReadGuard
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableTreeEval

/-! # Bounds extracted from the two-term guards of the schema scanner -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Strong (Pf get pad ap carry extra)
open MatrixEval (E)
open MatrixEval.Limited (wks)
open GraphKit (depth)
open MP.Witness.Reach (Base)
open Item1SchemaChallenge (sig)
open private Logic.Special.Counter.knownTree Logic.Special.Counter.amount from Q5Bounds.Q5.Lower.Frontend.CodeRowTableReadGuard
variable {B : SortContext sig} {n m : Nat} {Γ : List (HF.Formula n)}
  {t : Trail.Stage B m} {f : Fin m → Fin n} {a b : E} {x y : Fin n}

/-- Each operand may be a 24-level tree. Specialising the proof of the
right operand uses the extra slot introduced by the left operand. -/
theorem Tree.read24 (A : Base Γ) (l : Tree Γ t.slots f t.reg a x 24)
    (r : Tree Γ t.slots f t.reg b y 24)
    (u : Pf Γ (t.view f (.lt a b)) 0) (sm : depth (t.view f (.lt a b)) ≤ 2^245) :
    Pf Γ (.mem x y) (2^233) := by
  let N := (HF.Formula.mem x y).imp .bot
  let e := Force.addContext Γ N
  have bad : Pf (N::Γ) .bot (25*2^228+500) := by
    have v := extra N u
    change Pf _ (test t.slots f (MatrixEval.Limited.compareAt t.reg a b true)) 0 at v
    change depth (test t.slots f (MatrixEval.Limited.compareAt t.reg a b true)) ≤ _ at sm
    rw [MatrixEval.Limited.compareAt] at v sm
    refine openBound (d:=25*2^228+260) v sm le_rfl ?_
    intro m₁ Δ g j₁ x' _ left tail size small
    refine openBound (d:=25*2^228+20) tail small le_rfl ?_
    intro m₂ Θ k j₂ y' _ right cmp size' _
    let j := Force.comp j₁ j₂
    let w := Force.comp e j
    have A' := A.map w
    rw [test,if_pos rfl,MatrixEval.Limited.prev,MatrixEval.Limited.top,Probe.less,Probe.ltAtMap] at cmp
    have raw := Probe.ltTo (x:=k x') (y:=y') A'.facts cmp.arithmetic
    have bound : Pf Θ (.mem (k x') y') (2^220) := raw.enlarge (by decide) le_rfl
    have lx := Logic.Special.Counter.knownTree l (Force.comp e j₁) (A.map (Force.comp e j₁)) t.slots
      (g ∘ f) t.reg x' (fun p => Unread.Reg.map p g) left size
    have hx : Pf Θ (.eq (k x') (k (g x))) (Logic.Special.Counter.amount 24) := carry j₂ lx
    let F : Fin (m+1) → Fin m₂ := k ∘ Fin.cases x' (g ∘ f)
    have hy := Logic.Special.Counter.knownTree r w A' t.slots.bind F (wks t.reg) y'
      (fun p => Unread.Reg.map (Unread.Reg.push (Unread.Reg.map p g) x') k) right size'
    have direct := ap (Order.AtRank.mem (by decide) A'.eq hx hy) bound
    have no : Pf Θ ((HF.Formula.mem (k (g x)) (k (g y))).imp .bot) 0 :=
      carry j (get List.mem_cons_self)
    exact pad (ap no direct) (by unfold Logic.Special.Counter.amount;decide)
  exact bad.impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

theorem Tree.readWideAt {j k : Nat} (A : Base Γ) (l : Tree Γ t.slots f t.reg a x j)
    (r : Tree Γ t.slots f t.reg b y k)
    (u : Pf Γ (t.view f (.lt a b)) 0) (sm : depth (t.view f (.lt a b)) ≤ 2^245)
    (hj : j ≤ 24) (hk : k ≤ 24) : Pf Γ (.mem x y) (2^233) :=
  Tree.read24 A (l.raise hj) (r.raise hk) u sm

theorem Tree.readWide (A : Base Γ) (l : Tree Γ t.slots f t.reg a x 17)
    (r : Tree Γ t.slots f t.reg b y 17)
    (u : Pf Γ (t.view f (.lt a b)) 0) (sm : depth (t.view f (.lt a b)) ≤ 2^245) :
    Pf Γ (.mem x y) (2^233) :=
  Tree.readWideAt A l r u sm (by decide) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four four_map)
open MP.Witness.Reach (Base)
open Probe.Logic.Special.Alignment (bound boundMap boundSize same sameMap sameSize
  payload payloadMap payloadSize tagSmall index indexMap indexSize Address)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_pair
  Line.rename_num Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n}
    {U D T s t i j h x y a b z r w p q u v l M : Fin n} {k form : Bool}

open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (E)
open Trail (Fits Stage)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open Probe.Logic.Special.Counter (Input Output Issue)
variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
    {L R c : Fin n} {C : SortContext sig} {st : Stage C m} {ρ : Fin m → Fin n}
    {α β γ : E}

open Probe.Logic.Special.Counter (chooseLabel)
open MatrixEval (E)
open MatrixEval.Coding (pair)
variable {goal : MatrixEval.P} {j : Nat} {o : Nat} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}

/-- Any bound on a sum bounds both summands. -/
theorem Placed.sum (a : Placed Γ G Λ S st ρ L r R l M c v)
    (u : Tree Γ st.slots ρ st.reg α x 16)
    (w : Tree Γ st.slots ρ st.reg β y 16)
    (test : Pf Γ (st.view ρ (.lt (MatrixEval.Table.plus α β) (.var 14))) 0)
    (small : depth (st.view ρ (.lt (MatrixEval.Table.plus α β) (.var 14))) ≤ 2^245) :
    Pf Γ (.mem x r) (2^234) ∧ Pf Γ (.mem y r) (2^234) := by
  let P := andF (.mem x r) (.mem y r)
  let N := P.imp .bot
  let i := Force.addContext Γ N
  have denied : Pf (N :: Γ) .bot (2^233+2^226+3300) := by
    refine Probe.Logic.Special.Counter.add (d:=2^233+2^226) (a.book.basis.map i)
      (DecoderArithmetic.Values.num i u.numeric) (DecoderArithmetic.Values.num i w.numeric) ?_
    intro Θ e nz val
    let b := Force.comp i e
    let C := a.map b
    have s := carry b test
    rw [Stage.view,Line.rename_comp] at s
    have tr := Tree.add (AddSeed.pad nz (by decide)) (AddSeed.pad val (by decide))
      (u.map b) (w.map b)
    have head : Tree Θ st.slots (Fin.succ ∘ ρ) st.reg (.var 14) r.succ 17 :=
      .reg C.top (AddSeed.pad C.box.nr (by decide))
    have lt := Tree.readWide (t:=st) C.book.basis tr head s
      (by rw [Stage.view,depth_rename] at small ⊢; exact small)
    let Q := HF.Formula.mem (0 : Fin (n+1)) r.succ
    have h := Force.addContext Θ Q
    let F := (C.book.basis.map h).facts
    have nr := AddSeed.pad (DecoderArithmetic.Values.num h C.box.nr) (by decide : 0 ≤ 512)
    have nv := AddSeed.pad (DecoderArithmetic.Values.num h nz) (by decide : 0 ≤ 512)
    have plus := AddSeed.pad (AddSeed.extra Q val) (by decide : 0 ≤ 48)
    have l := MP.Strict.weakStrict F nv nr
      (DecoderArithmetic.Commutative.firstSum F.data F.compare F.difference plus) (AddSeed.get (d:=0) List.mem_cons_self)
    have r' := MP.Strict.weakStrict F nv nr
      (DecoderArithmetic.Commutative.secondSum F.data F.compare F.left F.addInd F.ind F.difference plus)
      (AddSeed.get (d:=0) List.mem_cons_self)
    have out : Pf (Q :: Θ) (rename Fin.succ P) (2^225) := by
      simp only [P,Line.rename_and,rename]
      apply (l.andI r' (of_decide_eq_true rfl)).enlarge (by decide) (by decide)
    have no := carry e (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self)
    rw [show N = P.imp .bot from rfl,rename,rename] at no
    exact pad (ap no (out.inlineProof lt)) (by decide)
  have ok : Pf Γ P (2^233+2^226+3310) :=
    denied.impI.classical.enlarge (of_decide_eq_true rfl) le_rfl
  exact ⟨pad (ok.left (of_decide_eq_true rfl)) (by decide),
    pad (ok.right (of_decide_eq_true rfl)) (by decide)⟩

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
