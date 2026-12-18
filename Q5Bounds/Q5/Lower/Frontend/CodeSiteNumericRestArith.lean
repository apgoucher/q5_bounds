import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericRest

/-! # Reading the two arithmetic laws and returning their two term witnesses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad ap carry)
open SetArithmetic (rename three)
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Trail (Stage Fits Small)
open Probe.Calc (Tree)
open Row.Rejection.Flag (Register)
open MatrixEval (E P Op)
open DecoderArithmetic.Values (num)
open Prepared.Tag.Scheme (labelAt pairAt litTree)
open private Line.rename_ex Line.rename_and Line.rename_plus Line.rename_prod
  Line.rename_num Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {n m : Nat} {Γ : List (HF.Formula n)} {C : SortContext sig}
    {t : Stage C m} {f : Fin m → Fin n} {good : HF.Formula 1}
    {W L l M v c a b x y z h r w i j : Fin n}

theorem Kind.twoMap (k : Kind) (g : Fin n → Fin m) (W x y a b z : Fin n) :
    rename g (k.two W x y a b z) = k.two (g W) (g x) (g y) (g a) (g b) (g z) := by
  cases k <;> simp only [two,second,relation,Line.rename_ex,Line.rename_and,entryMap,
    Line.rename_plus,Line.rename_prod,Row.Propositional.law,rename] <;> rfl

/-- Read the guard at each slot in the final context. -/
def supplied (Γ : List (HF.Formula n)) (ρ : Fin m → Fin n) : List (Guard m) → Prop
  | [] => True
  | .lit u k :: rest =>
    AddSeed.Pf Γ (numeralF (ρ u) k.val) 0 ∧ supplied Γ ρ rest
  | .pair u v w :: rest =>
    AddSeed.Pf Γ (pairF (ρ u) (ρ v) (ρ w)) 0 ∧ supplied Γ ρ rest

theorem discharge {d : Nat} {ρ : Fin m → Fin n} {gs : List (Guard m)} {P : HF.Formula m}
    (src : Pf Γ (rename ρ (guard gs P)) d) (ok : supplied Γ ρ gs) :
    Pf Γ (rename ρ P) (d+gs.length) := by
  induction gs generalizing d with
  | nil => exact src
  | cons a gs ih =>
    have arg : Pf Γ (rename ρ a.test) 0 := by
      cases a with
      | lit u k =>
        rw [Guard.test,Line.rename_num]
        exact ok.1.enlarge (by decide) le_rfl
      | pair u v w =>
        rw [Guard.test,Line.rename_pair]
        exact ok.1.enlarge (by decide) le_rfl
    have tail : supplied Γ ρ gs := by cases a <;> exact ok.2
    change Pf Γ (rename ρ (a.test.imp (guard gs P))) d at src
    rw [rename] at src
    exact pad (ih (ap src arg) tail) (by rw [List.length_cons];omega)

namespace Arithmetic

def kind (mul : Bool) : Kind := if mul then .mul else .add
def role (mul : Bool) := if mul then mulLaw else addLaw
def op (mul : Bool) : Op := if mul then .mul else .add
def tag (mul : Bool) := if mul then 3 else 2

private def addSlots (W x y a b z h i j r c : Fin n) (slot : Fin 11) : Fin n :=
  match slot.val with
  | 0 => c
  | 1 => r
  | 2 => j
  | 3 => i
  | 4 => h
  | 5 => z
  | 6 => b
  | 7 => a
  | 8 => y
  | 9 => x
  | _ => W

private def mulSlots (W x y a b z h w i j r c : Fin n) (slot : Fin 12) : Fin n :=
  match slot.val with
  | 0 => c
  | 1 => r
  | 2 => j
  | 3 => i
  | 4 => w
  | 5 => h
  | 6 => z
  | 7 => b
  | 8 => a
  | 9 => y
  | 10 => x
  | _ => W

private theorem useAdd (ok : Pf Γ (accepts addLaw W) 2048)
    (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (two : AddSeed.Pf Γ (numeralF h 2) 0)
    (a₁ : AddSeed.Pf Γ (pairF y z i) 0)
    (a₂ : AddSeed.Pf Γ (pairF x i j) 0)
    (a₃ : AddSeed.Pf Γ (pairF h j r) 0)
    (a₄ : AddSeed.Pf Γ (pairF h r c) 0) :
    Pf Γ ((entryF 0 W c a b).imp (Kind.add.two W x y a b z)) 2100 := by
  have H := Deriv.specialiseBlock (n:=1) (m:=10) (ρ:=fun _ => W) (p:=addBody)
    ok (addSlots W x y a b z h i j r c) (Fin.cases rfl fun i => i.elim0) (by
      have sm := addSize
      rw [addLaw,universalsDepth] at sm
      unfold price K
      omega)
  unfold addBody at H
  have p := discharge H ⟨zero,two,a₁,a₂,a₃,a₄,trivial⟩
  rw [rename,entryMap,Kind.twoMap] at p
  exact pad p (by decide)

private theorem useMul (ok : Pf Γ (accepts mulLaw W) 2048)
    (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (two : AddSeed.Pf Γ (numeralF h 2) 0)
    (three' : AddSeed.Pf Γ (numeralF w 3) 0)
    (a₁ : AddSeed.Pf Γ (pairF y z i) 0)
    (a₂ : AddSeed.Pf Γ (pairF x i j) 0)
    (a₃ : AddSeed.Pf Γ (pairF w j r) 0)
    (a₄ : AddSeed.Pf Γ (pairF h r c) 0) :
    Pf Γ ((entryF 0 W c a b).imp (Kind.mul.two W x y a b z)) 2100 := by
  have H := Deriv.specialiseBlock (n:=1) (m:=11) (ρ:=fun _ => W) (p:=mulBody)
    ok (mulSlots W x y a b z h w i j r c) (Fin.cases rfl fun i => i.elim0) (by
      have sm := mulSize
      rw [mulLaw,universalsDepth] at sm
      unfold price K
      omega)
  unfold mulBody at H
  have p := discharge H ⟨zero,two,three',a₁,a₂,a₃,a₄,trivial⟩
  rw [rename,entryMap,Kind.twoMap] at p
  exact pad p (by decide)

/-- Variable h represents 2. When adding, both occurrences of tag 2 use h. -/
theorem useLaw (mul : Bool)
    (ok : Pf Γ (accepts (role mul) W) 2048)
    (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (two : AddSeed.Pf Γ (numeralF h 2) 0)
    (three' : AddSeed.Pf Γ (numeralF w 3) 0)
    (a₁ : AddSeed.Pf Γ (pairF y z i) 0)
    (a₂ : AddSeed.Pf Γ (pairF x i j) 0)
    (a₃ : AddSeed.Pf Γ (pairF (if mul then w else h) j r) 0)
    (a₄ : AddSeed.Pf Γ (pairF h r c) 0) :
    Pf Γ ((entryF 0 W c a b).imp ((kind mul).two W x y a b z)) 2100 := by
  cases mul
  · exact useAdd ok zero two a₁ a₂ a₃ a₄
  · exact useMul ok zero two three' a₁ a₂ a₃ a₄

def outcomes (mul : Bool) : P :=
  MatrixEval.Table.both (.both
    (MatrixEval.Table.t (.var 5) (.var 7) (.var 9))
    (.both (MatrixEval.Table.t (.var 6) (.var 7) (.var 10))
      (.eq (.var 8) (.bin (op mul) (.var 9) (.var 10)))))

theorem emit (mul : Bool) (B : Frame Γ good W L l M v c t f)
    (rx : Register t f 5 x) (ry : Register t f 6 y) (ra : Register t f 7 a)
    (rb : Register t f 8 b) (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0)
    (na : Pf Γ (number a) 0) (nb : Pf Γ (number b) 0)
    (src : Pf Γ ((kind mul).two W x y a b z) 2101) :
    Fits Γ (t.view f (outcomes mul)) (2^237) := by
  refine Fits.pad (B.child (d:=2^236) (by decide : 0 ≤ 1) (pad nx (by decide))
    (pad na (by decide)) src (((kind mul).secondSize ..).trans (by decide)) ?_) (by decide)
  intro Θ e left next su nu
  refine Fits.pad ((B.map e).child (d:=2^235) (by decide : 0 ≤ 1)
    (Row.MP.numMap e (pad ny (by decide))) (Row.MP.numMap e (pad na (by decide)))
    next (((kind mul).relationSize ..).trans (by decide)) ?_) (by decide)
  intro Ξ j right calcOut sv nv
  have g := Force.comp e j
  have B' := B.map g
  have U := B'.push 1 (show 4 < 9 by decide)
  have V := U.push 0 (show 4 < 10 by decide)
  let f' := Fin.succ ∘ (Fin.succ ∘ f)
  let f'' : Fin (m+2) → Fin (n+2) := fun i => Fin.cases 0 (fun j => Fin.cases 1 f' j) i
  let t' := (t.push 9).push 10
  have old {k} {i : Fin n} (r : Register t f k i) (a₁ : k ≠ 9) (a₂ : k ≠ 10) :
      Register t' f'' k i.succ.succ :=
    ((r.map (Fin.succ ∘ Fin.succ)).push 1 a₁).push 0 a₂
  have ta : Tree Ξ t'.slots f'' t'.reg (.var 7) a.succ.succ 16 :=
    .reg (old ra (by decide) (by decide)) (Row.MP.numMap g na).arithmetic
  have tu : Tree Ξ t'.slots f'' t'.reg (.var 9) 1 0 :=
    .reg ⟨.there .here,rfl,rfl⟩ (num j (AddSeed.pad nu (by decide)))
  have tv : Tree Ξ t'.slots f'' t'.reg (.var 10) 0 0 :=
    .reg ⟨.here,rfl,rfl⟩ (AddSeed.pad nv (by decide))
  have l := carry j left
  rw [entryMap] at l
  have wa := V.write (by decide : 0 ≤ 1)
    (.reg (old rx (by decide) (by decide)) (Row.MP.numMap g nx).arithmetic) ta
    (tu.raise (by decide : 0 ≤ 16)) (by decide : 5 ≠ 11) (by decide : 7 ≠ 11)
    (by decide : 9 ≠ 11) l
  have wb := V.write (by decide : 0 ≤ 1)
    (.reg (old ry (by decide) (by decide)) (Row.MP.numMap g ny).arithmetic) ta
    (tv.raise (by decide : 0 ≤ 16)) (by decide : 6 ≠ 11) (by decide : 7 ≠ 11)
    (by decide : 10 ≠ 11) right
  have math : AddSeed.Pf Ξ (Probe.Calc.equation (op mul) 1 0 b.succ.succ) 48 := by
    cases mul <;> exact calcOut.arithmetic
  have nb' : AddSeed.Pf Ξ (number b.succ.succ) 512 := (Row.MP.numMap g nb).arithmetic
  have eq := Tree.checkVar (t:=t') (f:=f'') B'.base
    (old rb (by decide) (by decide)) nb' (Tree.binary nb' math tu tv) (by decide)
  have body := Stage.both wa (Stage.both (q:=.eq (.var 8) (.bin (op mul) (.var 9) (.var 10))) wb eq)
  exact (Stage.pick (j:=9) B'.lim (su.map j) (Stage.pick (j:=10) U.lim sv body)).pad
    (by decide)

end Arithmetic
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
end
