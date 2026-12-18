import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedArithOp
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedInvertPair
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedOne

/-! # Inversion for bounded arithmetic expressions

Open the operands in evaluation order and retain both graph size bounds.
The numeric operation is available as an assumption at the two actual
slots. For a literal one on the right, the continuation receives the
successor equation directly.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Strong (Pf extra pad get)
open SetArithmetic (rename Slots)
open GraphKit (depth depth_rename)
open MatrixEval (Arg E Op shift)
open MatrixEval.Limited (wks top prev graph operation)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MP.Witness.Reach (Base)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private twice from Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedInvertPair
variable {B : SortContext sig} {n m d : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z : Fin n} {a b : E}

abbrev BothOperands (Γ : List (HF.Formula n)) (s : Slots B [] m) (f : Fin m → Fin n)
    (ρ : Nat → Arg B) (z : Fin n) (a b : E)
    (R : ∀ {p}, Fin p → Fin p → Fin p → HF.Formula p) (d : Nat) :=
  ∀ {n' : Nat} {Δ : List (HF.Formula n')} {g : Fin n → Fin n'},
    Force.extend g Γ Δ → ∀ x y, Pf Δ (R x y (g z)) 0 →
    Pf Δ (test s.bind.bind (Fin.cases x (Fin.cases (g z) (g ∘ f)))
      (graph (wks (wks ρ)) top a)) 0 →
    Pf Δ (test s.bind.bind.bind (Fin.cases y (Fin.cases x (Fin.cases (g z) (g ∘ f))))
      (graph (wks (wks (wks ρ))) top b)) 0 →
    depth (test s.bind.bind (Fin.cases x (Fin.cases (g z) (g ∘ f)))
      (graph (wks (wks ρ)) top a)) ≤ 2^245 →
    depth (test s.bind.bind.bind (Fin.cases y (Fin.cases x (Fin.cases (g z) (g ∘ f))))
      (graph (wks (wks (wks ρ))) top b)) ≤ 2^245 →
    Pf Δ .bot d

private theorem openArith (op : Op) (R : ∀ {p}, Fin p → Fin p → Fin p → HF.Formula p)
    (decode : ∀ {l} {Δ : List (HF.Formula l)}, Base Δ → ∀ (x y z : Fin l) (g : Fin m → Fin l),
      AddSeed.Pf Δ (number x) 0 → AddSeed.Pf Δ (number y) 0 →
      Pf Δ (test s.bind.bind.bind (Fin.cases y (Fin.cases x (Fin.cases z g)))
        (operation prev top (shift (shift top)) op)) 0 → Pf Δ (R x y z) (2^222))
    (A : Base Γ)
    (t : Pf Γ (test s.bind (Fin.cases z f) (graph (wks ρ) top (.bin op a b))) 0)
    (small : depth (test s.bind (Fin.cases z f) (graph (wks ρ) top (.bin op a b))) ≤ 2^245)
    (body : BothOperands Γ s f ρ z a b (@R) d) : Pf Γ .bot (d+2^226) := by
  rw [MatrixEval.Limited.graph] at t small
  refine pad (openBound (d:=d+2^222+240) t small le_rfl ?_) (by omega)
  intro n' Δ g j x nx l q sl sq
  refine openBound (d:=d+2^222) q sq le_rfl ?_
  intro n'' Θ u k y ny r h sr _
  have i := Force.comp j k
  have eq := twice g u z x f
  have l' := Strong.carry k l
  unfold test at l' sl
  rw [Line.rename_comp,eq] at l'
  rw [depth_rename] at sl
  rw [eq] at r sr h
  have recov := decode (A.map i) (u x) y (u (g z)) ((u ∘ g) ∘ f) (Values.num k nx) ny h
  let P := R (u x) y (u (g z))
  have j' := Force.comp i (Force.addContext Θ P)
  have w := body (g:=u ∘ g) j' (u x) y (get List.mem_cons_self)
    (extra P l') (extra P r) (by rw [test,depth_rename]; exact sl) sr
  exact pad (w.inlineProof recov) (by omega)

theorem openAdd (A : Base Γ)
    (t : Pf Γ (test s.bind (Fin.cases z f) (graph (wks ρ) top (.bin .add a b))) 0)
    (small : depth (test s.bind (Fin.cases z f) (graph (wks ρ) top (.bin .add a b))) ≤ 2^245)
    (body : BothOperands Γ s f ρ z a b (@plus) d) : Pf Γ .bot (d+2^226) := by
  refine pad (openArith .add (@plus) (s:=s) (f:=f) (ρ:=ρ) (z:=z) (a:=a) (b:=b) ?_
    A t small body) (by exact le_rfl)
  intro l Δ C x y z g nx ny h
  change Pf Δ (rename _ (SetArithmetic.formula ArithmeticPath.canonical s.bind.bind.bind
    (operation (.bvar (.there .here)) (.bvar .here)
      (.bvar (.there (.there .here))) .add))) 0 at h
  rw [operationAdd,addOpMap] at h
  let P := addOp x y z
  have k := addOpTo (x:=x) (y:=y) (z:=z) (C.facts.map (Force.addContext Δ P))
    (AddSeed.extra P (AddSeed.pad nx (by decide))) (AddSeed.extra P (AddSeed.pad ny (by decide)))
    (AddSeed.get List.mem_cons_self)
  have k' : Pf (P :: Δ) (plus x y z) (2^222) := k.enlarge (by decide) le_rfl
  exact k'.inlineProof h

theorem openMul (A : Base Γ)
    (t : Pf Γ (test s.bind (Fin.cases z f) (graph (wks ρ) top (.bin .mul a b))) 0)
    (small : depth (test s.bind (Fin.cases z f) (graph (wks ρ) top (.bin .mul a b))) ≤ 2^245)
    (body : BothOperands Γ s f ρ z a b (@prodF) d) : Pf Γ .bot (d+2^227) := by
  refine pad (openArith .mul (@prodF) (s:=s) (f:=f) (ρ:=ρ) (z:=z) (a:=a) (b:=b) ?_
    A t small body) (by omega)
  intro l Δ C x y z g nx ny h
  change Pf Δ (rename _ (SetArithmetic.formula ArithmeticPath.canonical s.bind.bind.bind
    (operation (.bvar (.there .here)) (.bvar .here)
      (.bvar (.there (.there .here))) .mul))) 0 at h
  rw [operationMul,mulOpMap] at h
  let P := mulOp x y z
  have k := mulOpTo (x:=x) (y:=y) (z:=z) (C.facts.map (Force.addContext Δ P))
    (AddSeed.extra P (AddSeed.pad nx (by decide))) (AddSeed.extra P (AddSeed.pad ny (by decide)))
    (AddSeed.get List.mem_cons_self)
  have k' : Pf (P :: Δ) (prodF x y z) (2^222) := k.enlarge (by decide) le_rfl
  exact k'.inlineProof h

theorem openSucc (A : Base Γ)
    (t : Pf Γ (test s.bind (Fin.cases z f) (graph (wks ρ) top (.bin .add a (.lit 1)))) 0)
    (small : depth (test s.bind (Fin.cases z f) (graph (wks ρ) top (.bin .add a (.lit 1)))) ≤ 2^245)
    (body : ∀ {n' : Nat} {Δ : List (HF.Formula n')} {g : Fin n → Fin n'},
      Force.extend g Γ Δ → ∀ x, Pf Δ (successor x (g z)) 0 →
      Pf Δ (test s.bind.bind (Fin.cases x (Fin.cases (g z) (g ∘ f)))
        (graph (wks (wks ρ)) top a)) 0 →
      depth (test s.bind.bind (Fin.cases x (Fin.cases (g z) (g ∘ f)))
        (graph (wks (wks ρ)) top a)) ≤ 2^245 →
      Pf Δ .bot d) : Pf Γ .bot (d+2^227) := by
  refine pad (openAdd (s:=s) (f:=f) (ρ:=ρ) (z:=z) (a:=a) (b:=.lit 1)
    (d:=2^225+24096+d) A t small ?_) (by omega)
  intro l Δ g u x y sum left right sl _
  have one := openLiteral (s:=s.bind.bind)
    (f:=Fin.cases x (Fin.cases (g z) (g ∘ f))) (ρ:=wks (wks ρ)) (x:=y)
    (A.map u) 1 (by decide) right
  have su := readSucc (A.map u) sum one
  let P := successor x (g z)
  have v := Force.comp u (Force.addContext Δ P)
  have w := body (g:=g) v x (get List.mem_cons_self) (extra P left) sl
  exact w.inlineProof su

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end
