import Q5Bounds.Q5.Lower.Frontend.CodeRowReportAssembleOpen

/-! # Inversion of the bounded expression for pairing

Open both operands in evaluation order. Keep their slots when
passing the component proofs to the continuation, including the
depth bound needed to inspect another pair in the right operand.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (pairF)
open Strong (Pf extra pad get)
open SetArithmetic (rename Slots)
open GraphKit (depth)
open MatrixEval (Arg E shift)
open MatrixEval.Limited (wks top prev graph operation)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MP.Witness.Reach (Base)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m d : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z : Fin n} {a b : E}

private theorem operationProof (s : Slots B [] m) (x y z : Fin n) (g : Fin m → Fin n)
    (op : Pf Γ (test s.bind.bind.bind (Fin.cases y (Fin.cases x (Fin.cases z g))) (operation prev top (shift (shift top)) .pair)) 0) :
    Pf Γ (pairOp x y z) 0 := by
  change Pf Γ (rename _ (SetArithmetic.formula ArithmeticPath.canonical s.bind.bind.bind
    (operation (.bvar (.there .here)) (.bvar .here)
      (.bvar (.there (.there .here))) .pair))) 0 at op
  rw [operationPair,pairOpMap] at op
  exact op

private theorem recover (A : Base Γ)
    (nx : AddSeed.Pf Γ (number x) 0) (ny : AddSeed.Pf Γ (number y) 0)
    (op : Pf Γ (pairOp x y z) 0) : Pf Γ (pairF x y z) (2^222) := by
  let P := pairOp x y z
  have h := pairOpTo (x:=x) (y:=y) (z:=z) (A.facts.map (Force.addContext Γ P))
    (AddSeed.extra P (AddSeed.pad nx (by decide))) (AddSeed.extra P (AddSeed.pad ny (by decide)))
    (AddSeed.get List.mem_cons_self)
  have h' : Pf (P :: Γ) (pairF x y z) (2^222) := h.enlarge (by decide) le_rfl
  exact h'.inlineProof op

private theorem twice {n' n'' : Nat} (g : Fin n → Fin n') (u : Fin n' → Fin n'')
    (z : Fin n) (x : Fin n') (f : Fin m → Fin n) :
    u ∘ (Fin.cases x (g ∘ Fin.cases z f) : Fin (m+2) → Fin n') =
      Fin.cases (u x) (Fin.cases (u (g z)) ((u ∘ g) ∘ f)) := by
  funext c
  cases c using Fin.cases with
  | zero => rfl
  | succ b => cases b using Fin.cases <;> rfl

private theorem room (d : Nat) : d + 2^225 + 240 + 240 ≤ d + 2^226 := by omega
private theorem room' (d : Nat) : 2^222 + d ≤ d + 2^225 := by omega

theorem openPairShort (A : Base Γ)
    (t : Pf Γ (test s.bind (Fin.cases z f) (graph (wks ρ) top (.bin .pair a b))) 0)
    (small : depth (test s.bind (Fin.cases z f) (graph (wks ρ) top (.bin .pair a b))) ≤ 2^245)
    (body : ∀ {n' : Nat} {Δ : List (HF.Formula n')} {g : Fin n → Fin n'},
      Force.extend g Γ Δ → ∀ x y, Pf Δ (pairF x y (g z)) 0 →
      Pf Δ (test s.bind.bind (Fin.cases x (Fin.cases (g z) (g ∘ f)))
        (graph (wks (wks ρ)) top a)) 0 →
      Pf Δ (test s.bind.bind.bind (Fin.cases y (Fin.cases x (Fin.cases (g z) (g ∘ f))))
        (graph (wks (wks (wks ρ))) top b)) 0 →
      depth (test s.bind.bind.bind (Fin.cases y (Fin.cases x (Fin.cases (g z) (g ∘ f))))
        (graph (wks (wks (wks ρ))) top b)) ≤ 2^245 →
      Pf Δ .bot d) : Pf Γ .bot (d+2^226) := by
  rw [MatrixEval.Limited.graph] at t small
  refine pad (openBound (d:=d+2^225+240) t small le_rfl ?_) (room d)
  intro n' Δ g j x nx l q _ sq
  refine openBound (d:=d+2^225) q sq le_rfl ?_
  intro n'' Θ u k y ny r op sr _
  have i := Force.comp j k
  have eq := twice g u z x f
  have l' := Strong.carry k l
  unfold test at l'
  rw [Line.rename_comp,eq] at l'
  rw [eq] at r sr op
  have v := operationProof s (u x) y (u (g z)) ((u ∘ g) ∘ f) op
  have pair := recover (A.map i) (Values.num k nx) ny v
  let P := pairF (u x) y (u (g z))
  have j' := Force.comp i (Force.addContext Θ P)
  have w := body (g:=u ∘ g) j' (u x) y (get List.mem_cons_self) (extra P l') (extra P r) sr
  exact pad (w.inlineProof pair) (room' d)

theorem openPair (A : Base Γ)
    (t : Pf Γ (test s.bind (Fin.cases z f) (graph (wks ρ) top (.bin .pair a b))) 0)
    (small : depth (test s.bind (Fin.cases z f) (graph (wks ρ) top (.bin .pair a b))) ≤ 2^245)
    (body : ∀ {n' : Nat} {Δ : List (HF.Formula n')} {g : Fin n → Fin n'},
      Force.extend g Γ Δ → ∀ x y, Pf Δ (pairF x y (g z)) 0 →
      Pf Δ (test s.bind.bind (Fin.cases x (Fin.cases (g z) (g ∘ f)))
        (graph (wks (wks ρ)) top a)) 0 →
      Pf Δ (test s.bind.bind.bind (Fin.cases y (Fin.cases x (Fin.cases (g z) (g ∘ f))))
        (graph (wks (wks (wks ρ))) top b)) 0 →
      depth (test s.bind.bind.bind (Fin.cases y (Fin.cases x (Fin.cases (g z) (g ∘ f))))
        (graph (wks (wks (wks ρ))) top b)) ≤ 2^245 →
      Pf Δ .bot d) : Pf Γ .bot (d+2^230) := by
  exact pad (openPairShort A t small body) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end
